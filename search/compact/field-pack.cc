#include "field-pack.h"

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <format>
#include <numeric>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "certificate.h"
#include "chart-poly.h"
#include "field-chart.h"
#include "field-poly.h"
#include "util.h"
#include "vec3.h"

// The decoder reads trees up to this depth.
static constexpr int MAX_LEAN_DEPTH = 31;
// `Fld.k` in Lean: if the coefficients of two elements of the field are at most
// a and b, those of the product are at most a b times this.
static constexpr int64_t PRODUCT_FACTOR = 7;
static constexpr int REGION_TAG = 5;
static constexpr int LEAF_TAG = 6;
static constexpr int MULTIPLIER_DIGITS = 16;

static BigInt Size(const FieldNumber &x) {
  BigInt sum(0);
  for (const BigRat &a : x) {
    CHECK(a.Denominator() == 1) << "Not an integer.";
    sum += BigInt::Abs(a.Numerator());
  }
  return sum;
}

static BigInt Size(const FieldPoly &p) {
  BigInt sum(0);
  for (const auto &[e, x] : p.terms) sum += Size(x);
  return sum;
}

static BigInt Size(const FieldPolyVec &v) {
  return Size(v[0]) + Size(v[1]) + Size(v[2]);
}

static FieldPoly Multiply(const FieldPoly &p, const BigInt &factor) {
  return FieldPoly(BigRat(factor)) * p;
}

template<class T>
static std::string LeanTuple(const std::array<T, NUM_VARIABLES> &x) {
  return std::format("⟨{}, {}, {}, {}, {}⟩", x[0], x[1], x[2], x[3], x[4]);
}

static void PutChecked(int64_t value, int width, Bits *out) {
  CHECK(value >= 0 && width < 63 && value >> width == 0) << value <<
    " doesn't fit in " << width << " digits.";
  out->Put((uint64_t)value, width);
}

// The number of digits for numbers with sign up to this absolute value.
static int NumDigits(int64_t largest) {
  return std::bit_width((uint64_t)largest) + 1;
}

static void PutSigned(int64_t value, int width, Bits *out) {
  PutChecked(value + (int64_t{1} << (width - 1)), width, out);
}

namespace {
// Upper bounds for the coefficients of elements of the field, computed as in
// FieldCheck.lean.
struct Bound {
  BigInt m;

  friend Bound operator+(const Bound &a, const Bound &b) {
    return {a.m + b.m};
  }
  friend Bound operator*(const Bound &a, const Bound &b) {
    return {BigInt(PRODUCT_FACTOR) * a.m * b.m};
  }
};
using BoundVec = std::array<Bound, 3>;

static BoundVec CrossBound(const BoundVec &a, const BoundVec &b) {
  return {a[1] * b[2] + a[2] * b[1],
          a[2] * b[0] + a[0] * b[2],
          a[0] * b[1] + a[1] * b[0]};
}

// All three coordinates.
static BoundVec Repeat(const BigInt &m) { return {Bound{m}, {m}, {m}}; }

// The sum of |c_i| v_i.
static BoundVec Combine(const Int3 &c, const std::array<BoundVec, 3> &v) {
  BoundVec sum = Repeat(BigInt(0));
  for (int i = 0; i < 3; i++) {
    const BigInt factor(std::abs(c[i]));
    for (int k = 0; k < 3; k++) sum[k] = sum[k] + Bound{factor * v[i][k].m};
  }
  return sum;
}

// What Lean needs to know about a chart, with integers.
class Packer {
 public:
  Packer(const FieldCharts &charts, const FieldChart &chart);

  Bits Tree() {
    Pack(chart.tree, chart.root, 0);
    return out;
  }

  // The arguments after the parameters, without the regions, and the root box.
  std::string Dims() const;
  std::string RootBox() const;
  const std::vector<std::vector<FieldPoly>> &Regions() const {
    return regions;
  }

 private:
  // Finds the largest power, the regions that are used, and the denominators.
  void Visit(const FieldTree &tree, const ChartBox &box,
             std::vector<bool> *used);
  // The number of digits, a multiple of 8, for polynomials with this degree and
  // coefficients.
  int Digits(const BigInt &bound, const Exponents &degree) const;
  int64_t Numerator(double x, int axis) const;

  void Pack(const FieldTree &tree, const ChartBox &box, int depth);
  void PackLeaf(FieldWitness witness, const ChartBox &box);

  const FieldCharts &charts;
  const FieldChart &chart;
  Bits out;

  // The view and the quaternion in Lean have these factors.
  BigInt view_scale, rotation_scale;
  FieldPolyVec view;
  std::vector<std::vector<FieldPoly>> regions;
  // For each region of the chart, its index in the list above.
  std::vector<int> region_index;
  Exponents view_degree = {}, rotation_degree = {}, region_degree = {};
  Exponents value_degree = {};
  int max_power = 0;
  std::array<int64_t, NUM_VARIABLES> denominators = {1, 1, 1, 1, 1};
  std::array<int64_t, NUM_VARIABLES> bounds = {};
  int region_digits = 1;

  BigInt corner_size, vertex_size;
  std::array<BigInt, 3> basis_size;
  // Of n x b, of its image under the transposed rotation, and |q|^2 n x b.
  std::array<BoundVec, 3> direction, turned, scaled;
  // g
  Bound cell;
};
}  // namespace

void Packer::Visit(const FieldTree &tree, const ChartBox &box,
                   std::vector<bool> *used) {
  for (int i = 0; i < NUM_VARIABLES; i++) {
    for (double x : {box.lo[i], box.hi[i]}) {
      const std::optional<int64_t> denominator =
        BigRat::FromDouble(x).Denominator().ToInt();
      CHECK(denominator.has_value());
      // These are powers of 2.
      denominators[i] = std::max(denominators[i], denominator.value());
    }
  }
  if (tree.kind == FieldTree::Kind::SKIP) (*used)[tree.region] = true;
  for (const FieldContact &contact : tree.witness.contacts) {
    max_power = std::max(max_power, contact.power);
  }
  if (tree.kind == FieldTree::Kind::SPLIT) {
    const auto &[low, high] = box.Halves(tree.axis);
    Visit(tree.halves[0], low, used);
    Visit(tree.halves[1], high, used);
  }
}

Packer::Packer(const FieldCharts &charts, const FieldChart &chart) :
    charts(charts), chart(chart) {
  std::vector<bool> used(chart.regions.size(), false);
  Visit(chart.tree, chart.root, &used);
  for (int i = 0; i < NUM_VARIABLES; i++) {
    bounds[i] = std::max({denominators[i],
                          std::abs(Numerator(chart.root.lo[i], i)),
                          std::abs(Numerator(chart.root.hi[i], i))});
  }

  // With integers.
  const FieldPoly &q = chart.scalar;
  const FieldPolyVec &u = chart.rotation;
  const FieldLeanForm &form = charts.lean_form;
  const BigInt v0 = ParameterScale(chart.parameters, true);
  view_scale = v0 * BigInt(form.view_factor);
  rotation_scale = ParameterScale(chart.parameters, false) *
    BigInt(form.quaternion_factor);
  if (form.quaternion_has_view_scale) rotation_scale = rotation_scale * v0;
  BoundVec view_bound, u_bound;
  for (int i = 0; i < 3; i++) {
    view[i] = Multiply(chart.view[i], view_scale);
    view_bound[i] = {Size(view[i])};
    u_bound[i] = {Size(Multiply(u[i], rotation_scale))};
    RaiseDegree(view[i], &view_degree);
    RaiseDegree(u[i], &rotation_degree);
  }
  const Bound q_bound = {Size(Multiply(q, rotation_scale))};
  RaiseDegree(q, &rotation_degree);
  for (int i = 0; i < NUM_VARIABLES; i++) {
    value_degree[i] = view_degree[i] + 2 * rotation_degree[i];
  }
  value_degree[0] += max_power;

  for (std::vector<BigRat> corner : charts.field.corners) {
    // In Lean, the corners always have three coordinates.
    if (charts.field.Degree() == 2) {
      const FieldNumber &rule = charts.field.rule;
      corner.push_back(rule[0] * corner[0] + rule[1] * corner[1]);
    }
    BigInt denominator(1), sum(0);
    for (const BigRat &x : corner) {
      denominator = BigInt::LCM(denominator, x.Denominator());
    }
    for (const BigRat &x : corner) {
      sum += BigInt::Abs((x * BigRat(denominator)).Numerator());
    }
    if (corner_size < sum) corner_size = sum;
  }
  for (const std::vector<FieldPolyVec> &solid : charts.AllVertices()) {
    for (const FieldPolyVec &v : solid) {
      const BigInt size = Size(v);
      if (vertex_size < size) vertex_size = size;
    }
  }

  BigInt largest(0);
  for (size_t r = 0; r < used.size(); r++) {
    region_index.push_back((int)regions.size());
    if (!used[r]) continue;
    std::vector<FieldPoly> &region = regions.emplace_back();
    for (const FieldPoly &inequality : chart.regions[r].inequalities) {
      const FieldPoly reduced = Reduce(charts.field, inequality);
      const FieldPoly p = Multiply(reduced, CommonDenominator(reduced));
      region.push_back(p);
      RaiseDegree(p, &region_degree);
      const BigInt size = Size(p);
      if (largest < size) largest = size;
    }
  }
  if (!regions.empty()) region_digits = Digits(largest, region_degree);

  // The rotation, times |q|^2: its columns.
  auto Double = [](const Bound &a) { return a + a; };
  const Bound norm = q_bound * q_bound + u_bound[0] * u_bound[0] +
    u_bound[1] * u_bound[1] + u_bound[2] * u_bound[2];
  std::array<BoundVec, 3> columns;
  for (int i = 0; i < 3; i++) {
    for (int j = 0; j < 3; j++) {
      const int k = 3 - i - j;
      columns[i][j] = i == j ? norm :
        Double(u_bound[i] * u_bound[j] + q_bound * u_bound[k]);
    }
  }
  for (int b = 0; b < 3; b++) {
    basis_size[b] = Size(charts.basis[b]);
    direction[b] = CrossBound(view_bound, Repeat(basis_size[b]));
    for (int i = 0; i < 3; i++) {
      turned[b][i] = Dot(direction[b], columns[i]);
      scaled[b][i] = norm * direction[b][i];
    }
  }

  if (chart.mirror.has_value()) {
    const BoundVec m = Repeat(Size(chart.mirror.value()));
    const Bound t = q_bound * Dot(view_bound, m) +
      Dot(u_bound, CrossBound(m, view_bound));
    cell = Dot(m, m) * (q_bound * q_bound) * Dot(view_bound, view_bound) +
      t * t;
    // The multiplier l1 has the factor x_k.
    Exponents degree = {};
    for (int i = 0; i < NUM_VARIABLES; i++) {
      degree[i] = 2 * (view_degree[i] + rotation_degree[i]);
    }
    degree[chart.multiplier_variable]++;
    for (int i = 0; i < NUM_VARIABLES; i++) {
      value_degree[i] = std::max(value_degree[i], degree[i]);
    }
  }
}

int64_t Packer::Numerator(double x, int axis) const {
  const double numerator = x * (double)denominators[axis];
  CHECK(numerator == (double)(int64_t)numerator) << "Not a multiple.";
  return (int64_t)numerator;
}

int Packer::Digits(const BigInt &bound, const Exponents &degree) const {
  BigInt largest = corner_size * bound;
  for (int i = 0; i < NUM_VARIABLES; i++) {
    for (int k = 0; k < degree[i]; k++) largest *= BigInt(2 * bounds[i]);
  }
  // largest < 2^(digits - 1)
  int digits = 1;
  while (BigInt(1) <= largest) {
    largest = largest / BigInt(2);
    digits++;
  }
  return (digits + 7) / 8 * 8;
}

void Packer::PackLeaf(FieldWitness witness, const ChartBox &box) {
  // The multipliers belong to other multiples of the view and the quaternion.
  const auto &[l0, l1] = witness.multipliers;
  if (l0 != 0 || l1 != 0) {
    const std::optional<int64_t> scale = view_scale.ToInt();
    CHECK(scale.has_value());
    const int64_t divisor =
      std::gcd(std::gcd(l0, l1), scale.value());
    for (FieldContact &contact : witness.contacts) {
      for (int64_t &x : contact.c) x *= scale.value() / divisor;
    }
    for (int64_t &x : witness.multipliers) x /= divisor;
  }

  // The first contact is the one whose direction isn't 0.
  const std::optional<FieldDirection> found =
    FindDirection(charts, chart, box, witness);
  CHECK(found.has_value()) << chart.name << ": all directions can be 0.";
  std::vector<FieldContact> &contacts = witness.contacts;
  std::rotate(contacts.begin(), contacts.begin() + found.value().contact,
              contacts.begin() + found.value().contact + 1);

  // g is a multiple of a basis vector, so that (n x c).g >= (den x0 - lo)^p.
  const FieldPoly determinant =
    Dot(Cross(view, charts.InBasis(contacts[0].c)),
        charts.basis[found.value().basis]);
  const int64_t lo = Numerator(box.lo[0], 0);
  const FieldPoly base =
    FieldPoly(denominators[0]) * FieldPoly::Variable(0) - FieldPoly(lo);
  FieldPoly power(1);
  BigInt power_size(1);
  for (int k = 0; k < view_degree[0]; k++) {
    power = power * base;
    power_size *= BigInt(denominators[0] + std::abs(lo));
  }
  int64_t factor = found.value().sign;
  while (!IsNonnegative(AtCorners(charts.field,
                                  FieldPoly(factor) * determinant - power),
                        box)) {
    factor *= 2;
    CHECK(std::abs(factor) < int64_t{1} << 30) << "No multiple is enough.";
  }
  Int3 g = {0, 0, 0};
  g[found.value().basis] = factor;

  // The bounds for the coefficients.
  const BoundVec vertex = Repeat(vertex_size);
  Bound total = {BigInt(0)};
  BigInt support(0);
  int64_t largest = 0;
  for (const FieldContact &contact : contacts) {
    total = total + Dot(Combine(contact.c, turned), vertex) +
      Dot(Combine(contact.c, scaled), vertex);
    const BigInt size = BigInt(2 * (int64_t)charts.vertices.size()) *
      Dot(Combine(contact.c, direction), vertex).m;
    if (support < size) support = size;
    for (int64_t x : contact.c) largest = std::max(largest, std::abs(x));
  }
  for (int64_t x : witness.multipliers) {
    total = total + Bound{BigInt(x) * cell.m};
  }
  const Bound first =
    Dot(Combine(contacts[0].c, direction),
        Combine(g, {Repeat(basis_size[0]), Repeat(basis_size[1]),
                    Repeat(basis_size[2])}));
  if (support < first.m + power_size) support = first.m + power_size;

  const int width = NumDigits(largest);
  PutChecked(LEAF_TAG, 3, &out);
  PutChecked(width, 5, &out);
  PutChecked(Digits(total.m, value_degree) / 8, 8, &out);
  PutChecked(Digits(support, view_degree) / 8, 8, &out);
  const int g_width = NumDigits(std::abs(factor));
  PutChecked(g_width, 5, &out);
  for (int64_t x : g) PutSigned(x, g_width, &out);
  if (chart.mirror.has_value()) {
    for (int64_t x : witness.multipliers) {
      PutChecked(x, MULTIPLIER_DIGITS, &out);
    }
  }

  const int vertex_digits =
    std::bit_width((uint64_t)charts.vertices.size() - 1);
  for (int k = 0; k <= max_power; k++) {
    std::vector<FieldContact> group;
    for (const FieldContact &contact : contacts) {
      if (contact.power == k) group.push_back(contact);
    }
    PutChecked((int64_t)group.size(), 4, &out);
    Int3 sum = {0, 0, 0};
    for (size_t i = 0; i < group.size(); i++) {
      PutChecked(group[i].inner, vertex_digits, &out);
      PutChecked(group[i].outer, vertex_digits, &out);
      sum = Add(sum, group[i].c);
      if (i + 1 == group.size()) break;
      for (int64_t x : group[i].c) PutSigned(x, width, &out);
    }
    CHECK(sum == (Int3{0, 0, 0})) << "The sum of the vectors isn't 0.";
  }
}

void Packer::Pack(const FieldTree &tree, const ChartBox &box, int depth) {
  CHECK(depth <= MAX_LEAN_DEPTH);
  switch (tree.kind) {
  case FieldTree::Kind::SPLIT: {
    PutChecked(tree.axis, 3, &out);
    const auto &[low, high] = box.Halves(tree.axis);
    Pack(tree.halves[0], low, depth + 1);
    Pack(tree.halves[1], high, depth + 1);
    break;
  }

  case FieldTree::Kind::SKIP:
    PutChecked(REGION_TAG, 3, &out);
    PutChecked(region_index[tree.region], 3, &out);
    break;

  case FieldTree::Kind::LEAF:
    PackLeaf(tree.witness, box);
    break;

  case FieldTree::Kind::OPEN:
    LOG(FATAL) << chart.name << " has an open box.";
  }
}

std::string Packer::Dims() const {
  return std::format("⟨{}, {}, {}, {}, {}, {}, {}⟩", LeanTuple(view_degree),
                     LeanTuple(rotation_degree), LeanTuple(region_degree),
                     region_digits, LeanTuple(denominators),
                     LeanTuple(bounds), max_power);
}

std::string Packer::RootBox() const {
  std::array<int64_t, NUM_VARIABLES> lo = {}, hi = {};
  for (int i = 0; i < NUM_VARIABLES; i++) {
    lo[i] = Numerator(chart.root.lo[i], i);
    hi[i] = Numerator(chart.root.hi[i], i);
  }
  return LeanTuple(lo) + " " + LeanTuple(hi);
}

Bits PackFieldTree(const FieldCharts &charts, const FieldChart &chart) {
  return Packer(charts, chart).Tree();
}

// A sum of integers times monomials.
static std::string LeanSum(const FieldPoly &p) {
  std::vector<std::string> terms;
  for (const auto &[e, x] : p.terms) {
    CHECK(x.size() == 1 && x[0].Denominator() == 1) << "Not an integer.";
    terms.push_back(std::format("⟨{}, {}⟩", x[0].Numerator().ToString(),
                                LeanTuple(e)));
  }
  return std::format("[{}]", Util::Join(terms, ", "));
}

// MODULE, NAMESPACE.
static constexpr std::string_view HEADER = R"(module

public import MODULE

@[expose] public section

/-!
# The certificates of the charts

This file is generated by `search/compact/field-lean.exe`. `Compact/FieldTree.lean` has the format of the numbers.
-/

namespace NAMESPACE

open Compact

set_option maxRecDepth 100000

)";

static bool IsFreeOfTheta(const FieldPoly &p) {
  for (const auto &[e, x] : p.terms) {
    if (x.size() > 1) return false;
  }
  return true;
}

// The last argument.
static std::string LeanRegions(
    const std::vector<std::vector<FieldPoly>> &regions) {
  if (regions.empty()) return "";
  std::string lists;
  for (const std::vector<FieldPoly> &region : regions) {
    std::vector<std::string> sums;
    for (const FieldPoly &p : region) {
      if (!IsFreeOfTheta(p)) {
        CHECK(regions.size() == 1) << "More than one region with theta.";
        return " true";
      }
      sums.push_back(LeanSum(p));
    }
    lists += std::format("{}[{}]", lists.empty() ? "" : ",\n     ",
                         Util::Join(sums, ", "));
  }
  return std::format("\n    [{}]", lists);
}

std::string FieldChartsForLean(const std::string &module_name,
                               const std::string &function,
                               const FieldCharts &charts) {
  const std::string name_space = module_name.substr(0, module_name.rfind('.'));
  std::string text = Util::Replace(
      Util::Replace(std::string(HEADER), "MODULE", module_name),
      "NAMESPACE", name_space);
  // With several solids, the vertices of the others are the list `others`.
  const bool one_solid = charts.more_vertices.empty();
  const std::string_view property = one_solid ? "Ok" : "OkAll others";
  const std::string_view proof = one_solid ? "ok_of_check" : "okAll_of_check";
  for (const FieldChart &chart : charts.charts) {
    CHECK(!chart.parameters.empty()) << chart.name << " has no parameters.";
    Packer packer(charts, chart);
    const BigInt v0 = ParameterScale(chart.parameters, true);
    const BigInt r0 = ParameterScale(chart.parameters, false);
    std::string arguments =
      std::format("{} {}", v0.ToString(), r0.ToString());
    for (const FieldParameter &parameter : chart.parameters) {
      const FieldPoly scaled =
        Multiply(parameter.value, parameter.of_view ? v0 : r0);
      arguments += " " + LeanSum(scaled);
    }

    text += std::format("theorem {} : ({} {}\n"
                        "    {}{}).{} {} :=\n"
                        "  Field.Chart.{} {} (by decide +kernel)\n\n",
                        chart.name, function, arguments, packer.Dims(),
                        LeanRegions(packer.Regions()), property,
                        packer.RootBox(), proof, packer.Tree().Hex());
  }
  text += std::format("end {}\n\nend\n", name_space);
  return text;
}
