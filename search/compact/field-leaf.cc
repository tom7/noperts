#include "field-leaf.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <map>
#include <optional>
#include <set>
#include <utility>
#include <vector>

#include "arcfour.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "chart-poly.h"
#include "exact-program.h"
#include "field-chart.h"
#include "field-poly.h"
#include "max-margin.h"
#include "randutil.h"
#include "shadow.h"
#include "vec3.h"

// How many pairs of vertices the linear program gets. If the solution can't be
// rounded, other numbers are tried.
static constexpr int NUM_PAIRS = 20;
static constexpr int OTHER_NUM_PAIRS[] = {10, 14, 30};

// The poses for the guesses. The first ones are corners of the box.
static constexpr int NUM_POSES = 64;
static constexpr int NUM_CORNER_POSES = 24;
// An inner vertex can touch an edge if it is closer than this. (The vertices
// have about the size 4.)
static constexpr double MAX_GAP = 0.02;
// Coefficients below this fraction of the others count as 0.
static constexpr double TINY = 1e-10;
// Parts of a solution below this fraction of the largest one are left out; the
// second one is for when the first one fails.
static constexpr double NEGLIGIBLE[] = {1e-5, 1e-8};

// The scales for rounding are 2^(i / 4).
static constexpr int NUM_SCALES = 120;
// The linear program is solved at most this many times for a box and a number
// of pairs, with different contacts left out.
static constexpr int MAX_ATTEMPTS = 12;
// See corners_are_close.
static constexpr double CLOSE_CORNER = 1e-3;
static constexpr int64_t MAX_INTEGER = int64_t{1} << 28;

// The index of -v for each vertex v, or an empty list if one doesn't exist.
static std::vector<int> OppositeVertices(
    const std::vector<FieldPolyVec> &vertices) {
  std::vector<int> opposite;
  for (const FieldPolyVec &v : vertices) {
    for (int k = 0; k < (int)vertices.size(); k++) {
      const FieldPolyVec sum = v - Scale(vertices[k], FieldPoly(-1));
      if (sum[0].IsZero() && sum[1].IsZero() && sum[2].IsZero()) {
        opposite.push_back(k);
        break;
      }
    }
  }
  if (opposite.size() < vertices.size()) opposite.clear();
  return opposite;
}

FieldLeafSearch::FieldLeafSearch(const FieldCharts &charts,
                                 const FieldChart &chart) :
    charts(charts), chart(chart),
    opposite(OppositeVertices(charts.vertices)),
    norm_squared(NormSquared(chart)) {
  const Field &field = charts.field;
  for (const FieldPolyVec &v : charts.vertices) {
    Vec3 approximate = {};
    for (int i = 0; i < 3; i++) {
      approximate[i] = AtTheta(field, v[i]).Eval({});
    }
    vertices.push_back(approximate);
    turned.push_back(Turn(chart, v));
  }
  quaternion[0] = AtTheta(field, chart.scalar);
  for (int i = 0; i < 3; i++) {
    quaternion[i + 1] = AtTheta(field, chart.rotation[i]);
    view[i] = AtTheta(field, chart.view[i]);
  }
  size = AtTheta(field, chart.size);
  // For rational numbers there is only one corner, it has no coordinate for
  // theta, and it is exact.
  corners_are_close = field.Degree() > 1;
  if (corners_are_close) {
    for (const std::vector<BigRat> &corner : field.corners) {
      if (std::abs(corner[1].ToDouble() - field.theta) > CLOSE_CORNER) {
        corners_are_close = false;
      }
    }
  }

  Exponents rotation_degree = {};
  RaiseDegree(chart.scalar, &rotation_degree);
  for (int i = 0; i < 3; i++) {
    RaiseDegree(chart.rotation[i], &rotation_degree);
    RaiseDegree(chart.view[i], &support_degree);
  }
  for (int i = 0; i < NUM_VARIABLES; i++) {
    value_degree[i] = support_degree[i] + 2 * rotation_degree[i];
  }
  value_degree[0] += MAX_FIELD_POWER;

  if (chart.mirror.has_value()) {
    const FieldPoly g = FieldPoly() - CellInequality(chart);
    const FieldPoly x = FieldPoly::Variable(chart.multiplier_variable);
    for (const FieldPoly &p : {g, x * g}) {
      subtracted.push_back(MakeCoefficient(p));
      RaiseDegree(p, &value_degree);
    }
  }
}

static Vec3 Difference(const Vec3 &a, const Vec3 &b) {
  return Add(a, Scale(b, -1.0));
}

// The corners of the shadow in the direction n, in the order around it, and a
// point inside.
static std::pair<std::vector<int>, Vec3> CyclicShadow(
    const std::vector<Vec3> &vertices, const Vec3 &n) {
  const std::vector<int> corners = ShadowCorners(vertices, n);
  Vec3 center = {};
  for (int k : corners) {
    center = Add(center, Scale(vertices[k], 1.0 / (double)corners.size()));
  }
  // Two directions in the plane.
  const Vec3 across = Cross(n, Difference(vertices[corners[0]], center));
  const Vec3 along = Scale(Cross(across, n), 1.0 / std::sqrt(Dot(n, n)));
  std::vector<std::pair<double, int>> order;
  for (int k : corners) {
    const Vec3 v = Difference(vertices[k], center);
    order.push_back({std::atan2(Dot(v, across), Dot(v, along)), k});
  }
  std::sort(order.begin(), order.end());
  std::vector<int> cycle;
  for (const auto &[angle, k] : order) cycle.push_back(k);
  return {cycle, center};
}

FieldLeafSearch::Guess FieldLeafSearch::GuessContacts(
    const ChartBox &box) const {
  ArcFour rc("contacts");
  std::map<Pair, double> scores;
  std::set<int> corners;
  for (int pose = 0; pose < NUM_POSES; pose++) {
    std::array<double, NUM_VARIABLES> x = {};
    for (int i = 0; i < NUM_VARIABLES; i++) {
      double t = pose < NUM_CORNER_POSES ? RandTo(&rc, 2) : RandDouble(&rc);
      // Sometimes much closer to 0.
      const bool small = i < 3 && box.lo[i] == 0.0;
      if (small && pose % 3 == 1) t = std::pow(10.0, -3.0 * RandDouble(&rc));
      if (small && t == 0.0) t = 0.003;
      x[i] = box.lo[i] + t * box.Width(i);
    }

    Vec3 n = {}, u = {};
    const double scalar = quaternion[0].Eval(x);
    for (int i = 0; i < 3; i++) {
      n[i] = view[i].Eval(x);
      u[i] = quaternion[i + 1].Eval(x);
    }
    const double uu = Dot(u, u), norm = scalar * scalar + uu;
    std::vector<Vec3> inner;
    for (const Vec3 &v : vertices) {
      const Vec3 image =
        Add(Scale(v, scalar * scalar - uu),
            Add(Scale(u, 2.0 * Dot(u, v)), Scale(Cross(u, v), 2.0 * scalar)));
      inner.push_back(Scale(image, 1.0 / norm));
    }

    const auto &[shadow, center] = CyclicShadow(vertices, n);
    corners.insert(shadow.begin(), shadow.end());
    for (size_t e = 0; e < shadow.size(); e++) {
      const int a = shadow[e], b = shadow[(e + 1) % shadow.size()];
      // The outer normal of the edge, with length 1.
      Vec3 normal = Cross(Difference(vertices[b], vertices[a]), n);
      normal = Scale(normal, 1.0 / std::sqrt(Dot(normal, normal)));
      if (Dot(normal, Difference(vertices[a], center)) < 0.0) {
        normal = Scale(normal, -1.0);
      }

      std::vector<std::pair<double, int>> gaps;
      for (int i = 0; i < (int)inner.size(); i++) {
        gaps.push_back({Dot(normal, Difference(vertices[a], inner[i])), i});
      }
      std::sort(gaps.begin(), gaps.end());
      for (int rank = 0; rank < 2; rank++) {
        const auto &[gap, i] = gaps[rank];
        if (gap > MAX_GAP) continue;
        for (int j : {a, b}) {
          Pair pair = {i, j};
          if (!opposite.empty()) {
            pair = std::min(pair, Pair{opposite[i], opposite[j]});
          }
          scores[pair] += (rank == 0 ? 1.0 : 0.3) * (i == j ? 2.0 : 1.0);
        }
      }
    }
  }

  std::vector<std::pair<double, Pair>> order;
  for (const auto &[pair, score] : scores) order.push_back({-score, pair});
  std::sort(order.begin(), order.end());
  Guess guess;
  for (const auto &[score, pair] : order) guess.pairs.push_back(pair);
  guess.corners.assign(corners.begin(), corners.end());
  return guess;
}

FieldLeafSearch::Coefficient FieldLeafSearch::MakeCoefficient(
    const FieldPoly &p) const {
  return {.at_corners = AtCorners(charts.field, p),
          .parts = Parts(charts.field, p)};
}

const FieldLeafSearch::Coefficients &FieldLeafSearch::Value(const Pair &pair) {
  auto [it, fresh] = values.try_emplace(pair);
  if (fresh) {
    const auto &[inner, outer] = pair;
    // (n x b).w = b.(w x n)
    const FieldPolyVec direction =
      Cross(turned[inner] - Scale(charts.vertices[outer], norm_squared),
            chart.view);
    for (int i = 0; i < 3; i++) {
      it->second[i] = MakeCoefficient(Dot(charts.basis[i], direction));
    }
  }
  return it->second;
}

const FieldLeafSearch::Coefficients &FieldLeafSearch::Support(int outer,
                                                              int other) {
  auto [it, fresh] = supports.try_emplace(Pair{outer, other});
  if (fresh) {
    const FieldPolyVec direction =
      Cross(charts.vertices[outer] - charts.vertices[other], chart.view);
    for (int i = 0; i < 3; i++) {
      it->second[i] = MakeCoefficient(Dot(charts.basis[i], direction));
    }
  }
  return it->second;
}

// p times a power of x0.
static Poly TimesPower(const Poly &p, int power) {
  Poly product;
  for (const auto &[e, coefficient] : p.terms) {
    Exponents f = e;
    f[0] += power;
    product.terms[f] = coefficient;
  }
  return product;
}

template<class T>
std::vector<std::vector<T>> FieldLeafSearch::BalanceRows(
    const std::vector<FieldContact> &contacts, size_t width) const {
  std::vector<std::vector<T>> rows;
  if (!opposite.empty()) return rows;
  for (int power = 0; power <= MAX_FIELD_POWER; power++) {
    for (int i = 0; i < 3; i++) {
      std::vector<T> row(width, T(0));
      bool any = false;
      for (size_t k = 0; k < contacts.size(); k++) {
        if (contacts[k].power != power) continue;
        row[3 * k + i] = T(1);
        any = true;
      }
      if (any) rows.push_back(row);
    }
  }
  return rows;
}

// Adds one inequality for each entry of the columns, for the variables from
// `first` on. They are divided by the largest number in the row, or by the
// weight if that is larger.
static void AddRows(const std::vector<std::vector<double>> &columns, int first,
                    int num_z, const std::vector<double> &weights,
                    MarginProgram *program) {
  for (size_t r = 0; r < columns[0].size(); r++) {
    double largest = 0.0;
    for (const std::vector<double> &column : columns) {
      largest = std::max(largest, std::abs(column[r]));
    }
    if (largest < 1e-12) continue;
    const double weight = weights.empty() ? 0.0 : std::max(0.0, weights[r]);
    const double scale = 1.0 / std::max(largest, weight);
    std::vector<double> row(num_z, 0.0);
    for (size_t j = 0; j < columns.size(); j++) {
      const double x = columns[j][r];
      if (std::abs(x) >= TINY * largest) row[first + j] = x * scale;
    }
    program->inequalities.push_back(row);
    program->weights.push_back(weight * scale);
  }
}

std::optional<FieldWitness> FieldLeafSearch::Round(
    const ChartBox &box, const std::vector<FieldContact> &contacts,
    const std::vector<double> &norm, std::vector<ContactId> *irrational) {
  ExactProgram program;
  program.num_free = 3 * (int)contacts.size();
  program.num_z = program.num_free + (int)subtracted.size();
  program.norm = norm;
  program.strict_margin = 2e-8;
  program.perturbation = 1e-10;

  // The rows of all inequalities, for one of the polynomials of each
  // coefficient. Their order doesn't depend on which one it is.
  auto Rows = [&](auto Get) {
    std::vector<RatRow> rows;
    // Adds the inequalities for some variables, from the first one on.
    auto Add = [&](const std::vector<std::vector<BigRat>> &columns,
                   int first) {
      for (size_t r = 0; r < columns[0].size(); r++) {
        RatRow row(program.num_z);
        for (size_t j = 0; j < columns.size(); j++) {
          row[first + j] = columns[j][r];
        }
        rows.push_back(row);
      }
    };
    std::vector<std::vector<BigRat>> columns;
    for (int k = 0; k < (int)contacts.size(); k++) {
      const FieldContact &contact = contacts[k];
      for (const Coefficient &p : Value({contact.inner, contact.outer})) {
        columns.push_back(BernsteinExact(TimesPower(Get(p), contact.power),
                                         value_degree, box));
      }
      for (int other = 0; other < (int)vertices.size(); other++) {
        if (other == contact.outer) continue;
        std::vector<std::vector<BigRat>> support;
        for (const Coefficient &p : Support(contact.outer, other)) {
          support.push_back(BernsteinExact(Get(p), support_degree, box));
        }
        Add(support, 3 * k);
      }
    }
    for (const Coefficient &p : subtracted) {
      columns.push_back(BernsteinExact(Get(p), value_degree, box));
    }
    Add(columns, 0);
    return rows;
  };

  std::vector<RatRow> at_corners;
  for (int corner = 0; corner < (int)charts.field.corners.size(); corner++) {
    for (const RatRow &row : Rows([corner](const Coefficient &p) {
        return p.at_corners[corner];
      })) {
      if (!IsZeroRow(row)) at_corners.push_back(row);
    }
  }
  std::sort(at_corners.begin(), at_corners.end());
  at_corners.erase(std::unique(at_corners.begin(), at_corners.end()),
                   at_corners.end());
  program.equalities = BalanceRows<BigRat>(contacts, program.num_z);

  std::vector<double> z;
  if (corners_are_close) {
    ExactProgram at_theta = program;
    at_theta.theta = charts.field.theta;
    for (int part = 0; part < charts.field.Degree(); part++) {
      const std::vector<RatRow> rows = Rows([part](const Coefficient &p) {
          return p.parts[part];
        });
      at_theta.field_inequalities.resize(rows.size());
      for (size_t r = 0; r < rows.size(); r++) {
        at_theta.field_inequalities[r].push_back(rows[r]);
      }
    }
    std::erase_if(at_theta.field_inequalities,
                  [](const std::vector<RatRow> &parts) {
                    return std::all_of(parts.begin(), parts.end(), IsZeroRow);
                  });
    std::set<std::set<int>> rows;
    if (!FindEqualities(&at_theta, &solver, &num_programs, &z, &rows)) {
      std::set<int> indices;
      for (const std::set<int> &variables : rows) {
        for (int j : variables) indices.insert(j / 3);
      }
      for (int k : indices) {
        irrational->push_back({{contacts[k].inner, contacts[k].outer},
                               contacts[k].power});
      }
      return std::nullopt;
    }
    program.equalities = at_theta.equalities;
  }
  program.inequalities = at_corners;
  if (!FindEqualities(&program, &solver, &num_programs, &z)) {
    return std::nullopt;
  }
  const SolvedEqualities solved(program.equalities);
  const InequalityTest test(at_corners);
  std::vector<bool> is_pivot(program.num_z, false);
  for (int pivot : solved.pivots) is_pivot[pivot] = true;
  const double largest = MaxAbs(z);

  for (int i = 0; i < NUM_SCALES; i++) {
    const double scale = std::exp2(i / 4.0);
    RatRow rounded(program.num_z);
    for (int j = 0; j < program.num_z; j++) {
      if (is_pivot[j]) continue;
      rounded[j] = BigRat((int64_t)std::llround(z[j] / largest * scale));
    }
    if (IsZeroRow(rounded)) continue;
    solved.Complete(&rounded);
    if (IsZeroRow(rounded) || !test.Satisfied(rounded)) continue;
    MakePrimitive(&rounded);

    bool fits = true;
    auto ToInt = [&fits](const BigRat &x) {
      const std::optional<int64_t> integer = x.Numerator().ToInt();
      if (!integer.has_value() || std::abs(integer.value()) > MAX_INTEGER) {
        fits = false;
        return int64_t{0};
      }
      return integer.value();
    };
    FieldWitness witness;
    for (size_t k = 0; k < contacts.size(); k++) {
      FieldContact contact = contacts[k];
      for (int j = 0; j < 3; j++) contact.c[j] = ToInt(rounded[3 * k + j]);
      if (contact.c == Int3{0, 0, 0}) continue;
      witness.contacts.push_back(contact);
      if (opposite.empty()) continue;
      witness.contacts.push_back({
          .inner = opposite[contact.inner],
          .outer = opposite[contact.outer],
          .power = contact.power,
          .c = {-contact.c[0], -contact.c[1], -contact.c[2]}});
    }
    for (size_t g = 0; g < subtracted.size(); g++) {
      const BigRat &x = rounded[program.num_free + g];
      // The opposite contacts double the value.
      witness.multipliers[g] = (opposite.empty() ? 1 : 2) * ToInt(x);
      if (BigRat::Sign(x) < 0) fits = false;
    }
    if (fits && FindDirection(charts, chart, box, witness).has_value()) {
      return witness;
    }
  }
  return std::nullopt;
}

FieldLeafSearch::Result FieldLeafSearch::CloseWith(const ChartBox &box,
                                                   const Guess &guess,
                                                   int max_pairs,
                                                   const std::set<ContactId>
                                                     &excluded,
                                                   std::vector<ContactId>
                                                     *irrational) {
  std::vector<FieldContact> contacts;
  for (int k = 0; k < std::min(max_pairs, (int)guess.pairs.size()); k++) {
    for (int power = 0; power <= MAX_FIELD_POWER; power++) {
      if (excluded.contains({guess.pairs[k], power})) continue;
      contacts.push_back({.inner = guess.pairs[k].first,
                          .outer = guess.pairs[k].second,
                          .power = power});
    }
  }
  if (contacts.empty()) return {};

  MarginProgram program;
  program.num_free = 3 * (int)contacts.size();
  const int num_z = program.num_free + (int)subtracted.size();
  program.norm.assign(num_z, 0.0);
  std::array<double, NUM_VARIABLES> middle = {};
  for (int i = 0; i < NUM_VARIABLES; i++) {
    middle[i] = (box.lo[i] + box.hi[i]) / 2.0;
  }

  // Only the corners of the outer shadow matter here, and one corner of the
  // field.
  std::vector<std::vector<double>> support(3);
  for (int k = 0; k < (int)contacts.size(); k++) {
    for (int other : guess.corners) {
      if (other == contacts[k].outer) continue;
      const Coefficients &p = Support(contacts[k].outer, other);
      for (int i = 0; i < 3; i++) {
        Bernstein(p[i].at_corners[0], support_degree, box, &support[i]);
        program.norm[3 * k + i] += 0.04 * p[i].at_corners[0].Eval(middle);
      }
      AddRows(support, 3 * k, num_z, {}, &program);
    }
  }
  std::vector<double> weights;
  Bernstein(size, value_degree, box, &weights);
  for (int corner = 0; corner < (int)charts.field.corners.size(); corner++) {
    std::vector<std::vector<double>> columns(num_z);
    for (int k = 0; k < (int)contacts.size(); k++) {
      const Coefficients &p = Value({contacts[k].inner, contacts[k].outer});
      for (int i = 0; i < 3; i++) {
        Bernstein(TimesPower(p[i].at_corners[corner], contacts[k].power),
                  value_degree, box, &columns[3 * k + i]);
      }
    }
    for (size_t g = 0; g < subtracted.size(); g++) {
      Bernstein(subtracted[g].at_corners[corner], value_degree, box,
                &columns[program.num_free + g]);
    }
    AddRows(columns, 0, num_z, weights, &program);
  }
  program.equalities = BalanceRows<double>(contacts, num_z);

  MarginSolution solution;
  num_programs++;
  if (!solver.Solve(program, &solution)) return {};
  Result result = {.margin = solution.margin};
  if (irrational == nullptr || solution.margin < MIN_FIELD_MARGIN) {
    return result;
  }

  const double largest = MaxAbs(solution.z);
  std::vector<FieldContact> previous;
  for (double negligible : NEGLIGIBLE) {
    std::vector<FieldContact> used;
    std::vector<double> norm;
    for (size_t k = 0; k < contacts.size(); k++) {
      const Vec3 c = {solution.z[3 * k], solution.z[3 * k + 1],
                      solution.z[3 * k + 2]};
      if (MaxAbs({c[0], c[1], c[2]}) <= negligible * largest) continue;
      used.push_back(contacts[k]);
      for (int i = 0; i < 3; i++) norm.push_back(program.norm[3 * k + i]);
    }
    if (used == previous) break;
    previous = used;
    norm.resize(norm.size() + subtracted.size(), 0.0);
    result.witness = Round(box, used, norm, irrational);
    if (result.witness.has_value()) break;
  }
  return result;
}

double FieldLeafSearch::Margin(const ChartBox &box) {
  return CloseWith(box, GuessContacts(box), NUM_PAIRS, {}, nullptr).margin;
}

FieldLeafSearch::Result FieldLeafSearch::CloseWithout(const ChartBox &box,
                                                      const Guess &guess,
                                                      int max_pairs) {
  Result first;
  int attempts = 0;
  std::set<std::set<ContactId>> tried;
  // The last one is next, so this goes on with a set before it tries others.
  std::vector<std::set<ContactId>> stack = {{}};
  while (!stack.empty() && attempts < MAX_ATTEMPTS) {
    const std::set<ContactId> excluded = stack.back();
    stack.pop_back();
    if (!tried.insert(excluded).second) continue;
    std::vector<ContactId> irrational;
    const Result result =
      CloseWith(box, guess, max_pairs, excluded, &irrational);
    if (result.witness.has_value()) return result;
    if (attempts == 0) first = result;
    attempts++;

    std::reverse(irrational.begin(), irrational.end());
    for (const ContactId &contact : irrational) {
      std::set<ContactId> more = excluded;
      more.insert(contact);
      stack.push_back(more);
    }
  }
  return first;
}

FieldLeafSearch::Result FieldLeafSearch::Close(const ChartBox &box) {
  const Guess guess = GuessContacts(box);
  Result result = CloseWithout(box, guess, NUM_PAIRS);
  for (int num_pairs : OTHER_NUM_PAIRS) {
    if (result.witness.has_value()) break;
    if (result.margin < MIN_FIELD_MARGIN) break;
    const Result other = CloseWithout(box, guess, num_pairs);
    if (other.witness.has_value()) result = other;
  }
  return result;
}
