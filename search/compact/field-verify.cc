// Verifies a certificate for charts over a number field; the file format is
// described in field-certificate.h, and the conditions in field-chart.h. This
// shares no code with the search. All computations are exact, except for the
// test that the corners of the field are around (1, theta, theta^2, ...).

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <format>
#include <functional>
#include <map>
#include <mutex>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "threadutil.h"
#include "util.h"

static constexpr int VARIABLES = 5;
static constexpr int MAX_POWER = 11;
static constexpr int MAX_DEPTH = 100;

// Coefficients of 1, theta, theta^2, ...
using Element = std::vector<BigRat>;
using Monomial = std::array<int, VARIABLES>;
// Without zeros.
using Polynomial = std::map<Monomial, Element>;
using PolyVec = std::array<Polynomial, 3>;

namespace {
struct Box {
  std::array<BigRat, VARIABLES> lo, hi;
};

struct Contact {
  int inner = 0, outer = 0, power = 0;
  std::array<BigRat, 3> c;
};

struct Leaf {
  Box box;
  BigRat l0, l1;
  std::vector<Contact> contacts;
  // In the file.
  int line = 0;
};

struct Skip {
  Box box;
  std::string region;
};

struct Chart {
  std::string name;
  PolyVec view, rotation;
  Polynomial scalar;
  std::optional<PolyVec> mirror;
  int multiplier_variable = 0;
  std::map<std::string, std::vector<Polynomial>> regions;
  Box root;
  std::vector<Leaf> leaves;
  std::vector<Skip> skips;
  int num_open = 0;

  // |q|^2, and |q|^2 R v for each vertex v of each solid.
  Polynomial norm;
  std::vector<std::vector<PolyVec>> turned;
  // For a mirror, the condition of the cell is that this isn't negative.
  Polynomial cell;
};
}  // namespace

static int Sign(const BigRat &x) { return BigRat::Sign(x); }

namespace {
// The field with its vertices.
struct Solid {
  int degree = 0;
  // theta^degree
  Element rule;
  double theta = 0.0;
  std::vector<Element> corners;
  // The leaves have to be correct for each of the solids.
  std::vector<std::vector<PolyVec>> solids;
  std::array<PolyVec, 3> basis;

  Element Product(const Element &a, const Element &b) const {
    std::vector<BigRat> product(2 * degree - 1, BigRat(0));
    for (int i = 0; i < degree; i++) {
      for (int j = 0; j < degree; j++) {
        product[i + j] = product[i + j] + a[i] * b[j];
      }
    }
    for (int i = 2 * degree - 2; i >= degree; i--) {
      for (int j = 0; j < degree; j++) {
        product[i - degree + j] =
          product[i - degree + j] + product[i] * rule[j];
      }
    }
    product.resize(degree);
    return product;
  }

  // Adds a term.
  static void Add(const Monomial &e, const Element &x, Polynomial *p) {
    const auto [it, fresh] = p->try_emplace(e, x);
    Element &sum = it->second;
    bool zero = true;
    for (size_t i = 0; i < x.size(); i++) {
      if (!fresh) sum[i] = sum[i] + x[i];
      if (Sign(sum[i]) != 0) zero = false;
    }
    if (zero) p->erase(it);
  }

  Polynomial Sum(const Polynomial &a, const Polynomial &b) const {
    Polynomial sum = a;
    for (const auto &[e, x] : b) Add(e, x, &sum);
    return sum;
  }

  Polynomial Product(const Polynomial &a, const Polynomial &b) const {
    Polynomial product;
    for (const auto &[e, x] : a) {
      for (const auto &[f, y] : b) {
        Monomial g = {};
        for (int i = 0; i < VARIABLES; i++) g[i] = e[i] + f[i];
        Add(g, Product(x, y), &product);
      }
    }
    return product;
  }

  Polynomial Constant(const BigRat &a) const {
    Element x(degree, BigRat(0));
    x[0] = a;
    Polynomial p;
    Add(Monomial{}, x, &p);
    return p;
  }

  Polynomial Variable(int i, int power) const {
    Element one(degree, BigRat(0));
    one[0] = BigRat(1);
    Monomial e = {};
    e[i] = power;
    return Polynomial{{e, one}};
  }

  Polynomial Difference(const Polynomial &a, const Polynomial &b) const {
    return Sum(a, Product(Constant(BigRat(-1)), b));
  }

  PolyVec Sum(const PolyVec &a, const PolyVec &b) const {
    return {Sum(a[0], b[0]), Sum(a[1], b[1]), Sum(a[2], b[2])};
  }
  PolyVec Difference(const PolyVec &a, const PolyVec &b) const {
    return {Difference(a[0], b[0]), Difference(a[1], b[1]),
            Difference(a[2], b[2])};
  }
  PolyVec Scale(const Polynomial &a, const PolyVec &v) const {
    return {Product(a, v[0]), Product(a, v[1]), Product(a, v[2])};
  }
  Polynomial Dot(const PolyVec &a, const PolyVec &b) const {
    return Sum(Sum(Product(a[0], b[0]), Product(a[1], b[1])),
               Product(a[2], b[2]));
  }
  PolyVec Cross(const PolyVec &a, const PolyVec &b) const {
    PolyVec cross;
    for (int i = 0; i < 3; i++) {
      const int j = (i + 1) % 3, k = (i + 2) % 3;
      cross[i] = Difference(Product(a[j], b[k]), Product(a[k], b[j]));
    }
    return cross;
  }

  bool IsNonnegative(const Polynomial &p, const Box &box) const {
    return TestCoefficients(p, box, false);
  }
  // Positive where x0 is above its lower end, not negative there.
  bool IsPositive(const Polynomial &p, const Box &box) const {
    return !p.empty() && TestCoefficients(p, box, true);
  }

  void CheckField() const;

 private:
  bool TestCoefficients(const Polynomial &p, const Box &box,
                        bool strict) const;
};
}  // namespace

static BigRat Binomial(int n, int k) {
  int64_t product = 1;
  for (int i = 0; i < k; i++) product = product * (n - i) / (i + 1);
  return BigRat(product);
}

// The Bernstein coefficients on [lo, hi] of the polynomial in one variable.
static std::vector<BigRat> BernsteinCoefficients(
    const std::vector<BigRat> &p, const BigRat &lo, const BigRat &hi) {
  const int n = (int)p.size() - 1;
  // With the variable y, where x = lo + (hi - lo) y.
  std::vector<BigRat> shifted(n + 1, BigRat(0));
  for (int i = n; i >= 0; i--) {
    for (int j = n; j >= 0; j--) {
      shifted[j] = shifted[j] * lo;
      if (j > 0) shifted[j] = shifted[j] + shifted[j - 1] * (hi - lo);
    }
    shifted[0] = shifted[0] + p[i];
  }
  std::vector<BigRat> coefficients;
  for (int i = 0; i <= n; i++) {
    BigRat sum(0);
    for (int j = 0; j <= i; j++) {
      sum = sum + shifted[j] * Binomial(i, j) / Binomial(n, j);
    }
    coefficients.push_back(sum);
  }
  return coefficients;
}

// For each corner of the field, no Bernstein coefficient is negative. If
// `strict`, those of the largest power of x0 - lo0 are positive.
bool Solid::TestCoefficients(const Polynomial &p, const Box &box,
                             bool strict) const {
  Monomial d = {};
  for (const auto &[e, x] : p) {
    for (int i = 0; i < VARIABLES; i++) d[i] = std::max(d[i], e[i]);
  }
  // The coefficient of a monomial is at the sum of e[i] stride[i].
  std::array<int, VARIABLES> stride = {};
  int total = 1;
  for (int i = 0; i < VARIABLES; i++) {
    stride[i] = total;
    total *= d[i] + 1;
  }

  for (const Element &corner : corners) {
    std::vector<BigRat> table(total, BigRat(0));
    for (const auto &[e, x] : p) {
      int index = 0;
      for (int i = 0; i < VARIABLES; i++) index += e[i] * stride[i];
      for (int k = 0; k < degree; k++) {
        table[index] = table[index] + corner[k] * x[k];
      }
    }
    for (int v = 0; v < VARIABLES; v++) {
      for (int start = 0; start < total; start++) {
        if (start / stride[v] % (d[v] + 1) != 0) continue;
        std::vector<BigRat> line;
        for (int k = 0; k <= d[v]; k++) {
          line.push_back(table[start + k * stride[v]]);
        }
        line = BernsteinCoefficients(line, box.lo[v], box.hi[v]);
        for (int k = 0; k <= d[v]; k++) {
          table[start + k * stride[v]] = line[k];
        }
      }
    }
    for (int k = 0; k < total; k++) {
      const bool last = k % (d[0] + 1) == d[0];
      if (Sign(table[k]) < (strict && last ? 1 : 0)) return false;
    }
  }
  return true;
}

// theta is a root, and (1, theta, theta^2, ...) is a combination of the corners
// with positive weights.
void Solid::CheckField() const {
  static constexpr double MAX_ERROR = 1e-9, MIN_WEIGHT = 1e-4;
  CHECK((int)corners.size() == degree) << "Wrong number of corners.";
  double value = std::pow(theta, degree);
  for (int i = 0; i < degree; i++) {
    value -= rule[i].ToDouble() * std::pow(theta, i);
  }
  CHECK(std::abs(value) < MAX_ERROR) << "theta isn't a root.";

  // Gauss-Jordan elimination.
  std::vector<std::vector<double>> rows;
  for (int i = 0; i < degree; i++) {
    std::vector<double> row;
    for (const Element &corner : corners) row.push_back(corner[i].ToDouble());
    row.push_back(std::pow(theta, i));
    rows.push_back(row);
  }
  for (int c = 0; c < degree; c++) {
    int pivot = c;
    for (int r = c; r < degree; r++) {
      if (std::abs(rows[r][c]) > std::abs(rows[pivot][c])) pivot = r;
    }
    std::swap(rows[c], rows[pivot]);
    CHECK(std::abs(rows[c][c]) > 1e-12) << "The corners are in a plane.";
    for (int r = 0; r < degree; r++) {
      if (r == c) continue;
      const double factor = rows[r][c] / rows[c][c];
      for (int k = c; k <= degree; k++) rows[r][k] -= factor * rows[c][k];
    }
  }
  Print("theta = {:.12g}; the weights of the corners are", theta);
  for (int c = 0; c < degree; c++) {
    const double weight = rows[c][degree] / rows[c][c];
    Print(" {:.4f}", weight);
    CHECK(weight > MIN_WEIGHT) << "theta isn't between the corners.";
  }
  Print("\n");
}

namespace {
struct Reader {
  explicit Reader(const std::string &filename) {
    int number = 0;
    for (const std::string &line : Util::ReadFileToLines(filename)) {
      number++;
      const std::string text =
        Util::NormalizeWhitespace(line.substr(0, line.find('#')));
      if (text.empty()) continue;
      lines.push_back({number, Util::Tokenize(text, ' ')});
    }
    CHECK(!lines.empty()) << filename << " is empty.";
  }

  bool NextIs(std::string_view keyword) const {
    return line < lines.size() && lines[line].second[0] == keyword;
  }
  int LineNumber() const {
    return line < lines.size() ? lines[line].first : -1;
  }

  void Begin(std::string_view keyword) {
    CHECK(NextIs(keyword)) << "Line " << LineNumber() << ": expected " <<
      keyword;
    word = 1;
  }
  void End() {
    CHECK(word == lines[line].second.size()) << "Line " << LineNumber() <<
      " is too long.";
    line++;
  }
  const std::string &Word() {
    CHECK(word < lines[line].second.size()) << "Line " << LineNumber() <<
      " is too short.";
    return lines[line].second[word++];
  }

  int Int(int limit) {
    const std::string &text = Word();
    const std::optional<int64_t> value = Util::ParseInt64Opt(text);
    CHECK(value.has_value() && value.value() >= 0 && value.value() < limit) <<
      "Line " << LineNumber() << ": bad number " << text;
    return (int)value.value();
  }

  BigRat Number() {
    const std::string &text = Word();
    const size_t slash = text.find('/');
    auto ToInt = [&](std::string_view digits) {
      const std::string_view rest =
        digits.starts_with("-") ? digits.substr(1) : digits;
      CHECK(!rest.empty() &&
            rest.find_first_not_of("0123456789") == std::string::npos) <<
        "Line " << LineNumber() << ": bad number " << text;
      return BigInt(digits);
    };
    if (slash == std::string::npos) return BigRat(ToInt(text));
    const BigInt denominator = ToInt(text.substr(slash + 1));
    CHECK(BigInt::Sign(denominator) > 0) << text;
    return BigRat(ToInt(text.substr(0, slash)), denominator);
  }

  Element ReadElement() {
    Element x;
    for (int i = 0; i < solid.degree; i++) x.push_back(Number());
    return x;
  }

  PolyVec ReadVector() {
    PolyVec v;
    for (Polynomial &p : v) Solid::Add(Monomial{}, ReadElement(), &p);
    return v;
  }

  Polynomial ReadPolynomial() {
    static constexpr int MAX_TERMS = 1000;
    Polynomial p;
    const int num_terms = Int(MAX_TERMS);
    for (int i = 0; i < num_terms; i++) {
      const Element x = ReadElement();
      Monomial e = {};
      for (int &power : e) power = Int(MAX_POWER + 1);
      Solid::Add(e, x, &p);
    }
    return p;
  }

  void ReadSolid() {
    static constexpr int MAX_DEGREE = 8;
    Begin("field");
    solid.degree = Int(MAX_DEGREE + 1);
    CHECK(solid.degree > 0);
    solid.rule = ReadElement();
    End();
    Begin("theta");
    solid.theta = Util::ParseDouble(Word());
    End();
    while (NextIs("corner")) {
      Begin("corner");
      solid.corners.push_back(ReadElement());
      CHECK(solid.corners.back()[0] == 1) << "A corner has to begin with 1.";
      End();
    }
    do {
      if (!solid.solids.empty()) {
        Begin("solid");
        End();
      }
      std::vector<PolyVec> &vertices = solid.solids.emplace_back();
      while (NextIs("vertex")) {
        Begin("vertex");
        vertices.push_back(ReadVector());
        End();
      }
      CHECK(vertices.size() == solid.solids[0].size()) <<
        "The solids have different numbers of vertices.";
    } while (NextIs("solid"));
    for (PolyVec &b : solid.basis) {
      Begin("basis");
      b = ReadVector();
      End();
    }
    // This is for Lean.
    if (NextIs("factors")) line++;
  }

  void ReadTree(const Box &box, int depth, Chart *chart) {
    CHECK(depth < MAX_DEPTH);
    if (NextIs("split")) {
      Begin("split");
      const int axis = Int(VARIABLES);
      End();
      const BigRat middle = (box.lo[axis] + box.hi[axis]) / BigRat(2);
      Box low = box, high = box;
      low.hi[axis] = middle;
      high.lo[axis] = middle;
      ReadTree(low, depth + 1, chart);
      ReadTree(high, depth + 1, chart);

    } else if (NextIs("skip")) {
      Begin("skip");
      chart->skips.push_back(Skip{.box = box, .region = Word()});
      End();

    } else if (NextIs("open")) {
      Begin("open");
      chart->num_open++;
      End();

    } else {
      Leaf leaf = {.box = box, .line = LineNumber()};
      Begin("leaf");
      leaf.l0 = Number();
      leaf.l1 = Number();
      End();
      while (NextIs("contact")) {
        Begin("contact");
        Contact contact;
        contact.inner = Int((int)solid.solids[0].size());
        contact.outer = Int((int)solid.solids[0].size());
        contact.power = Int(MAX_POWER + 1);
        for (BigRat &x : contact.c) x = Number();
        leaf.contacts.push_back(contact);
        End();
      }
      chart->leaves.push_back(leaf);
    }
  }

  Chart ReadChart() {
    Chart chart;
    Begin("chart");
    chart.name = Word();
    End();
    for (int i = 0; i < 3; i++) {
      Begin("view");
      CHECK(Int(3) == i) << "Line " << LineNumber();
      chart.view[i] = ReadPolynomial();
      End();
    }
    for (int i = 0; i < 4; i++) {
      Begin("quaternion");
      CHECK(Int(4) == i) << "Line " << LineNumber();
      (i == 0 ? chart.scalar : chart.rotation[i - 1]) = ReadPolynomial();
      End();
    }
    if (NextIs("mirror")) {
      Begin("mirror");
      chart.multiplier_variable = Int(VARIABLES);
      chart.mirror = ReadVector();
      End();
    }
    while (NextIs("region")) {
      Begin("region");
      const std::string &name = Word();
      chart.regions[name].push_back(ReadPolynomial());
      End();
    }
    // These lines are for Lean.
    while (NextIs("parameter")) line++;
    Begin("root");
    for (int i = 0; i < VARIABLES; i++) {
      chart.root.lo[i] = Number();
      chart.root.hi[i] = Number();
      CHECK(chart.root.lo[i] < chart.root.hi[i]) << "Line " << LineNumber();
    }
    CHECK(Sign(chart.root.lo[0]) >= 0) << "x0 is negative.";
    End();
    ReadTree(chart.root, 0, &chart);
    return chart;
  }

  Solid solid;

  // The number of a line, and its words.
  std::vector<std::pair<int, std::vector<std::string>>> lines;
  size_t line = 0, word = 0;
};
}  // namespace

static void Prepare(const Solid &solid, Chart *chart) {
  const Polynomial &q = chart->scalar;
  const PolyVec &u = chart->rotation;
  const PolyVec &n = chart->view;
  const Polynomial qq = solid.Product(q, q), uu = solid.Dot(u, u);
  const Polynomial two = solid.Constant(BigRat(2));
  chart->norm = solid.Sum(qq, uu);
  for (const std::vector<PolyVec> &vertices : solid.solids) {
    std::vector<PolyVec> &turned = chart->turned.emplace_back();
    for (const PolyVec &v : vertices) {
      // (q^2 - |u|^2) v + 2 (u.v) u + 2 q (u x v)
      const PolyVec along =
        solid.Scale(solid.Product(two, solid.Dot(u, v)), u);
      const PolyVec across =
        solid.Scale(solid.Product(two, q), solid.Cross(u, v));
      turned.push_back(
          solid.Sum(solid.Scale(solid.Difference(qq, uu), v),
                    solid.Sum(along, across)));
    }
  }
  if (chart->mirror.has_value()) {
    // |m|^2 q^2 |n|^2 - (q (n.m) + u.(m x n))^2
    const PolyVec &m = chart->mirror.value();
    const Polynomial t = solid.Sum(solid.Product(q, solid.Dot(n, m)),
                                   solid.Dot(u, solid.Cross(m, n)));
    const Polynomial mm = solid.Dot(m, m), nn = solid.Dot(n, n);
    chart->cell = solid.Difference(solid.Product(solid.Product(mm, qq), nn),
                                   solid.Product(t, t));
  }
}

// Returns the reason if the leaf isn't correct for solid number k.
static std::optional<std::string> TestLeaf(
    const Solid &solid, const Chart &chart, const Leaf &leaf, int k) {
  const std::vector<PolyVec> &vertices = solid.solids[k];
  Polynomial value;
  std::map<int, std::array<BigRat, 3>> sums;
  bool nonzero = false;
  for (const Contact &contact : leaf.contacts) {
    PolyVec c;
    std::array<BigRat, 3> &sum = sums[contact.power];
    for (int i = 0; i < 3; i++) {
      sum[i] = sum[i] + contact.c[i];
      c = solid.Sum(c, solid.Scale(solid.Constant(contact.c[i]),
                                   solid.basis[i]));
    }
    // The direction in the plane of the shadows.
    const PolyVec h = solid.Cross(chart.view, c);
    const PolyVec &outer = vertices[contact.outer];
    for (const PolyVec &other : vertices) {
      const Polynomial support = solid.Dot(h, solid.Difference(outer, other));
      if (!solid.IsNonnegative(support, leaf.box)) {
        return std::format("vertex {} isn't extreme", contact.outer);
      }
    }
    const PolyVec difference =
      solid.Difference(chart.turned[k][contact.inner],
                       solid.Scale(chart.norm, outer));
    value = solid.Sum(value, solid.Product(solid.Variable(0, contact.power),
                                           solid.Dot(h, difference)));
    for (const PolyVec &b : solid.basis) {
      const Polynomial part = solid.Dot(h, b);
      const Polynomial negative = solid.Difference(Polynomial{}, part);
      nonzero = nonzero || solid.IsPositive(part, leaf.box) ||
        solid.IsPositive(negative, leaf.box);
    }
  }

  if (!nonzero) return "all directions can be 0";
  for (const auto &[power, sum] : sums) {
    for (const BigRat &x : sum) {
      if (Sign(x) != 0) return std::format("the sum for x0^{} isn't 0", power);
    }
  }
  if (Sign(leaf.l0) != 0 || Sign(leaf.l1) != 0) {
    const int variable = chart.multiplier_variable;
    if (!chart.mirror.has_value()) return "there is no mirror";
    if (Sign(leaf.l0) < 0 || Sign(leaf.l1) < 0 ||
        Sign(leaf.box.lo[variable]) < 0) {
      return "a multiplier can be negative";
    }
    const Polynomial multiplier =
      solid.Sum(solid.Constant(leaf.l0),
                solid.Product(solid.Constant(leaf.l1),
                              solid.Variable(variable, 1)));
    value = solid.Difference(value, solid.Product(multiplier, chart.cell));
  }
  if (!solid.IsNonnegative(value, leaf.box)) return "the sum can be negative";
  return std::nullopt;
}

static bool TestSkip(const Solid &solid, const Chart &chart,
                     const Skip &skip) {
  const auto it = chart.regions.find(skip.region);
  if (it == chart.regions.end()) return false;
  for (const Polynomial &p : it->second) {
    if (!solid.IsNonnegative(p, skip.box)) return false;
  }
  return true;
}

int main(int argc, char **argv) {
  ANSI::Init();
  CHECK(argc == 2 || argc == 3) <<
    "Usage: ./field-verify.exe CERTIFICATE [THREADS]";
  const int threads = argc == 3 ? (int)Util::ParseInt64(argv[2], 8) : 8;

  Reader reader(argv[1]);
  reader.ReadSolid();
  const Solid &solid = reader.solid;
  solid.CheckField();
  std::vector<Chart> charts;
  while (reader.line < reader.lines.size()) {
    charts.push_back(reader.ReadChart());
    Prepare(solid, &charts.back());
  }

  // Pairs of a chart and a leaf.
  std::vector<std::pair<int, int>> jobs;
  int num_open = 0, num_skips = 0, num_wrong = 0;
  for (int c = 0; c < (int)charts.size(); c++) {
    const Chart &chart = charts[c];
    num_open += chart.num_open;
    for (int i = 0; i < (int)chart.leaves.size(); i++) jobs.push_back({c, i});
    for (const Skip &skip : chart.skips) {
      num_skips++;
      if (TestSkip(solid, chart, skip)) continue;
      num_wrong++;
      Print(ARED("WRONG") " {}: a box isn't in the region {}\n", chart.name,
            skip.region);
    }
  }
  std::mutex mutex;
  ParallelComp((int64_t)jobs.size(), [&](int64_t job) {
    const auto &[c, i] = jobs[job];
    const Leaf &leaf = charts[c].leaves[i];
    std::optional<std::string> reason;
    for (int k = 0; k < (int)solid.solids.size() && !reason.has_value(); k++) {
      reason = TestLeaf(solid, charts[c], leaf, k);
    }
    if (!reason.has_value()) return;
    const std::lock_guard<std::mutex> lock(mutex);
    num_wrong++;
    Print(ARED("WRONG") " {}, line {}: {}\n", charts[c].name, leaf.line,
          reason.value());
  }, threads);

  if (solid.solids.size() > 1) {
    Print("For each solid between {} solids:\n", solid.solids.size());
  }
  Print("{} charts, {} leaves, {} in a region, {} open, {} wrong\n",
        charts.size(), jobs.size(), num_skips, num_open, num_wrong);
  if (charts.empty() || num_open > 0 || num_wrong > 0) {
    Print(ARED("NOT CORRECT") "\n");
    return 1;
  }
  Print(AGREEN("OK") "\n");
  return 0;
}
