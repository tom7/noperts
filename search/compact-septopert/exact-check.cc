#include "exact-check.h"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <format>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "bignum/polynomial.h"
#include "util.h"

namespace {

constexpr int NUM_VARS = 5;
// The first one is s, a factor of the contacts' directions.
constexpr std::array<const char *, NUM_VARS> VARS = {
  "s", "x1", "x2", "a", "b"};

using Vec = std::array<Polynomial, 3>;
using IntVec = std::array<BigInt, 3>;

struct Range {
  BigRat lo, hi;
};
using Box = std::array<Range, NUM_VARS>;

// A vertex of the rotated solid isn't beyond a vertex of the fixed one.
struct Pair {
  int inner = 0;
  int outer = 0;
  int power = 0;
};

struct Chart {
  std::string name;
  Box root;
  Vec n, w;
  std::vector<Polynomial> mult;
  std::vector<Pair> pairs;
  // The nodes of the tree in preorder, one line each.
  std::vector<std::string> tree;
};

Polynomial Dot(const Vec &a, const Vec &b) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

Polynomial Dot(const IntVec &a, const Vec &b) {
  Polynomial sum;
  for (int i = 0; i < 3; i++) sum = sum + b[i] * BigRat(a[i]);
  return sum;
}

Vec Cross(const Vec &a, const Vec &b) {
  return {a[1] * b[2] - a[2] * b[1],
          a[2] * b[0] - a[0] * b[2],
          a[0] * b[1] - a[1] * b[0]};
}

Vec Constant(const std::array<int64_t, 3> &v) {
  return {Polynomial(BigInt(v[0])), Polynomial(BigInt(v[1])),
          Polynomial(BigInt(v[2]))};
}

BigRat Binomial(int n, int k) {
  if (k < 0 || k > n) return BigRat(0);
  BigRat r(1);
  for (int i = 0; i < k; i++) r = r * BigRat(n - i, i + 1);
  return r;
}

// Coefficient k of x^j in the Bernstein basis of degree n on [lo, hi]: the
// polar form of x^j at k times hi and n - k times lo.
BigRat BernsteinCoefficient(int j, int k, int n, const Range &range) {
  BigRat sum(0);
  for (int m = 0; m <= j; m++) {
    sum += Binomial(k, m) * Binomial(n - k, j - m) *
      BigRat::Pow(range.hi, m) * BigRat::Pow(range.lo, j - m);
  }
  return sum / Binomial(n, j);
}

enum class Sign {
  ZERO,
  // Positive in the interior of the box.
  POSITIVE,
  // Not known to be nonnegative.
  UNKNOWN,
};

// The sign of the polynomial on the box, from its Bernstein coefficients. The
// degree in each variable is larger than necessary by the elevation; this can
// give a different set of coefficients that aren't negative.
Sign SignOn(const Polynomial &p, const Box &box, int elevation = 0) {
  if (p.sum.empty()) return Sign::ZERO;

  std::map<std::array<int, NUM_VARS>, BigRat> coefficients;
  std::array<int, NUM_VARS> degree = {0, 0, 0, 0, 0};
  for (const auto &[term, coefficient] : p.sum) {
    std::array<int, NUM_VARS> index = {0, 0, 0, 0, 0};
    for (int i = 0; i < NUM_VARS; i++) {
      auto it = term.product.find(VARS[i]);
      if (it != term.product.end()) index[i] = it->second;
      degree[i] = std::max(degree[i], index[i]);
    }
    coefficients[index] = coefficient;
  }

  // One variable at a time, from powers to the Bernstein basis.
  for (int i = 0; i < NUM_VARS; i++) {
    const int n = degree[i] + elevation;
    std::map<std::array<int, NUM_VARS>, BigRat> converted;
    for (int j = 0; j <= degree[i]; j++) {
      for (int k = 0; k <= n; k++) {
        const BigRat factor = BernsteinCoefficient(j, k, n, box[i]);
        if (BigRat::IsZero(factor)) continue;
        for (const auto &[index, coefficient] : coefficients) {
          if (index[i] != j) continue;
          std::array<int, NUM_VARS> new_index = index;
          new_index[i] = k;
          converted[new_index] += factor * coefficient;
        }
      }
    }
    coefficients = std::move(converted);
  }

  bool positive = false;
  for (const auto &[index, coefficient] : coefficients) {
    if (coefficient < 0) return Sign::UNKNOWN;
    if (coefficient > 0) positive = true;
  }
  return positive ? Sign::POSITIVE : Sign::ZERO;
}

// Reads the lines of the file. After an error, `ok` is false and the results
// are meaningless.
struct Reader {
  explicit Reader(std::string_view contents) :
    lines(Util::NormalizeLines(Util::SplitToLines(contents))) {}

  bool Done() const { return next == lines.size(); }

  std::string Line() {
    if (Done()) {
      ok = false;
      return "";
    }
    return lines[next++];
  }

  // The fields after the keyword.
  std::vector<std::string> Fields(std::string_view keyword) {
    std::vector<std::string> fields = Util::Tokenize(Line(), ' ');
    if (fields.empty() || fields[0] != keyword) {
      ok = false;
      return {};
    }
    fields.erase(fields.begin());
    return fields;
  }

  int Count(std::string_view keyword) {
    std::vector<std::string> fields = Fields(keyword);
    if (fields.size() != 1) ok = false;
    return ok ? Int(fields[0], lines.size()) : 0;
  }

  // In [0, limit].
  int Int(const std::string &s, int limit) {
    std::optional<int64_t> value = Util::ParseInt64Opt(s);
    if (!value.has_value() || value.value() < 0 || value.value() > limit) {
      ok = false;
      return 0;
    }
    return (int)value.value();
  }

  BigRat Rational(const std::string &s) {
    std::string_view numer = s;
    std::string_view denom = "1";
    const size_t slash = s.find('/');
    if (slash != std::string::npos) {
      numer = std::string_view(s).substr(0, slash);
      denom = std::string_view(s).substr(slash + 1);
    }
    std::string_view digits = numer;
    (void)Util::TryStripPrefix("-", &digits);
    if (!IsNatural(digits) || !IsNatural(denom) || BigInt(denom) == 0) {
      ok = false;
      return BigRat(0);
    }
    return BigRat(BigInt(numer), BigInt(denom));
  }

  Polynomial Poly() {
    std::vector<std::string> fields = Util::Tokenize(Line(), ' ');
    const size_t stride = NUM_VARS + 1;
    if (fields.empty() ||
        fields.size() != 1 + stride * Int(fields[0], fields.size())) {
      ok = false;
      return Polynomial();
    }
    Polynomial p;
    for (size_t start = 1; start < fields.size(); start += stride) {
      Term term;
      for (int i = 0; i < NUM_VARS; i++) {
        const int exponent = Int(fields[start + i], 100);
        if (exponent > 0) term.product[VARS[i]] = exponent;
      }
      p = p + Polynomial(term, Rational(fields[start + NUM_VARS]));
    }
    return p;
  }

  Vec Polys() {
    Vec v;
    for (Polynomial &p : v) p = Poly();
    return v;
  }

  Chart ReadChart() {
    Chart chart;
    std::vector<std::string> name = Fields("CHART");
    if (name.size() == 1) chart.name = name[0];
    else ok = false;

    std::vector<std::string> bounds = Fields("BOX");
    if (bounds.size() != 2 * NUM_VARS) {
      ok = false;
      return chart;
    }
    for (int i = 0; i < NUM_VARS; i++) {
      chart.root[i].lo = Rational(bounds[2 * i]);
      chart.root[i].hi = Rational(bounds[2 * i + 1]);
    }

    if (!Fields("N").empty()) ok = false;
    chart.n = Polys();
    if (!Fields("W").empty()) ok = false;
    chart.w = Polys();
    const int num_mult = Count("MULT");
    for (int i = 0; ok && i < num_mult; i++) chart.mult.push_back(Poly());

    const int num_pairs = Count("PAIRS");
    for (int i = 0; ok && i < num_pairs; i++) {
      std::vector<std::string> fields = Util::Tokenize(Line(), ' ');
      if (fields.size() != 3) {
        ok = false;
        return chart;
      }
      chart.pairs.push_back({.inner = Int(fields[0], 6),
                             .outer = Int(fields[1], 6),
                             .power = Int(fields[2], 100)});
    }

    if (!Fields("TREE").empty()) ok = false;
    while (ok) {
      std::string line = Line();
      if (line == "END") break;
      chart.tree.push_back(line);
    }
    return chart;
  }

  static bool IsNatural(std::string_view s) {
    return !s.empty() &&
      s.find_first_not_of("0123456789") == std::string_view::npos;
  }

  std::vector<std::string> lines;
  size_t next = 0;
  bool ok = true;
};

struct ChartChecker {
  ChartChecker(const SolidVertices &vertices, const Chart &chart,
               CheckResult *result) :
    vertices(vertices), chart(chart), result(result) {
    // The rotated vertex v, times 1 + w.w, is
    // (1 - w.w) v + 2 (w.v) w + 2 (w x v).
    const Polynomial one(1);
    const Polynomial ww = Dot(chart.w, chart.w);
    scale = one + ww;
    for (int v = 0; v < 7; v++) {
      const Vec vertex = Constant(vertices[v]);
      const Polynomial wv = Dot(chart.w, vertex);
      const Vec wxv = Cross(chart.w, vertex);
      for (int i = 0; i < 3; i++) {
        rotated[v][i] = (one - ww) * vertex[i] +
          2 * (wv * chart.w[i]) + 2 * wxv[i];
      }
    }
  }

  void Check() {
    for (const Range &range : chart.root) {
      if (range.lo >= range.hi) Error("The root box is empty");
    }
    if (chart.root[0].lo < 0) Error("s can be negative");

    CheckNode(chart.root);
    if (next != chart.tree.size()) Error("There are nodes after the tree");
  }

 private:
  void Error(std::string_view message) {
    result->errors.push_back(
        std::format("{}, node {}: {}", chart.name, next, message));
  }

  void CheckNode(const Box &box) {
    if (next == chart.tree.size()) {
      Error("The tree isn't complete");
      return;
    }
    const std::vector<std::string> fields =
      Util::Tokenize(chart.tree[next], ' ');
    next++;

    if (fields[0] == "X" && fields.size() == 1) {
      result->outside++;
      CheckOutside(box);

    } else if (fields[0] == "L") {
      result->leaves++;
      CheckLeaf(box, fields);

    } else if (fields.size() == 1 && fields[0].size() == 1 &&
               fields[0][0] >= '0' && fields[0][0] < '0' + NUM_VARS) {
      const int axis = fields[0][0] - '0';
      const BigRat mid = (box[axis].lo + box[axis].hi) / 2;
      Box low = box, high = box;
      low[axis].hi = mid;
      high[axis].lo = mid;
      CheckNode(low);
      // Report a truncated tree only once.
      if (next < chart.tree.size() || result->errors.empty()) CheckNode(high);

    } else {
      Error("Not a node of a tree");
    }
  }

  // One of the inequalities of the chamber fails, or is an equality, on the
  // whole box.
  void CheckOutside(const Box &box) {
    const Vec &n = chart.n;
    for (const Polynomial &excess :
           {n[1] - n[0], n[2] - n[1], -(n[0] + n[2])}) {
      if (SignOn(excess, box) != Sign::UNKNOWN) return;
    }
    Error("The box isn't outside of the chamber");
  }

  // A contact has a pair (inner vertex i, outer vertex o, power e) and a
  // vector c. Let d = n x c, a direction in the plane of the shadow. We check:
  //
  //  - o is a vertex of the solid that is farthest in the direction d, and
  //    for some contact, d isn't zero in the interior of the box;
  //  - for each e, the sum of the vectors c is zero, so the translation of the
  //    rotated solid doesn't matter;
  //  - the sum of s^e d.(rotated i - o) isn't negative.
  //
  // But if the rotated solid were strictly inside, the sum would be negative.
  void CheckLeaf(const Box &box, const std::vector<std::string> &fields) {
    std::vector<BigInt> values;
    for (size_t i = 1; i < fields.size(); i++) {
      std::string_view digits = fields[i];
      (void)Util::TryStripPrefix("-", &digits);
      if (!Reader::IsNatural(digits)) {
        Error("Not an integer in a leaf");
        return;
      }
      values.emplace_back(fields[i]);
    }

    if (values.empty() || values[0] < 0 ||
        values[0] > (int64_t)values.size() ||
        values.size() != 1 + 4 * (size_t)values[0].ToInt().value() +
        chart.mult.size()) {
      Error("The leaf has the wrong length");
      return;
    }
    const int num_contacts = values[0].ToInt().value();

    std::map<int, IntVec> force_sums;
    bool strict = false;
    Polynomial total;
    for (int i = 0; i < num_contacts; i++) {
      const BigInt *contact = &values[1 + 4 * i];
      if (contact[0] < 0 || contact[0] >= (int64_t)chart.pairs.size()) {
        Error("No such pair");
        return;
      }
      const int pair_index = contact[0].ToInt().value();
      const Pair &pair = chart.pairs[pair_index];
      const IntVec c = {contact[1], contact[2], contact[3]};
      IntVec &force_sum = force_sums[pair.power];
      for (int j = 0; j < 3; j++) force_sum[j] += c[j];

      for (int v = 0; v < 7; v++) {
        if (v == pair.outer) continue;
        const std::array<int64_t, 3> &from = vertices[v];
        const std::array<int64_t, 3> &to = vertices[pair.outer];
        const Vec edge = Constant(
            {to[0] - from[0], to[1] - from[1], to[2] - from[2]});
        const Sign sign = SignOn(Dot(c, Cross(edge, chart.n)), box);
        if (sign == Sign::UNKNOWN) {
          Error(std::format("Vertex {} can be farther than {}",
                            v, pair.outer));
          return;
        }
        if (sign == Sign::POSITIVE) strict = true;
      }

      total = total + Dot(c, Moment(pair)) * Polynomial("s", pair.power);
    }

    for (const auto &[power, sum] : force_sums) {
      if (sum[0] != 0 || sum[1] != 0 || sum[2] != 0) {
        Error("The sum of the forces isn't zero");
      }
    }
    if (!strict) Error("All directions are zero");

    for (size_t i = 0; i < chart.mult.size(); i++) {
      const BigInt &multiplier = values[1 + 4 * num_contacts + i];
      if (multiplier < 0) Error("A multiplier is negative");
      total = total - chart.mult[i] * BigRat(multiplier);
    }
    for (int elevation = 0; elevation < 3; elevation++) {
      if (SignOn(total, box, elevation) != Sign::UNKNOWN) return;
    }
    Error("The sum over the contacts can be negative");
  }

  // (rotated inner - outer) x n, times 1 + w.w.
  const Vec &Moment(const Pair &pair) {
    auto [it, inserted] = moments.try_emplace({pair.inner, pair.outer});
    if (inserted) {
      const Vec outer = Constant(vertices[pair.outer]);
      Vec gap;
      for (int i = 0; i < 3; i++) {
        gap[i] = rotated[pair.inner][i] - scale * outer[i];
      }
      it->second = Cross(gap, chart.n);
    }
    return it->second;
  }

  const SolidVertices &vertices;
  const Chart &chart;
  CheckResult *result = nullptr;

  Polynomial scale;
  std::array<Vec, 7> rotated;
  std::map<std::pair<int, int>, Vec> moments;
  // The next node of the tree.
  size_t next = 0;
};

}  // namespace

CheckResult CheckLocalCharts(const SolidVertices &vertices,
                             std::string_view contents) {
  CheckResult result;
  Reader reader(contents);
  while (!reader.Done()) {
    const Chart chart = reader.ReadChart();
    if (!reader.ok) {
      result.errors.push_back(
          std::format("Can't read chart {} ({}); stopped at line {}",
                      result.charts, chart.name, reader.next));
      return result;
    }
    result.charts++;
    ChartChecker(vertices, chart, &result).Check();
  }
  if (result.charts == 0) result.errors.push_back("There are no charts");
  return result;
}
