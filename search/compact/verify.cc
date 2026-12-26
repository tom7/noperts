// Checks a certificate again, from the definitions. This shares no code with
// the search: it has its own readers and geometry, computes with integers of
// any size, and compares with square roots exactly. It isn't a part of the
// proof either; proof/ has that.
//
// What it checks: the certificate has a tree for each root box, so the leaves
// cover all poses of the domain (views (1, p, q), quaternions (t, u)), and
// each leaf is correct:
//
//   witness   Let d_s = n x c_s, where the integer vectors c_s have the sum 0,
//             M(Q) the matrix of the quaternion, which is |Q|^2 times a
//             rotation, and
//               g(n, Q) = sum_s d_s.(M(Q) v_s) - |Q|^2 sum_s max_j d_s.v_j
//                         - |u|^2 + (multipliers times inequalities).
//             At a pose where the inner shadow fits into the outer one, in
//             the cell of the symmetries, g < 0 unless u = 0. The leaf shows
//             g >= 0 at the corners of the box, and that g is concave in each
//             variable.
//   outside   The box has no views of the domain.
//   handled   The box is in a region of the solid's file.
//
// The checker in Lean has limits, which are checked here too: a leaf has at
// most eight contacts and a solid at most 16 inequalities; the numbers of a
// region are small; and the numbers of a computation are less than 2^top,
// where the solid can choose top (see LeastTop). The other limits hold for
// each tree that can be read: the entries have at most 16 digits, and there are
// at most 75 splits above a leaf, since the sides are at most 2^15 long.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <optional>
#include <set>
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

namespace {

using Vector = std::array<BigInt, 3>;
using Quaternion = std::array<BigInt, 4>;

// The coordinates of the boxes are integers over this.
constexpr int ONE = 16384;

// The number a + b phi, where phi is the golden ratio.
struct Golden {
  BigRat a = BigRat(0), b = BigRat(0);
};
using GoldenVector = std::array<Golden, 3>;

struct Region {
  std::vector<std::vector<int64_t>> view, rot, rows;
  // Or one of these two, with five vectors b1, b2, b3, e2, e3.
  std::vector<GoldenVector> frame;
  // S, K1, K2; see InCap.
  std::vector<BigRat> cap;
  // S, R, K1, K2; see InTube.
  std::vector<BigRat> tube;
};

struct Problem {
  // Usually one list. A witness must be correct for each of them.
  std::vector<std::vector<Vector>> lists = {{}};
  std::vector<Region> regions;
  BigInt multiplier_unit = BigInt(1);
  // Inequalities |a.u| <= bound |t| for the rotations of the group.
  std::vector<std::array<int64_t, 3>> axes;
  std::vector<int64_t> bounds;
  // For the improper symmetries -G, where G is a rotation with a quaternion
  // parallel to (m0, m). (For a mirror it is the half-turn around its normal.)
  // The inequality is
  //   |t (n.m) + u.(m0 n + m x n)| <= bound sqrt(flip_root) |n| |t|.
  std::vector<std::array<int64_t, 4>> improper;
  std::vector<int64_t> improper_bounds;
  int flip_root = 2;
  bool support_as_list = false;
  bool symmetric = false;
  int view_charts = 3;
  // Only the views with q <= p.
  bool ordered = false;
  // Only the views with 0 <= a + b p + c q for these rows.
  std::vector<std::vector<int64_t>> domain;
  // The views have p, q >= lowest.
  int lowest = -ONE;
  int rotation_charts = 4;
};

struct Leaf {
  int view_chart = 0;
  int rotation_chart = 0;
  std::array<std::pair<int, int>, 5> box;
  // 5, 6: witness, 7: outside, 8: handled.
  int kind = 0;
  int region = 0;
  std::vector<int64_t> multipliers;
  // Number of the upper bound for sqrt(flip_root) |n|.
  int slope = 0;
  // For all vertices.
  std::vector<std::array<int64_t, 3>> c;
};

}  // namespace

static BigInt DotProduct(const Vector &a, const Vector &b) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

static Vector CrossProduct(const Vector &a, const Vector &b) {
  return {a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2],
          a[0] * b[1] - a[1] * b[0]};
}

static Vector ToBig(const std::array<int64_t, 3> &a) {
  return {BigInt(a[0]), BigInt(a[1]), BigInt(a[2])};
}

static Problem ReadProblem(const std::string &filename) {
  Problem problem;
  const std::vector<std::string> lines = Util::ReadFileToLines(filename);
  CHECK(!lines.empty()) << "Can't read " << filename;
  for (const std::string &line : lines) {
    std::vector<std::string> words;
    for (const std::string &word : Util::Tokenize(line, ' ')) {
      if (word.starts_with("#")) break;
      words.push_back(word);
    }
    if (words.empty()) continue;

    if (words[0] == "symmetry") {
      CHECK(words.size() == 2);
      if (words[1] == "none" || words[1] == "data-all-charts") continue;
      problem.symmetric = true;
      problem.view_charts = 1;
      if (words[1] == "data") {
        problem.lowest = 0;
        problem.rotation_charts = 1;
        continue;
      }
      problem.ordered = true;
      problem.axes = {{1, 1, 1}};
      problem.improper = {{0, 0, 1, -1}, {0, -1, 0, 1}, {0, 1, -1, 0}};
      if (words[1] == "tetrahedral") {
        for (int i = 0; i < 3; i++) {
          std::array<int64_t, 3> a = {1, 1, 1};
          a[i] = -1;
          problem.axes.push_back(a);
          std::array<int64_t, 4> m = {0, 1, 1, 1};
          m[1 + i] = 0;
          problem.improper.push_back(m);
        }
        for (int sign : {1, -1}) {
          for (int i = 0; i < 3; i++) {
            std::array<int64_t, 4> quarter = {1, 0, 0, 0};
            quarter[1 + i] = sign;
            problem.improper.push_back(quarter);
          }
        }
        problem.lowest = 0;
        problem.rotation_charts = 1;
      } else {
        CHECK(words[1] == "S3") << line;
      }
      problem.bounds.assign(problem.axes.size(), 1);
      problem.improper_bounds.assign(problem.improper.size(), 1);
      continue;
    }

    std::vector<int64_t> values;
    if (words[0] == "vertex") {
      CHECK(words.size() == 4) << line;
      problem.lists.back().push_back(
          {BigInt(words[1]), BigInt(words[2]), BigInt(words[3])});
      continue;
    }
    if (words[0] == "supports") {
      CHECK(words.size() == 2 && (words[1] == "list" || words[1] == "mask"));
      problem.support_as_list = words[1] == "list";
      continue;
    }
    if (words[0] == "list") {
      problem.lists.emplace_back();
      continue;
    }
    if (words[0] == "multiplier_unit") {
      CHECK(words.size() == 2) << line;
      problem.multiplier_unit = BigInt(words[1]);
      CHECK(problem.multiplier_unit > 0) << line;
      continue;
    }
    if (words[0] == "cap" || words[0] == "tube") {
      const bool is_cap = words[0] == "cap";
      CHECK(!problem.regions.empty() && words.size() == (is_cap ? 4 : 5))
        << line;
      Region &region = problem.regions.back();
      std::vector<BigRat> &numbers = is_cap ? region.cap : region.tube;
      CHECK(numbers.empty()) << "Two in one region: " << line;
      for (size_t i = 1; i < words.size(); i++) {
        numbers.emplace_back(std::string_view(words[i]));
      }
      continue;
    }
    if (words[0] != "region") {
      for (size_t i = 1; i < words.size(); i++) {
        const std::optional<int64_t> value = Util::ParseInt64Opt(words[i]);
        CHECK(value.has_value()) << line;
        values.push_back(value.value());
      }
    }
    if (words[0] == "cell") {
      CHECK(values.size() == 4 && values[3] > 0) << line;
      problem.axes.push_back({values[0], values[1], values[2]});
      problem.bounds.push_back(values[3]);
    } else if (words[0] == "flip") {
      CHECK(values.size() == 5) << line;
      problem.improper.push_back({values[0], values[1], values[2], values[3]});
      problem.improper_bounds.push_back(values[4]);
    } else if (words[0] == "flip_root") {
      CHECK(values.size() == 1 && (values[0] == 1 || values[0] == 2)) << line;
      CHECK(problem.improper.empty()) << "flip_root must be the first one.";
      problem.flip_root = (int)values[0];
    } else if (words[0] == "domain") {
      CHECK(values.size() == 3) << line;
      problem.domain.push_back(values);
    } else if (words[0] == "region") {
      problem.regions.emplace_back();
    } else if (words[0] == "view") {
      CHECK(values.size() == 3 && !problem.regions.empty()) << line;
      problem.regions.back().view.push_back(values);
    } else if (words[0] == "rot") {
      CHECK(values.size() == 4 && !problem.regions.empty()) << line;
      problem.regions.back().rot.push_back(values);
    } else if (words[0] == "row") {
      CHECK(values.size() == 6 && !problem.regions.empty()) << line;
      problem.regions.back().rows.push_back(values);
    } else if (words[0] == "golden_frame") {
      CHECK(values.size() == 30 && !problem.regions.empty()) << line;
      std::vector<GoldenVector> &frame = problem.regions.back().frame;
      CHECK(frame.empty()) << "Two in one region: " << line;
      frame.resize(5);
      for (int i = 0; i < 15; i++) {
        frame[i / 3][i % 3] =
          Golden{BigRat(values[2 * i], 2), BigRat(values[2 * i + 1], 2)};
      }
    } else {
      LOG(FATAL) << line;
    }
  }

  // The vertices are a symmetric set if the group is not trivial. It is
  // enough to look at some generators.
  const std::vector<Vector> &vertices = problem.lists[0];
  for (const std::vector<Vector> &list : problem.lists) {
    CHECK(list.size() == vertices.size()) << "The lists have different sizes.";
  }
  auto Has = [&](const Vector &v) {
    return std::find(vertices.begin(), vertices.end(), v) != vertices.end();
  };
  for (const auto &[x, y, z] : vertices) {
    if (!problem.ordered) break;
    CHECK(problem.lists.size() == 1);
    CHECK(Has({y, x, z}) && Has({x, z, y})) << "Not symmetric.";
    if (problem.lowest == 0) {
      CHECK(Has({x, BigInt(0) - y, BigInt(0) - z})) << "Not tetrahedral.";
    }
  }
  return problem;
}

namespace {
// Reads a tree, starting with the last hexadecimal digit.
class TreeReader {
 public:
  TreeReader(const Problem &problem, const std::string &hex,
             std::vector<Leaf> *leaves) :
    problem(problem), hex(hex), leaves(leaves) {
    CHECK(hex.starts_with("0x"));
    num_digits = 4 * ((int64_t)hex.size() - 2);
  }

  void Read(const Leaf &node) {
    const int kind = (int)Number(3);
    if (kind < 5) {
      const auto &[lo, hi] = node.box[kind];
      CHECK(hi - lo >= 2) << "A box is too small to be split.";
      Leaf half = node;
      half.box[kind] = {lo, (lo + hi) / 2};
      Read(half);
      half.box[kind] = {(lo + hi) / 2, hi};
      Read(half);
      return;
    }

    Leaf leaf = node;
    leaf.kind = kind;
    if (kind == 7) {
      if (Number(1) == 1) {
        leaf.kind = 8;
        leaf.region = (int)Number(12);
      }

    } else {
      if (kind == 6) {
        const int width = (int)Number(4) + 1;
        const size_t num = problem.axes.size() + problem.improper.size();
        std::vector<bool> used(num, true);
        if (num > 4) {
          for (size_t i = 0; i < num; i++) used[i] = Number(1) == 1;
        }
        for (size_t i = 0; i < num; i++) {
          leaf.multipliers.push_back(used[i] ? Signed(width) : 0);
        }
        leaf.slope = (int)Number(4);
      }
      const int num = (int)problem.lists[0].size();
      int index_width = 0;
      while ((1 << index_width) < num) index_width++;
      std::vector<bool> used(num, false);
      if (problem.support_as_list) {
        // Increasing indices.
        const int count = (int)Number(3);
        for (int k = 0, least = 0; k < count; k++) {
          const int s = (int)Number(index_width);
          CHECK(s >= least && s < num) << "Bad vertex.";
          used[s] = true;
          least = s + 1;
        }
      } else {
        for (int s = 0; s < num; s++) used[s] = Number(1) == 1;
      }
      CHECK(std::count(used.begin(), used.end(), true) <= 7)
        << "Lean accepts only 7 contacts, and the one with minus the sum.";
      const int last = (int)Number(index_width);
      CHECK(last < num);
      const int width = (int)Number(4) + 1;
      leaf.c.assign(num, {0, 0, 0});
      for (int s = 0; s < num; s++) {
        if (!used[s]) continue;
        for (int i = 0; i < 3; i++) {
          const int64_t x = Signed(width);
          leaf.c[s][i] += x;
          leaf.c[last][i] -= x;
        }
      }
    }
    leaves->push_back(leaf);
  }

  bool AtEnd() const { return position >= num_digits - 3; }

 private:
  int64_t Number(int width) {
    int64_t value = 0;
    for (int i = 0; i < width; i++) {
      // The leading zeros of the number aren't in the file.
      if (position < num_digits) {
        const char c = hex[hex.size() - 1 - position / 4];
        const int digit = c <= '9' ? c - '0' : c - 'a' + 10;
        CHECK(digit >= 0 && digit < 16);
        value |= (int64_t)(digit >> (position % 4) & 1) << i;
      }
      position++;
    }
    return value;
  }

  int64_t Signed(int width) {
    return Number(width) - ((int64_t)1 << (width - 1));
  }

  const Problem &problem;
  const std::string &hex;
  std::vector<Leaf> *leaves;
  int64_t num_digits = 0;
  int64_t position = 0;
};
}  // namespace

// The corners of the set of views: the rectangle, and only q <= p if the
// solid is symmetric.
static std::vector<std::pair<int, int>> ViewPolygon(const Problem &problem,
                                                    const Leaf &leaf) {
  const auto &[p0, p1] = leaf.box[0];
  const auto &[q0, q1] = leaf.box[1];
  std::vector<std::pair<int, int>> corners;
  for (int p : {p0, p1}) {
    for (int q : {q0, q1}) {
      if (!problem.ordered || q <= p) corners.emplace_back(p, q);
    }
    // The line p = q crosses the edge.
    if (problem.ordered && q0 < p && p < q1) corners.emplace_back(p, p);
  }
  for (int q : {q0, q1}) {
    if (problem.ordered && p0 < q && q < p1) corners.emplace_back(q, q);
  }
  return corners;
}

static std::vector<Quaternion> RotationCorners(const Leaf &leaf) {
  std::vector<Quaternion> corners;
  for (int x : {leaf.box[2].first, leaf.box[2].second}) {
    for (int y : {leaf.box[3].first, leaf.box[3].second}) {
      for (int z : {leaf.box[4].first, leaf.box[4].second}) {
        const BigInt one(ONE), bx(x), by(y), bz(z);
        switch (leaf.rotation_chart) {
        case 0: corners.push_back({one, bx, by, bz}); break;
        case 1: corners.push_back({bx, one, by, bz}); break;
        case 2: corners.push_back({by, bx, one, bz}); break;
        case 3: corners.push_back({bz, bx, by, one}); break;
        default: LOG(FATAL) << "Bad chart";
        }
      }
    }
  }
  return corners;
}

static Vector Rotate(const Quaternion &quat, const Vector &v) {
  const auto &[t, x, y, z] = quat;
  const BigInt two(2);
  const std::array<Vector, 3> rows = {
    Vector{t * t + x * x - y * y - z * z, two * (x * y - t * z),
           two * (x * z + t * y)},
    Vector{two * (x * y + t * z), t * t - x * x + y * y - z * z,
           two * (y * z - t * x)},
    Vector{two * (x * z - t * y), two * (y * z + t * x),
           t * t - x * x - y * y + z * z}};
  return {DotProduct(rows[0], v), DotProduct(rows[1], v),
          DotProduct(rows[2], v)};
}

static Quaternion Multiply(const Quaternion &a, const Quaternion &b) {
  return {a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
          a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
          a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
          a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0]};
}

// a - b sqrt(c) >= 0, where b and c aren't negative.
static bool AtLeastRoot(const BigInt &a, const BigInt &b, const BigInt &c) {
  return a >= 0 && a * a >= b * b * c;
}

// The checker in Lean has no square roots; the leaf tells which upper bound for
// 2 ONE^2 sqrt(root nn) it uses. (By the inequality between the arithmetic and
// the geometric mean this is a bound for any slope.)
static BigInt RootBound(int root, int slope, const BigInt &nn) {
  int64_t a = 6656 + 320 * slope;
  if (root == 1) a = a / 2 * 3;
  const int64_t one2 = int64_t{ONE} * ONE;
  return BigInt(root * a) * nn + BigInt(one2) * BigInt(one2 / a + 1);
}

static bool CorrectWitness(const Problem &problem,
                           const std::vector<Vector> &vertices,
                           const Leaf &leaf) {
  const int num = (int)vertices.size();
  const std::vector<Quaternion> corners = RotationCorners(leaf);
  for (const auto &[p, q] : ViewPolygon(problem, leaf)) {
    const Vector n = {BigInt(ONE), BigInt(p), BigInt(q)};
    std::vector<Vector> directions;
    BigInt outer(0);
    for (int s = 0; s < num; s++) {
      directions.push_back(CrossProduct(n, ToBig(leaf.c[s])));
      const Vector &d = directions.back();
      BigInt farthest = DotProduct(d, vertices[0]);
      for (const Vector &v : vertices) {
        BigInt reach = DotProduct(d, v);
        if (reach > farthest) farthest = std::move(reach);
      }
      outer = outer + farthest;
    }

    // Without the multipliers.
    auto Form = [&](const Quaternion &quat) {
      const auto &[t, x, y, z] = quat;
      const BigInt uu = x * x + y * y + z * z;
      BigInt value = BigInt(0) - (t * t + uu) * outer - uu;
      for (int s = 0; s < num; s++) {
        if (leaf.c[s] == std::array<int64_t, 3>{0, 0, 0}) continue;
        value = value + DotProduct(directions[s], Rotate(quat, vertices[s]));
      }
      return value;
    };

    // It is a quadratic form in the quaternion, so these are its coefficients
    // for the squares. The one for t^2 is never positive.
    for (int i = 1; i < 4; i++) {
      if (i == leaf.rotation_chart) continue;
      Quaternion unit = {BigInt(0), BigInt(0), BigInt(0), BigInt(0)};
      unit[i] = BigInt(1);
      if (Form(unit) > 0) return false;
    }

    for (const Quaternion &quat : corners) {
      const Vector u = {quat[1], quat[2], quat[3]};
      const BigInt t_size = BigInt::Abs(quat[0]);
      BigInt value = Form(quat);
      // The number of times that sqrt(flip_root) |n| is subtracted.
      BigInt roots(0);
      for (size_t i = 0; i < leaf.multipliers.size(); i++) {
        // The value has the unit ONE^3.
        const BigInt weight =
          BigInt(leaf.multipliers[i]) * problem.multiplier_unit;
        if (i < problem.axes.size()) {
          const Vector a = ToBig(problem.axes[i]);
          value = value + BigInt(ONE) * BigInt(ONE) *
            (weight * DotProduct(a, u) -
             BigInt::Abs(weight) * BigInt(problem.bounds[i]) * t_size);
        } else {
          // Let H be the half-turn around n. Then H R G has a trace that is at
          // most the one of R: the scalar part of the product of the three
          // quaternions (if they are unit quaternions) is at most |t| in
          // absolute value. That scalar part is minus the left side of the
          // inequality.
          const size_t k = i - problem.axes.size();
          const std::array<int64_t, 4> &g = problem.improper[k];
          const Quaternion half_turn = {BigInt(0), n[0], n[1], n[2]};
          const Quaternion product = Multiply(
              Multiply(half_turn, quat),
              {BigInt(g[0]), BigInt(g[1]), BigInt(g[2]), BigInt(g[3])});
          value = value - BigInt(ONE) * weight * product[0];
          roots = roots + BigInt::Abs(weight) * t_size * BigInt(ONE) *
            BigInt(problem.improper_bounds[k]);
        }
      }
      const BigInt nn = DotProduct(n, n);
      if (!AtLeastRoot(value, roots, BigInt(problem.flip_root) * nn)) return false;
      // The same with the bound, which is what Lean checks.
      if (BigInt(2 * int64_t{ONE} * ONE) * value <
          roots * RootBound(problem.flip_root, leaf.slope, nn)) {
        return false;
      }
    }
  }
  return true;
}

static Golden operator+(const Golden &x, const Golden &y) {
  return {x.a + y.a, x.b + y.b};
}

static Golden operator-(const Golden &x, const Golden &y) {
  return {x.a - y.a, x.b - y.b};
}

static Golden operator*(const Golden &x, const Golden &y) {
  // phi^2 = phi + 1.
  const BigRat square = x.b * y.b;
  return {x.a * y.a + square, x.a * y.b + x.b * y.a + square};
}

static Golden operator*(const BigRat &f, const Golden &x) {
  return {f * x.a, f * x.b};
}

static Golden Inverse(const Golden &x) {
  // The conjugate of phi is 1 - phi.
  const Golden conjugate = {x.a + x.b, BigRat(0) - x.b};
  const Golden norm = x * conjugate;
  CHECK(BigRat::IsZero(norm.b) && !BigRat::IsZero(norm.a)) << "Inverse of 0.";
  return BigRat::Inverse(norm.a) * conjugate;
}

static Golden DotGolden(const GoldenVector &x, const GoldenVector &y) {
  return x[0] * y[0] + x[1] * y[1] + x[2] * y[2];
}

// The golden ratio is between 987/610 and 1597/987. These are true only if the
// inequality holds for both numbers in its place, which is what Lean tests.
static bool IsPositive(const Golden &x) {
  return x.a + x.b * BigRat(987, 610) > BigRat(0) &&
    x.a + x.b * BigRat(1597, 987) > BigRat(0);
}

static bool IsNonnegative(const Golden &x) {
  return x.a + x.b * BigRat(987, 610) >= BigRat(0) &&
    x.a + x.b * BigRat(1597, 987) >= BigRat(0);
}

// |x| <= bound.
static bool AtMost(const Golden &x, const Golden &bound) {
  return IsNonnegative(bound - x) && IsNonnegative(bound + x);
}

// The coordinate of x for the vector b of an orthogonal basis.
static Golden Coordinate(const GoldenVector &x, const GoldenVector &b) {
  return DotGolden(x, b) * Inverse(DotGolden(b, b));
}

// Near a view b1, with S, K1 and K2:
//   N > 0,   |W1|, |W2| <= S N,   |a2|, |a3| <= K1 S,   |a1| <= K2 S^2,
// where N, W1, W2 are the coordinates of the view n for b1, b2, b3, and
// a1, a2, a3 those of w for b1, e2, e3. The rotation has the quaternion (1, w).
// Each of these is linear in n or in w, so the corners are enough.
static bool InCap(const Region &region, const std::vector<GoldenVector> &views,
                  const std::vector<GoldenVector> &rotations) {
  const std::vector<GoldenVector> &frame = region.frame;
  const BigRat &s = region.cap[0], &k1 = region.cap[1], &k2 = region.cap[2];
  const Golden bound1 = {k2 * s * s, BigRat(0)};
  const Golden bound23 = {k1 * s, BigRat(0)};
  for (const GoldenVector &n : views) {
    const Golden depth = Coordinate(n, frame[0]);
    if (!IsPositive(depth)) return false;
    for (int i : {1, 2}) {
      if (!AtMost(Coordinate(n, frame[i]), s * depth)) return false;
    }
  }
  for (const GoldenVector &w : rotations) {
    if (!AtMost(Coordinate(w, frame[0]), bound1) ||
        !AtMost(Coordinate(w, frame[3]), bound23) ||
        !AtMost(Coordinate(w, frame[4]), bound23)) {
      return false;
    }
  }
  return true;
}

// Near a curve of rotations, with S, R, K1 and K2:
//   N > 0,   0 < W1 <= S N,   |W2| <= R W1,   D0 > 0,
//   |D1| N^2 <= K2 W1^2 D0,   |D2| N, |D3| N <= K1 W1 D0,
// with N, W1, W2 as above, the quaternion D = (1, w)(N, -W1 e3 - W2 e2), and
// the coordinates D1, D2, D3 of its vector part for b1, e2, e3. D is linear in
// n and in w. In the last two inequalities, N and W1 are the numbers at any two
// corners; so they hold for the largest N and the least W1.
static bool InTube(const Region &region, const std::vector<GoldenVector> &views,
                   const std::vector<GoldenVector> &rotations) {
  const std::vector<GoldenVector> &frame = region.frame;
  const BigRat &s = region.tube[0], &r = region.tube[1], &k1 = region.tube[2],
    &k2 = region.tube[3];
  std::vector<std::array<Golden, 3>> coordinates;
  for (const GoldenVector &n : views) {
    const Golden depth = Coordinate(n, frame[0]), w1 = Coordinate(n, frame[1]),
      w2 = Coordinate(n, frame[2]);
    if (!IsPositive(depth) || !IsPositive(w1) ||
        !IsNonnegative(s * depth - w1) || !AtMost(w2, r * w1)) {
      return false;
    }
    coordinates.push_back({depth, w1, w2});
  }

  for (const auto &[depth, w1, w2] : coordinates) {
    GoldenVector t;
    for (int i = 0; i < 3; i++) t[i] = w1 * frame[4][i] + w2 * frame[3][i];
    for (const GoldenVector &w : rotations) {
      const Golden d0 = depth + DotGolden(w, t);
      if (!IsPositive(d0)) return false;
      GoldenVector d;
      for (int i = 0; i < 3; i++) {
        const int j = (i + 1) % 3, k = (i + 2) % 3;
        // N w - T - w x T
        d[i] = depth * w[i] - t[i] - (w[j] * t[k] - w[k] * t[j]);
      }
      const Golden d1 = Coordinate(d, frame[0]);
      const Golden d2 = Coordinate(d, frame[3]), d3 = Coordinate(d, frame[4]);
      for (const auto &[large, unused1, unused2] : coordinates) {
        for (const auto &[unused3, small, unused4] : coordinates) {
          const Golden bound = k1 * (small * d0);
          if (!AtMost(d1 * large * large, k2 * (small * small * d0)) ||
              !AtMost(d2 * large, bound) || !AtMost(d3 * large, bound)) {
            return false;
          }
        }
      }
    }
  }
  return true;
}

static bool InGoldenRegion(const Problem &problem, const Region &region,
                           const Leaf &leaf) {
  if (problem.view_charts != 1) return false;
  auto Coordinates = [](const std::array<BigInt, 3> &v) {
    GoldenVector result;
    for (int i = 0; i < 3; i++) result[i].a = BigRat(v[i], BigInt(ONE));
    return result;
  };
  std::vector<GoldenVector> views, rotations;
  for (const auto &[p, q] : ViewPolygon(problem, leaf)) {
    views.push_back(Coordinates({BigInt(ONE), BigInt(p), BigInt(q)}));
  }
  for (const Quaternion &quat : RotationCorners(leaf)) {
    rotations.push_back(Coordinates({quat[1], quat[2], quat[3]}));
  }
  return region.cap.empty() ? InTube(region, views, rotations) :
    InCap(region, views, rotations);
}

static bool InRegion(const Problem &problem, const Leaf &leaf) {
  if (leaf.region >= (int)problem.regions.size()) return false;
  if (leaf.rotation_chart != 0) return false;
  const Region &region = problem.regions[leaf.region];
  if (!region.frame.empty()) return InGoldenRegion(problem, region, leaf);
  if (!problem.symmetric && !(region.view.empty() && region.rows.empty())) {
    return false;
  }
  for (const auto &[p, q] : ViewPolygon(problem, leaf)) {
    for (const std::vector<int64_t> &a : region.view) {
      if (a[0] * ONE + a[1] * p + a[2] * q < 0) return false;
    }
  }
  for (const Quaternion &quat : RotationCorners(leaf)) {
    for (const std::vector<int64_t> &a : region.rot) {
      // The coordinates are shifted in the other charts of the view.
      BigInt value(0);
      for (int i = 0; i < 3; i++) {
        value = value + BigInt(a[(i + leaf.view_chart) % 3]) * quat[1 + i];
      }
      if (BigInt::Abs(value) > BigInt(a[3]) * BigInt(ONE)) return false;
    }
  }
  for (const std::vector<int64_t> &a : region.rows) {
    // At all corners of the box.
    for (int corner = 0; corner < 32; corner++) {
      BigInt value = BigInt(a[0]) * BigInt(ONE);
      for (int i = 0; i < 5; i++) {
        const auto &[low, high] = leaf.box[i];
        value = value + BigInt(a[1 + i]) * BigInt(corner >> i & 1 ? high : low);
      }
      if (value < 0) return false;
    }
  }
  return true;
}

// All views of the box violate the same inequality of the domain.
static bool OutsideDomain(const Problem &problem, const Leaf &leaf) {
  for (const std::vector<int64_t> &a : problem.domain) {
    bool all_outside = true;
    for (const auto &[p, q] : ViewPolygon(problem, leaf)) {
      if (a[0] * ONE + a[1] * p + a[2] * q >= 0) all_outside = false;
    }
    if (all_outside) return true;
  }
  return false;
}

static void CheckLimits(const Problem &problem) {
  CHECK(problem.axes.size() + problem.improper.size() <= 16);
  for (size_t i = 0; i < problem.improper.size(); i++) {
    const int64_t bound = problem.improper_bounds[i];
    CHECK(bound > 0 && bound <= 128) << "Bad bound of a flip.";
    // Otherwise a smallest rotation needn't satisfy the inequality.
    int64_t size = 0;
    for (int64_t x : problem.improper[i]) {
      CHECK(std::abs(x) <= 128) << "Large flip.";
      size += x * x;
    }
    CHECK(size > 0 && size <= problem.flip_root * bound * bound)
      << "The bound of a flip is too small.";
  }
  for (const Region &region : problem.regions) {
    const int shapes = !region.cap.empty() + !region.tube.empty();
    CHECK(shapes == (region.frame.empty() ? 0 : 1))
      << "A golden_frame needs one cap or tube, and they need it.";
    CHECK(shapes == 0 || (region.view.empty() && region.rot.empty() &&
                          region.rows.empty()))
      << "A cap or a tube with other inequalities.";
    for (const std::vector<int64_t> &a : region.view) {
      for (int64_t x : a) CHECK(std::abs(x) <= 1 << 20) << "Large region.";
    }
    for (const std::vector<int64_t> &a : region.rot) {
      CHECK(a[3] >= 0) << "Empty region.";
    }
  }
}

// The least `top` with 2^90 m + 2^83 k unit < 2^top. Here m is the largest
// coordinate, and k the largest number in an inequality of the cell.
static int LeastTop(const Problem &problem) {
  BigInt m(0);
  for (const std::vector<Vector> &list : problem.lists) {
    for (const Vector &v : list) {
      for (const BigInt &x : v) {
        if (BigInt::Abs(x) > m) m = BigInt::Abs(x);
      }
    }
  }
  int64_t k = 1;
  for (size_t i = 0; i < problem.axes.size(); i++) {
    k = std::max(k, problem.bounds[i]);
    for (int64_t x : problem.axes[i]) k = std::max(k, std::abs(x));
  }
  for (size_t i = 0; i < problem.improper.size(); i++) {
    k = std::max(k, problem.improper_bounds[i]);
    for (int64_t x : problem.improper[i]) k = std::max(k, std::abs(x));
  }
  const BigInt size = BigInt::LeftShift(m, 90) +
    BigInt::LeftShift(BigInt(k) * problem.multiplier_unit, 83);
  int top = 0;
  while (BigInt::LeftShift(BigInt(1), top) <= size) top++;
  return top;
}

// The coordinates in view chart c: the first one is the largest of the view.
template<class T>
static void Shift(int c, T *v) {
  std::rotate(v->begin(), v->begin() + c, v->begin() + 3);
}

// The same problem, with the coordinates of a view chart. Only the regions
// are not changed.
static Problem InViewChart(const Problem &problem, int c) {
  Problem shifted = problem;
  for (std::vector<Vector> &list : shifted.lists) {
    for (Vector &v : list) Shift(c, &v);
  }
  for (auto &a : shifted.axes) Shift(c, &a);
  for (auto &a : shifted.domain) Shift(c, &a);
  CHECK(c == 0 || shifted.improper.empty());
  return shifted;
}

static bool Correct(const Problem &problem, const Leaf &leaf) {
  switch (leaf.kind) {
  case 5:
  case 6:
    for (const std::vector<Vector> &list : problem.lists) {
      if (!CorrectWitness(problem, list, leaf)) return false;
    }
    return true;
  case 7:
    if (OutsideDomain(problem, leaf)) return true;
    // The views with p = q in the box are also in the box above the diagonal,
    // or at its right.
    return problem.ordered && leaf.box[0].second <= leaf.box[1].first &&
      leaf.box[1].first < ONE;
  case 8:
    return InRegion(problem, leaf);
  default:
    return false;
  }
}

int main(int argc, char **argv) {
  ANSI::Init();
  CHECK(argc == 3 || argc == 4)
    << "Usage: ./verify.exe solids/NAME.txt CERTIFICATE [THREADS]";
  const Problem problem = ReadProblem(argv[1]);
  const int threads = argc > 3 ? atoi(argv[3]) : 8;
  CheckLimits(problem);

  std::vector<Problem> charts;
  for (int c = 0; c < problem.view_charts; c++) {
    charts.push_back(InViewChart(problem, c));
  }

  std::set<std::pair<int, int>> missing;
  for (int v = 0; v < problem.view_charts; v++) {
    for (int r = 0; r < problem.rotation_charts; r++) missing.emplace(v, r);
  }

  std::vector<Leaf> leaves;
  for (const std::string &line :
         Util::NormalizeLines(Util::ReadFileToLines(argv[2]))) {
    const std::vector<std::string> words = Util::Tokenize(line, ' ');
    CHECK(words.size() == 3) << "Bad line in " << argv[2];
    Leaf root{.view_chart = atoi(words[0].c_str()),
              .rotation_chart = atoi(words[1].c_str())};
    CHECK(missing.erase({root.view_chart, root.rotation_chart}) == 1)
      << "Unexpected root box.";
    const std::pair<int, int> views = {problem.lowest, ONE};
    const std::pair<int, int> all = {-ONE, ONE};
    root.box = {views, views, all, all, all};
    TreeReader reader(problem, words[2], &leaves);
    reader.Read(root);
    CHECK(reader.AtEnd()) << "There are digits after the tree.";
  }
  Print("The checker in Lean needs top >= {}\n", LeastTop(problem));
  CHECK(missing.empty()) << missing.size() << " root boxes are missing.";

  std::vector<char> correct(leaves.size(), 0);
  ParallelComp(leaves.size(), [&](int64_t i) {
    correct[i] = Correct(charts[leaves[i].view_chart], leaves[i]) ? 1 : 0;
  }, threads);

  std::array<int64_t, 9> kinds = {};
  int64_t wrong = 0;
  for (size_t i = 0; i < leaves.size(); i++) {
    kinds[leaves[i].kind]++;
    if (correct[i] == 0) wrong++;
  }
  Print("{} witnesses, {} with multipliers, {} outside, {} handled\n",
        kinds[5], kinds[6], kinds[7], kinds[8]);
  if (wrong > 0) {
    Print(ARED("{} leaves are wrong or open") "\n", wrong);
    return 1;
  }
  Print(AGREEN("OK") "\n");
  return 0;
}
