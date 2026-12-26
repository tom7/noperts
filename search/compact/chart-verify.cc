// Checks the certificates of local charts again, from the definitions. This
// shares no code with the search: it has its own readers, and it never handles
// a polynomial. It evaluates the inequality of a leaf at the points of a grid,
// with rationals, and gets the Bernstein coefficients by interpolation. It
// isn't a part of the proof either; proof/ has that.
//
//   ./chart-verify.exe SOLID CHARTS CERTIFICATE
//
// CHARTS has the geometry (the format is explained in chart-spec.h), and
// CERTIFICATE has a tree for each chart (chart-certificate.h).
//
// What it checks:
//
//   leaf      At a pose x of the box, let n be the view, N / D the rotation
//             and g >= 0 the inequality of the cell. For each contact
//             (i, j, e, c) the outer vertex j is extreme in the direction
//             n x c; the vectors c with the same e have the sum 0, and two of
//             them aren't parallel; and
//               sum s^e (n x c).(N v_i - D v_j) >= (l0 + l1 r) g.
//             Then the pose isn't a passage: the inner vertices would be
//             strictly inside, and the left side negative.
//   strict    The same with |u|^2 added to the right side, for the quaternion
//             (q, u). Then the inner shadow doesn't fit even with contact,
//             unless the rotation is the identity. The program says how many
//             leaves have this property; it isn't required.
//   outside   The views of the box aren't in the chamber.
//   regions   Each pose of the region of the solid's file, with a view in the
//             domain, is in some chart. This is exact too: the views are cut
//             into polygons. If a family leaves some faces to another one,
//             that part is only tested with random poses.

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <format>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "ansi.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "randutil.h"
#include "threadutil.h"
#include "util.h"

namespace {

using Vector = std::array<BigRat, 3>;

struct Region {
  std::string name;
  // 0 <= A + B p + C q.
  std::vector<Vector> view;
  // |a.w| <= b.
  std::vector<std::pair<Vector, BigRat>> rot;
};

struct Problem {
  std::vector<Vector> vertices;
  // The domain of the views (1, p, q) is lowest <= q <= p <= 1.
  bool symmetric = false;
  int lowest = -1;
  std::vector<Region> regions;
};

// A family of charts: its poses have s, x1, x2, a, b as coordinates.
struct Family {
  std::string name, region;
  bool curve = false;
  Vector e, b1, b2;
  std::array<Vector, 3> w;
  int spin_power = 0;
  BigRat spin_factor = BigRat(1), scalar = BigRat(1), size = BigRat(0);
  // Only t1, t2 >= 0.
  bool wedge = false;
  // The range of t in a curve.
  BigRat t_low = BigRat(0), t_high = BigRat(0);
  std::vector<std::array<BigRat, 2>> chamber;
  std::optional<std::array<BigRat, 4>> mirror;
  // Region, view face, rotation face.
  std::vector<std::array<int, 3>> skipped;
};

struct Contact {
  int inner = 0, outer = 0, power = 0;
  Vector c;
};

struct Interval {
  BigRat lo, hi;
};
using Box = std::array<Interval, 5>;

struct Leaf {
  const Family *family = nullptr;
  std::array<int, 3> face = {0, 0, 0};
  Box box, root;
  bool outside = false;
  BigRat l0 = BigRat(0), l1 = BigRat(0);
  std::vector<Contact> contacts;
};

// The words of a file, by lines, without comments and empty lines.
using Lines = std::vector<std::vector<std::string>>;

}  // namespace

static const BigRat ZERO = BigRat(0);
static const BigRat ONE = BigRat(1);

static BigRat DotProduct(const Vector &a, const Vector &b) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

static Vector CrossProduct(const Vector &a, const Vector &b) {
  return {a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2],
          a[0] * b[1] - a[1] * b[0]};
}

static Vector Times(const BigRat &f, const Vector &a) {
  return {f * a[0], f * a[1], f * a[2]};
}

static Vector Plus(const Vector &a, const Vector &b) {
  return {a[0] + b[0], a[1] + b[1], a[2] + b[2]};
}

static BigRat Power(const BigRat &x, int e) {
  BigRat y = ONE;
  for (int i = 0; i < e; i++) y = y * x;
  return y;
}

// ---- Input.

static Lines ReadLines(const std::string &filename) {
  Lines lines;
  std::vector<std::string> raw = Util::ReadFileToLines(filename);
  CHECK(!raw.empty()) << "Can't read " << filename;
  for (const std::string &line : raw) {
    std::vector<std::string> words;
    for (const std::string &word : Util::Tokenize(line, ' ')) {
      if (word.starts_with("#")) break;
      if (!word.empty()) words.push_back(word);
    }
    if (!words.empty()) lines.push_back(words);
  }
  return lines;
}

static Vector GetVector(const std::vector<std::string> &words, size_t first) {
  CHECK(words.size() >= first + 3) << words[0];
  return {BigRat(words[first]), BigRat(words[first + 1]),
          BigRat(words[first + 2])};
}

static int GetInt(const std::vector<std::string> &words, size_t i) {
  CHECK(i < words.size()) << words[0];
  std::optional<int64_t> value = Util::ParseInt64Opt(words[i]);
  CHECK(value.has_value()) << "Not an integer: " << words[i];
  return (int)value.value();
}

static Problem ReadProblem(const std::string &filename) {
  Problem problem;
  for (const std::vector<std::string> &words : ReadLines(filename)) {
    if (words[0] == "symmetry") {
      problem.symmetric = words[1] != "none";
      if (words[1] == "tetrahedral") problem.lowest = 0;

    } else if (words[0] == "vertex") {
      problem.vertices.push_back(GetVector(words, 1));

    } else if (words[0] == "region") {
      problem.regions.push_back({.name = words[1]});

    } else if (words[0] == "view") {
      problem.regions.back().view.push_back(GetVector(words, 1));

    } else if (words[0] == "rot") {
      problem.regions.back().rot.emplace_back(GetVector(words, 1),
                                              BigRat(words[4]));
    }
  }
  return problem;
}

static std::vector<Family> ReadFamilies(const std::string &filename) {
  std::vector<Family> families;
  for (const std::vector<std::string> &words : ReadLines(filename)) {
    const std::string &key = words[0];
    if (key == "chart") {
      families.push_back({.name = words[1]});
      continue;
    }
    CHECK(!families.empty()) << key << " before the first chart.";
    Family &family = families.back();
    if (key == "region") {
      family.region = words[1];
    } else if (key == "kind") {
      CHECK(words[1] == "point" || words[1] == "curve") << words[1];
      family.curve = words[1] == "curve";
    } else if (key == "e") {
      family.e = GetVector(words, 1);
    } else if (key == "b1") {
      family.b1 = GetVector(words, 1);
    } else if (key == "b2") {
      family.b2 = GetVector(words, 1);
    } else if (key == "w0" || key == "w1" || key == "w2") {
      family.w[key[1] - '0'] = GetVector(words, 1);
    } else if (key == "wedge") {
      family.wedge = true;
    } else if (key == "size") {
      family.size = BigRat(words[1]);
    } else if (key == "curve_range") {
      family.t_low = BigRat(words[1]);
      family.t_high = BigRat(words[2]);
    } else if (key == "spin_power") {
      family.spin_power = GetInt(words, 1);
    } else if (key == "spin_factor") {
      family.spin_factor = BigRat(words[1]);
    } else if (key == "scalar") {
      family.scalar = BigRat(words[1]);
    } else if (key == "chamber") {
      family.chamber.push_back({BigRat(words[1]), BigRat(words[2])});
    } else if (key == "mirror") {
      family.mirror = {BigRat(words[1]), BigRat(words[2]), BigRat(words[3]),
                       BigRat(words[4])};
    } else if (key == "skip") {
      family.skipped.push_back(
          {GetInt(words, 1), GetInt(words, 2), GetInt(words, 3)});
    } else if (key == "only_rotation_face") {
      for (int view_face = 0; view_face < 4; view_face++) {
        for (int f = 0; f < 6; f++) {
          if (f == GetInt(words, 1)) continue;
          family.skipped.push_back({1, view_face, f});
          family.skipped.push_back({2, view_face, f});
        }
      }
    } else {
      // These only matter for the search.
      CHECK(key == "loose" || key == "unused" || key == "keep_s" ||
            key == "depth") << key;
    }
  }
  return families;
}

// The ranges of the five coordinates.
static Box RootBox(const Family &family, int region) {
  const Interval both = {BigRat(-1), ONE}, positive = {ZERO, ONE};
  const Interval offset = family.wedge ? positive : both;
  return {Interval{ZERO, family.size},
          family.curve ? Interval{family.t_low, family.t_high} : offset,
          region == 2 ? positive : offset, both, both};
}

// Reads a tree, and appends its leaves.
static void ReadTree(const Lines &lines, size_t *next, const Leaf &node,
                     std::vector<Leaf> *leaves) {
  CHECK(*next < lines.size()) << "Unexpected end of the certificate.";
  const std::vector<std::string> &words = lines[(*next)++];
  if (words[0] == "split") {
    const int axis = GetInt(words, 1);
    CHECK(axis >= 0 && axis < 5);
    Leaf low = node, high = node;
    const BigRat middle = (node.box[axis].lo + node.box[axis].hi) / 2;
    low.box[axis].hi = middle;
    high.box[axis].lo = middle;
    ReadTree(lines, next, low, leaves);
    ReadTree(lines, next, high, leaves);
    return;
  }

  Leaf leaf = node;
  if (words[0] == "outside") {
    leaf.outside = true;

  } else {
    CHECK(words[0] == "leaf") << "Not a node: " << words[0];
    leaf.l0 = BigRat(words[1]);
    leaf.l1 = BigRat(words[2]);
    while (*next < lines.size() && lines[*next][0] == "contact") {
      const std::vector<std::string> &w = lines[(*next)++];
      leaf.contacts.push_back(
          Contact{.inner = GetInt(w, 1), .outer = GetInt(w, 2),
                  .power = GetInt(w, 3), .c = GetVector(w, 4)});
    }
  }
  leaves->push_back(leaf);
}

// ---- The geometry of a chart.

namespace {
struct Pose {
  Vector n;
  BigRat q;
  Vector u;
};

struct ChartMap {
  const Family &family;
  int region = 1, view_face = 0, rotation_face = 0;

  explicit ChartMap(const Leaf &leaf)
      : family(*leaf.family), region(leaf.face[0]), view_face(leaf.face[1]),
        rotation_face(leaf.face[2]) {}

  // The view is e + c1 b1 + c2 b2.
  std::array<BigRat, 2> Offset(const std::array<BigRat, 5> &x) const {
    const BigRat sign = BigRat(view_face % 2 == 0 ? 1 : -1);
    if (family.curve) {
      return {x[0] * (region == 1 ? x[2] : sign), x[1]};
    }
    if (region == 1) return {x[0] * x[1], x[0] * x[2]};
    if (view_face < 2) return {x[0] * sign, x[0] * x[1]};
    return {x[0] * x[1], x[0] * sign};
  }

  // The size of the rotation relative to s.
  BigRat Ratio(const std::array<BigRat, 5> &x) const {
    return region == 1 ? ONE : x[2];
  }

  Pose At(const std::array<BigRat, 5> &x) const {
    const std::array<BigRat, 2> c = Offset(x);
    Pose pose;
    pose.n = Plus(family.e, Plus(Times(c[0], family.b1),
                                 Times(c[1], family.b2)));
    pose.q = family.scalar;
    pose.u = {ZERO, ZERO, ZERO};
    int next = 3;
    for (int i = 0; i < 3; i++) {
      BigRat y = i == rotation_face / 2 ?
        BigRat(rotation_face % 2 == 0 ? 1 : -1) : x[next++];
      y = y * x[0] * Ratio(x);
      if (i == 2) y = y * Power(x[0], family.spin_power) * family.spin_factor;
      pose.u = Plus(pose.u, Times(y, family.w[i]));
    }
    return pose;
  }

  // The degrees that the checker in Lean uses (Spec.deg).
  std::array<int, 5> Degree(int max_power) const {
    const int x1 = 1;
    const int x2 = region == 1 ? 1 : 0;
    const int r = region == 1 ? 0 : 1;
    const int turn = 2 * (family.spin_power + 1);
    if (family.mirror.has_value()) {
      return {std::max(turn + 1 + max_power, turn + 2), 2 * x1,
              3 * r + 2 * x2, 2, 2};
    }
    return {turn + 1 + max_power, x1, 2 * r + x2, 2, 2};
  }
};
}  // namespace

// N x, for the quaternion (q, u) and N = |(q, u)|^2 times the rotation.
static Vector Rotate(const Pose &pose, const Vector &x) {
  const BigRat uu = DotProduct(pose.u, pose.u);
  Vector y = Times(pose.q * pose.q - uu, x);
  y = Plus(y, Times(DotProduct(pose.u, x) * 2, pose.u));
  return Plus(y, Times(pose.q * 2, CrossProduct(pose.u, x)));
}

// 2 q^2 |n|^2 - (q (n.m) + u.(m0 n + m x n))^2, for the improper symmetry with
// (m0, m). It isn't negative in the cell.
static BigRat CellInequality(const Pose &pose,
                             const std::array<BigRat, 4> &mirror) {
  const Vector m = {mirror[1], mirror[2], mirror[3]};
  const Vector v = Plus(Times(mirror[0], pose.n), CrossProduct(m, pose.n));
  const BigRat z = pose.q * DotProduct(pose.n, m) + DotProduct(pose.u, v);
  return pose.q * pose.q * DotProduct(pose.n, pose.n) * 2 - z * z;
}

// ---- Bernstein coefficients from the values at the points i / d.

static BigRat Binomial(int n, int k) {
  BigRat b = ONE;
  for (int i = 0; i < k; i++) b = b * (n - i) / (i + 1);
  return b;
}

// The matrix that takes the values at 0, 1/d, ..., 1 to the coefficients.
static std::vector<std::vector<BigRat>> InterpolationMatrix(int d) {
  const int num = d + 1;
  std::vector<std::vector<BigRat>> a(num, std::vector<BigRat>(2 * num, ZERO));
  for (int i = 0; i < num; i++) {
    const BigRat y = d == 0 ? ZERO : BigRat(i, d);
    for (int j = 0; j < num; j++) {
      a[i][j] = Binomial(d, j) * Power(y, j) * Power(ONE - y, d - j);
    }
    a[i][num + i] = ONE;
  }
  // Gauss-Jordan elimination.
  for (int c = 0; c < num; c++) {
    int pivot = c;
    while (pivot < num && a[pivot][c] == ZERO) pivot++;
    CHECK(pivot < num) << "Singular";
    std::swap(a[c], a[pivot]);
    const BigRat f = a[c][c];
    for (BigRat &x : a[c]) x = x / f;
    for (int i = 0; i < num; i++) {
      if (i == c) continue;
      const BigRat g = a[i][c];
      for (int j = 0; j < 2 * num; j++) a[i][j] = a[i][j] - g * a[c][j];
    }
  }
  for (std::vector<BigRat> &row : a) row.erase(row.begin(), row.begin() + num);
  return a;
}

// Replaces values on the grid (first coordinate fastest) by coefficients.
static void Interpolate(const std::array<int, 5> &degree,
                        std::vector<BigRat> *values) {
  size_t stride = 1;
  for (int d : degree) {
    const std::vector<std::vector<BigRat>> matrix = InterpolationMatrix(d);
    for (size_t start = 0; start < values->size(); start++) {
      if (start / stride % (d + 1) != 0) continue;
      std::vector<BigRat> line;
      for (int i = 0; i <= d; i++) {
        line.push_back((*values)[start + i * stride]);
      }
      for (int i = 0; i <= d; i++) {
        BigRat sum = ZERO;
        for (int j = 0; j <= d; j++) sum = sum + matrix[i][j] * line[j];
        (*values)[start + i * stride] = sum;
      }
    }
    stride *= d + 1;
  }
}

static bool AllNonnegative(const std::vector<BigRat> &values) {
  for (const BigRat &x : values) {
    if (x < ZERO) return false;
  }
  return true;
}

// ---- Leaves.

// The point of the box with relative coordinates y.
static std::array<BigRat, 5> PointOf(const Box &box,
                                     const std::array<BigRat, 5> &y) {
  std::array<BigRat, 5> x;
  for (int i = 0; i < 5; i++) {
    x[i] = box[i].lo + (box[i].hi - box[i].lo) * y[i];
  }
  return x;
}

static std::array<BigRat, 5> Corner(const Box &box, int corner) {
  std::array<BigRat, 5> y;
  for (int i = 0; i < 5; i++) y[i] = BigRat(corner >> i & 1);
  return PointOf(box, y);
}

// All views of the box are outside of the chamber, or in another box of the
// tree. Each inequality of the chamber is affine in each coordinate. If its
// left side is at most 0 at the corners, then only a view where it is 0 can be
// in the chamber. That view is in the next box if the left side grows with a
// coordinate whose range continues.
static bool IsOutside(const Leaf &leaf) {
  const ChartMap chart(leaf);
  for (const auto &[alpha, beta] : leaf.family->chamber) {
    // In a curve chart, alpha belongs to t.
    auto Value = [&](int corner) {
      const std::array<BigRat, 2> c = chart.Offset(Corner(leaf.box, corner));
      return leaf.family->curve ? alpha * c[1] + beta * c[0] :
        alpha * c[0] + beta * c[1];
    };
    // In a point chart the offsets are multiples of s, which doesn't matter.
    auto Scaled = [&](int corner) {
      if (leaf.family->curve) return Value(corner);
      Leaf unit = leaf;
      unit.box[0] = {ONE, ONE};
      const std::array<BigRat, 2> c = chart.Offset(Corner(unit.box, corner));
      return alpha * c[0] + beta * c[1];
    };

    bool never_positive = true, negative = true;
    for (int corner = 0; corner < 8; corner++) {
      if (Scaled(corner) > ZERO) never_positive = false;
      if (Scaled(corner) >= ZERO) negative = false;
    }
    if (negative) return true;
    if (!never_positive) continue;
    for (int axis = 0; axis < 3; axis++) {
      if (leaf.box[axis].hi == leaf.root[axis].hi) continue;
      bool grows = true;
      for (int corner = 0; corner < 8; corner++) {
        if (corner >> axis & 1) continue;
        if (Scaled(corner | 1 << axis) <= Scaled(corner)) grows = false;
      }
      if (grows) return true;
    }
  }
  return false;
}

static bool IsSkipped(const Family &family, const std::array<int, 3> &face) {
  return std::find(family.skipped.begin(), family.skipped.end(), face) !=
    family.skipped.end();
}

// The views of a face of region 2 are outside of the chamber, or they are at an
// end of the face, and so in the next face, which has to be in `present`.
static bool FaceUnneeded(const Leaf &root,
                         const std::map<std::array<int, 3>, int> &present) {
  if (root.family->curve || root.face[0] != 2) return IsOutside(root);
  for (const auto &[alpha, beta] : root.family->chamber) {
    bool unneeded = true;
    for (int end = 0; end < 2; end++) {
      const std::array<BigRat, 5> x = {ONE, end == 1 ? ONE : BigRat(-1), ZERO,
                                       ZERO, ZERO};
      const std::array<BigRat, 2> t = ChartMap(root).Offset(x);
      const BigRat value = alpha * t[0] + beta * t[1];
      if (value > ZERO) unneeded = false;
      if (value == ZERO) {
        const int next = (root.face[1] < 2 ? 2 : 0) + (end == 1 ? 0 : 1);
        const std::array<int, 3> face = {2, next, root.face[2]};
        if (!present.contains(face) && !IsSkipped(*root.family, face)) {
          unneeded = false;
        }
      }
    }
    if (unneeded) return true;
  }
  return false;
}

// The conditions for the contacts alone.
static bool ContactsOk(const Problem &problem, const Leaf &leaf) {
  std::map<int, Vector> sums;
  bool nontrivial = false;
  for (const Contact &a : leaf.contacts) {
    if (a.inner < 0 || a.inner >= (int)problem.vertices.size() ||
        a.outer < 0 || a.outer >= (int)problem.vertices.size() ||
        a.power < 0) return false;
    if (!sums.contains(a.power)) sums[a.power] = {ZERO, ZERO, ZERO};
    sums[a.power] = Plus(sums[a.power], a.c);
    for (const Contact &b : leaf.contacts) {
      if (a.power != b.power) continue;
      for (const BigRat &x : CrossProduct(a.c, b.c)) {
        if (x != ZERO) nontrivial = true;
      }
    }
  }
  if (!nontrivial) return false;
  for (const auto &[power, sum] : sums) {
    for (const BigRat &x : sum) {
      if (x != ZERO) return false;
    }
  }

  // The support is affine in each of s, x1, x2, and doesn't depend on a, b.
  const ChartMap chart(leaf);
  for (int corner = 0; corner < 8; corner++) {
    const Vector n = chart.At(Corner(leaf.box, corner)).n;
    for (const Contact &contact : leaf.contacts) {
      const Vector d = CrossProduct(n, contact.c);
      const BigRat support = DotProduct(d, problem.vertices[contact.outer]);
      for (const Vector &v : problem.vertices) {
        if (DotProduct(d, v) > support) return false;
      }
    }
  }
  return true;
}

// Whether the leaf is correct, and whether it is strict.
static std::pair<bool, bool> TestLeaf(const Problem &problem,
                                      const Leaf &leaf) {
  if (leaf.l0 < ZERO || leaf.l1 < ZERO || !ContactsOk(problem, leaf)) {
    return {false, false};
  }
  if (!leaf.family->mirror.has_value() &&
      (leaf.l0 != ZERO || leaf.l1 != ZERO)) return {false, false};

  const ChartMap chart(leaf);
  int max_power = 1;
  for (const Contact &c : leaf.contacts) {
    max_power = std::max(max_power, c.power);
  }
  const std::array<int, 5> degree = chart.Degree(max_power);
  size_t size = 1;
  for (int d : degree) size *= d + 1;

  std::vector<BigRat> values, squares;
  values.reserve(size);
  squares.reserve(size);
  for (size_t index = 0; index < size; index++) {
    std::array<BigRat, 5> y;
    size_t rest = index;
    for (int i = 0; i < 5; i++) {
      y[i] = degree[i] == 0 ? ZERO :
        BigRat((int64_t)(rest % (degree[i] + 1)), degree[i]);
      rest /= degree[i] + 1;
    }
    const std::array<BigRat, 5> x = PointOf(leaf.box, y);
    const Pose pose = chart.At(x);
    const BigRat uu = DotProduct(pose.u, pose.u);
    const BigRat norm = pose.q * pose.q + uu;

    BigRat value = ZERO;
    for (const Contact &c : leaf.contacts) {
      const Vector d = CrossProduct(pose.n, c.c);
      value = value + Power(x[0], c.power) *
        (DotProduct(d, Rotate(pose, problem.vertices[c.inner])) -
         norm * DotProduct(d, problem.vertices[c.outer]));
    }
    if (leaf.family->mirror.has_value()) {
      value = value - (leaf.l0 + leaf.l1 * chart.Ratio(x)) *
        CellInequality(pose, leaf.family->mirror.value());
    }
    values.push_back(value);
    squares.push_back(uu);
  }
  Interpolate(degree, &values);
  if (!AllNonnegative(values)) return {false, false};

  Interpolate(degree, &squares);
  for (size_t i = 0; i < size; i++) values[i] = values[i] - squares[i];
  return {true, AllNonnegative(values)};
}

// ---- Do the charts cover the region?

// The rows r with v = sum_i (r_i . v) m_i.
static std::array<Vector, 3> DualBasis(const Vector &m0, const Vector &m1,
                                       const Vector &m2) {
  const BigRat det = DotProduct(m0, CrossProduct(m1, m2));
  CHECK(det != ZERO) << "The vectors aren't a basis.";
  return {Times(ONE / det, CrossProduct(m1, m2)),
          Times(ONE / det, CrossProduct(m2, m0)),
          Times(ONE / det, CrossProduct(m0, m1))};
}

// A convex polygon of views (1, p, q), by its corners in order.
using Polygon = std::vector<Vector>;

// The part with a.n >= 0.
static Polygon Cut(const Polygon &polygon, const Vector &a) {
  Polygon out;
  for (size_t i = 0; i < polygon.size(); i++) {
    const Vector &v = polygon[i], &w = polygon[(i + 1) % polygon.size()];
    const BigRat x = DotProduct(a, v), y = DotProduct(a, w);
    if (x >= ZERO) out.push_back(v);
    if ((x > ZERO && y < ZERO) || (x < ZERO && y > ZERO)) {
      const BigRat f = x / (x - y);
      out.push_back(Plus(Times(ONE - f, v), Times(f, w)));
    }
  }
  return out;
}

static BigRat TwiceArea(const Polygon &polygon) {
  BigRat sum = ZERO;
  for (size_t i = 0; i < polygon.size(); i++) {
    sum = sum + CrossProduct(polygon[i], polygon[(i + 1) % polygon.size()])[0];
  }
  return BigRat::Abs(sum);
}

// The views with offsets in the range of the family: a.n >= 0 for each a.
static std::vector<Vector> ViewsOf(const Family &family) {
  const std::array<Vector, 3> dual = DualBasis(family.e, family.b1, family.b2);
  auto AtLeast = [&](int i, const BigRat &bound) {
    return Plus(dual[i], Times(ZERO - bound, dual[0]));
  };
  auto AtMost = [&](int i, const BigRat &bound) {
    return Times(BigRat(-1), AtLeast(i, bound));
  };
  const BigRat low = family.wedge ? ZERO : ZERO - family.size;
  if (family.curve) {
    return {dual[0], AtLeast(1, low), AtMost(1, family.size),
            AtLeast(2, family.t_low), AtMost(2, family.t_high)};
  }
  return {dual[0], AtLeast(1, low), AtMost(1, family.size),
          AtLeast(2, low), AtMost(2, family.size)};
}

// All rotations of the region have coordinates in the range of the family:
// |y0|, |y1| <= size and |y2| <= size^(1 + k), where
// q w = y0 w0 + y1 w1 + l y2 w2. The region is the convex hull of its corners.
static bool RotationsOk(const Region &region, const Family &family) {
  const std::array<Vector, 3> dual =
    DualBasis(family.w[0], family.w[1], family.w[2]);
  const size_t num = region.rot.size();
  int corners = 0;
  for (size_t i = 0; i < num; i++) {
    for (size_t j = 0; j < i; j++) {
      for (size_t k = 0; k < j; k++) {
        const Vector &a = region.rot[i].first, &b = region.rot[j].first,
          &c = region.rot[k].first;
        if (DotProduct(a, CrossProduct(b, c)) == ZERO) continue;
        // w = sum of (value) (dual vector).
        const std::array<Vector, 3> basis = DualBasis(a, b, c);
        for (int signs = 0; signs < 8; signs++) {
          auto Signed = [&](int bit, const BigRat &x) {
            return signs >> bit & 1 ? ZERO - x : x;
          };
          const Vector w =
            Plus(Times(Signed(0, region.rot[i].second), basis[0]),
                 Plus(Times(Signed(1, region.rot[j].second), basis[1]),
                      Times(Signed(2, region.rot[k].second), basis[2])));
          bool inside = true;
          for (const auto &[r, bound] : region.rot) {
            if (BigRat::Abs(DotProduct(r, w)) > bound) inside = false;
          }
          if (!inside) continue;
          corners++;
          for (int m = 0; m < 3; m++) {
            BigRat y = BigRat::Abs(DotProduct(dual[m], w)) * family.scalar;
            BigRat bound = family.size;
            if (m == 2) {
              y = y / family.spin_factor;
              bound = Power(family.size, 1 + family.spin_power);
            }
            if (y > bound) return false;
          }
        }
      }
    }
  }
  // Three independent rows make it bounded.
  return corners > 0;
}

// The rest of the polygon without the views of the families from `index` on.
static BigRat UncoveredArea(const std::vector<const Family *> &families,
                            size_t index, const Polygon &polygon) {
  const BigRat area = TwiceArea(polygon);
  if (area == ZERO || index == families.size()) return area;
  BigRat uncovered = ZERO;
  Polygon rest = polygon;
  for (const Vector &a : ViewsOf(*families[index])) {
    uncovered = uncovered + UncoveredArea(families, index + 1,
                                          Cut(rest, Times(BigRat(-1), a)));
    rest = Cut(rest, a);
  }
  return uncovered;
}

// The views of the region in the domain.
static Polygon RegionViews(const Problem &problem, const Region &region) {
  CHECK(problem.symmetric) << "Regions need an ordered domain of views.";
  const BigRat low = BigRat(problem.lowest);
  Polygon views = {{ONE, low, low}, {ONE, ONE, low}, {ONE, ONE, ONE}};
  for (const Vector &a : region.view) views = Cut(views, a);
  return views;
}

static bool RegionCovered(const Problem &problem, const Region &region,
                          const std::vector<Family> &families) {
  const Polygon views = RegionViews(problem, region);
  if (TwiceArea(views) == ZERO) return false;

  std::vector<const Family *> useful;
  for (const Family &family : families) {
    if (family.region != region.name) continue;
    if (!RotationsOk(region, family)) {
      Print("  {} doesn't have all rotations.\n", family.name);
      return false;
    }
    // The views in the domain have to be in the chamber.
    const std::array<Vector, 3> dual =
      DualBasis(family.e, family.b1, family.b2);
    for (const auto &[alpha, beta] : family.chamber) {
      const Vector a = Plus(Times(alpha, dual[family.curve ? 2 : 1]),
                            Times(beta, dual[family.curve ? 1 : 2]));
      for (const Vector &n : views) {
        if (DotProduct(a, n) < ZERO) {
          Print("  The chamber of {} is too small.\n", family.name);
          return false;
        }
      }
    }
    useful.push_back(&family);
  }
  return UncoveredArea(useful, 0, views) == ZERO;
}

// ---- The same by random poses, with floating-point numbers. This also works
// if a family has no charts for some faces and another one has to help.

namespace {
struct FloatLeaf {
  const Leaf *leaf = nullptr;
  std::array<std::pair<double, double>, 5> box;
};
}  // namespace

static constexpr double EPSILON = 1e-9;

static double DotDouble(const Vector &a, const std::array<double, 3> &b) {
  return a[0].ToDouble() * b[0] + a[1].ToDouble() * b[1] +
    a[2].ToDouble() * b[2];
}

// Some leaf of the family contains the pose.
static bool InSomeLeaf(const Family &family,
                       const std::vector<FloatLeaf> &leaves,
                       const std::array<double, 3> &n,
                       const std::array<double, 3> &w) {
  const std::array<Vector, 3> view_dual =
    DualBasis(family.e, family.b1, family.b2);
  const std::array<Vector, 3> dual =
    DualBasis(family.w[0], family.w[1], family.w[2]);
  const double scale = DotDouble(view_dual[0], n);
  if (scale <= 0) return false;
  const std::array<double, 2> c = {DotDouble(view_dual[1], n) / scale,
                                   DotDouble(view_dual[2], n) / scale};
  std::array<double, 3> y;
  for (int i = 0; i < 3; i++) {
    y[i] = DotDouble(dual[i], w) * family.scalar.ToDouble();
  }
  y[2] /= family.spin_factor.ToDouble();

  const double offset =
    family.curve ? std::abs(c[0]) : std::max(std::abs(c[0]), std::abs(c[1]));
  const double turn = std::max({std::abs(y[0]), std::abs(y[1]),
      std::pow(std::abs(y[2]), 1.0 / (1 + family.spin_power))});
  const int region = turn <= offset ? 2 : 1;
  const double s = std::max(turn, offset);
  if (s == 0.0) return true;
  for (int i = 0; i < 3; i++) {
    y[i] /= i == 2 ? std::pow(s, 1 + family.spin_power) : s;
  }
  const double r =
    std::max({std::abs(y[0]), std::abs(y[1]), std::abs(y[2])});

  std::array<double, 5> x = {s, 0, 0, 0, 0};
  int view_face = 0;
  if (family.curve) {
    x[1] = c[1];
    x[2] = c[0] / s;
    if (region == 2) view_face = c[0] < 0 ? 1 : 0;
  } else {
    x[1] = c[0] / s;
    x[2] = c[1] / s;
    if (region == 2) {
      const int axis = std::abs(c[0]) >= std::abs(c[1]) ? 0 : 1;
      view_face = 2 * axis + (c[axis] < 0 ? 1 : 0);
      x[1] = c[1 - axis] / s;
    }
  }
  if (region == 2) x[2] = r;
  int axis = 0;
  for (int i = 1; i < 3; i++) {
    if (std::abs(y[i]) > std::abs(y[axis])) axis = i;
  }
  int next = 3;
  for (int i = 0; i < 3; i++) {
    if (i != axis) x[next++] = r > 0 ? y[i] / r : 0.0;
  }
  const std::array<int, 3> face = {region, view_face,
                                   2 * axis + (y[axis] < 0 ? 1 : 0)};

  for (const FloatLeaf &leaf : leaves) {
    if (leaf.leaf->family != &family || leaf.leaf->face != face ||
        leaf.leaf->outside) continue;
    bool inside = true;
    for (int i = 0; i < 5; i++) {
      if (x[i] < leaf.box[i].first - EPSILON ||
          x[i] > leaf.box[i].second + EPSILON) inside = false;
    }
    if (inside) return true;
  }
  return false;
}

// The number of random poses of the region that aren't in a leaf.
static int CountUncovered(const Problem &problem, const Region &region,
                          const std::vector<Family> &families,
                          const std::vector<Leaf> &leaves, int samples) {
  std::vector<FloatLeaf> float_leaves;
  for (const Leaf &leaf : leaves) {
    FloatLeaf f{.leaf = &leaf};
    for (int i = 0; i < 5; i++) {
      f.box[i] = {leaf.box[i].lo.ToDouble(), leaf.box[i].hi.ToDouble()};
    }
    float_leaves.push_back(f);
  }
  const Polygon polygon = RegionViews(problem, region);
  ArcFour rc("chart-verify");

  int uncovered = 0;
  for (int i = 0; i < samples; i++) {
    // A view near a corner of the polygon, or near a random point of it; some
    // rotations are much smaller than others.
    std::array<double, 3> n = {0, 0, 0};
    double total = 0.0;
    const double power = RandDouble(&rc) < 0.5 ? 1.0 : 12.0;
    for (const Vector &corner : polygon) {
      // Not on the boundary, which can be in two faces. (The boxes are closed,
      // so it is enough to cover the interior.)
      const double weight = 1e-6 + std::pow(RandDouble(&rc), power);
      total += weight;
      for (int j = 0; j < 3; j++) n[j] += weight * corner[j].ToDouble();
    }
    for (double &x : n) x /= total;
    // A direction, and then a rotation on the boundary of the region or
    // closer to the identity.
    std::array<double, 3> w;
    for (double &x : w) x = 2 * RandDouble(&rc) - 1;
    double size = 1e9;
    for (const auto &[a, b] : region.rot) {
      size = std::min(size, b.ToDouble() / std::abs(DotDouble(a, w)));
    }
    size *= 1 - 1e-12;
    if (RandDouble(&rc) < 0.9) size *= std::pow(10.0, -3 * RandDouble(&rc));
    for (double &x : w) x *= size;

    bool found = false;
    for (const Family &family : families) {
      if (!found && family.region == region.name) {
        found = InSomeLeaf(family, float_leaves, n, w);
      }
    }
    uncovered += found ? 0 : 1;
  }
  return uncovered;
}

// ---- The program.

int main(int argc, char **argv) {
  ANSI::Init();
  CHECK(argc >= 4) << "Usage: ./chart-verify.exe SOLID CHARTS CERTIFICATE";
  const Problem problem = ReadProblem(argv[1]);
  const std::vector<Family> families = ReadFamilies(argv[2]);
  const Lines lines = ReadLines(argv[3]);

  std::vector<Leaf> leaves;
  std::map<std::string, std::map<std::array<int, 3>, int>> trees;
  size_t next = 0;
  while (next < lines.size()) {
    const std::vector<std::string> &words = lines[next++];
    CHECK(words[0] == "chart" && words.size() == 5) << "Expected a chart.";
    Leaf root;
    for (const Family &family : families) {
      if (family.name == words[1]) root.family = &family;
    }
    CHECK(root.family != nullptr) << "There is no chart " << words[1];
    for (int i = 0; i < 3; i++) root.face[i] = GetInt(words, 2 + i);
    trees[words[1]][root.face]++;
    root.box = RootBox(*root.family, root.face[0]);
    root.root = root.box;
    ReadTree(lines, &next, root, &leaves);
  }

  bool all_ok = true;
  // Every face needs a tree, unless none of its views are in the chamber.
  for (const Family &family : families) {
    for (int region = 1; region <= 2; region++) {
      const int view_faces = region == 1 ? 1 : family.curve ? 2 : 4;
      for (int view_face = 0; view_face < view_faces; view_face++) {
        if (family.wedge && view_face % 2 == 1) continue;
        for (int rotation_face = 0; rotation_face < 6; rotation_face++) {
          Leaf root{.family = &family,
                    .face = {region, view_face, rotation_face},
                    .outside = true};
          root.box = RootBox(family, region);
          root.root = root.box;
          const std::map<std::array<int, 3>, int> &present =
            trees[family.name];
          if (present.contains(root.face)) {
            CHECK(present.at(root.face) == 1) << "Two trees for a face.";
            continue;
          }
          if (FaceUnneeded(root, present)) continue;
          if (IsSkipped(family, root.face)) continue;
          Print(ARED("MISSING") " chart {} {} {} {}\n", family.name, region,
                view_face, rotation_face);
          all_ok = false;
        }
      }
    }
  }

  std::vector<char> good(leaves.size(), 0), strict(leaves.size(), 0);
  ParallelComp(leaves.size(), [&](int64_t i) {
    if (leaves[i].outside) {
      good[i] = IsOutside(leaves[i]);
    } else {
      std::tie(good[i], strict[i]) = TestLeaf(problem, leaves[i]);
    }
  }, 8);

  for (const Family &family : families) {
    int num_leaves = 0, num_outside = 0, num_bad = 0, num_strict = 0;
    for (size_t i = 0; i < leaves.size(); i++) {
      if (leaves[i].family != &family) continue;
      (leaves[i].outside ? num_outside : num_leaves)++;
      num_bad += good[i] ? 0 : 1;
      num_strict += strict[i] ? 1 : 0;
    }
    Print("{}: {} leaves, {} of them strict; {} outside; {} wrong\n",
          family.name, num_leaves, num_strict, num_outside, num_bad);
    if (num_bad > 0) all_ok = false;
  }

  for (const Region &region : problem.regions) {
    bool mentioned = false, skips = false;
    for (const Family &family : families) {
      if (family.region != region.name) continue;
      mentioned = true;
      if (!family.skipped.empty()) skips = true;
    }
    if (!mentioned) continue;
    static constexpr int SAMPLES = 20000;
    const int uncovered =
      CountUncovered(problem, region, families, leaves, SAMPLES);
    const bool covered =
      uncovered == 0 && RegionCovered(problem, region, families);
    std::string how = "covered (exact)";
    if (uncovered > 0) {
      how = std::format(ARED("NOT COVERED") ", {} of {} random poses missing",
                        uncovered, SAMPLES);
    } else if (!covered) {
      how = ARED("NOT COVERED");
    } else if (skips) {
      how = std::format("covered, if the poses of the skipped faces are; {} "
                        "random poses are", SAMPLES);
    }
    Print("region {}: {}\n", region.name, how);
    if (!covered) all_ok = false;
  }

  if (!all_ok) {
    Print(ARED("NOT VERIFIED") "\n");
    return 1;
  }
  Print(AGREEN("OK") "\n");
  return 0;
}
