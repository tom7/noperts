#include "exact-test.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "box.h"
#include "certificate.h"
#include "solid.h"
#include "vec3.h"

using int128 = __int128;

// The sizes of the numbers, for 8 contacts and coordinates up to 2^28:
//   n                  2^14
//   c_s                2^15, and 2^18 for the one that is minus the sum
//   n x c_s            2^30                           2^33
//   (n x c_s).v        2^60                           2^63 (3 products, each
//                                                     less than 7/8 of 2^61)
//   sums over s        2^64  (so these need int128)
//   |Q|^2 sum          2^94, with all terms of f less than 2^97
//   times 2 UNIT       2^112
// There are at most 16 multipliers, up to 2^15. What they add is less than
// 2^87 for the unit 1 and inequalities with small numbers, so less than 2^122
// for units up to 2^28 and numbers up to 2^7.
static constexpr int64_t MAX_CONTACT = 1 << 15;
static constexpr int64_t MAX_MULTIPLIER = 1 << 15;

static void CheckRanges(const Solid &solid, const Witness &witness) {
  CHECK(solid.NumVertices() <= MAX_VERTICES);
  if (!solid.exact_lists.empty()) {
    CHECK(solid.exact_lists.size() == 1 + solid.other_lists.size());
    CHECK(solid.exact_multiplier_unit > 0);
    for (const std::vector<BigInt3> &list : solid.exact_lists) {
      CHECK(list.size() == solid.vertices.size());
    }
  }
  CHECK(solid.multiplier_unit > 0 &&
        solid.multiplier_unit <= MAX_COORDINATE);
  CHECK(solid.NumMultipliers() <= 16);
  auto CheckList = [&](const std::vector<Int3> &list) {
    CHECK(list.size() == solid.vertices.size());
    for (const Int3 &v : list) {
      for (int64_t x : v) CHECK(std::abs(x) <= MAX_COORDINATE);
    }
  };
  CheckList(solid.vertices);
  for (const std::vector<Int3> &list : solid.other_lists) CheckList(list);

  CHECK(witness.contacts.size() <= (size_t)MAX_STORED_CONTACTS);
  CHECK(witness.balance >= 0 && witness.balance < solid.NumVertices());
  for (const Contact &contact : witness.contacts) {
    CHECK(contact.vertex >= 0 && contact.vertex < solid.NumVertices());
    for (int64_t x : contact.c) CHECK(std::abs(x) <= MAX_CONTACT);
  }
  CHECK(witness.multipliers.empty() ||
        (int)witness.multipliers.size() == solid.NumMultipliers());
  for (int64_t x : witness.multipliers) CHECK(std::abs(x) <= MAX_MULTIPLIER);
}

namespace {
// The form f for one view: w[i][j] = sum_s d_s[i] s[j] for the directions
// d_s = n x c_s, and `outer` is the sum of the maxima. Number is int128 or
// BigInt; Coordinate is the type of the vertices.
template<class Number, class Coordinate>
struct Form {
  std::array<std::array<Number, 3>, 3> w;
  Number outer = Number(0);

  Form() {
    for (std::array<Number, 3> &row : w) row.fill(Number(0));
  }

  static Coordinate Reach(const Int3 &d, const std::array<Coordinate, 3> &v) {
    return v[0] * d[0] + v[1] * d[1] + v[2] * d[2];
  }

  void AddContact(const std::vector<std::array<Coordinate, 3>> &vertices,
                  const Int3 &n, const Contact &contact) {
    const Int3 d = Cross(n, contact.c);
    Coordinate farthest = Reach(d, vertices[0]);
    for (size_t j = 1; j < vertices.size(); j++) {
      Coordinate reach = Reach(d, vertices[j]);
      if (reach > farthest) farthest = std::move(reach);
    }
    outer = outer + farthest;
    const std::array<Coordinate, 3> &inner = vertices[contact.vertex];
    for (int i = 0; i < 3; i++) {
      for (int j = 0; j < 3; j++) w[i][j] = w[i][j] + inner[j] * d[i];
    }
  }

  Number Trace() const { return w[0][0] + w[1][1] + w[2][2]; }

  // The coefficient of u[i]^2.
  Number SquareCoefficient(int i) const {
    return w[i][i] * int64_t{2} - Trace() - outer;
  }

  Number Value(int64_t t, const Int3 &u) const {
    const int64_t uu = Dot(u, u);
    Number value = Trace() * (t * t - uu) - outer * (t * t + uu);
    for (int i = 0; i < 3; i++) {
      for (int j = 0; j < 3; j++) {
        value = value + w[i][j] * (2 * (u[i] * u[j]));
      }
    }
    return value + (w[2][1] - w[1][2]) * (2 * t * u[0]) +
      (w[0][2] - w[2][0]) * (2 * t * u[1]) +
      (w[1][0] - w[0][1]) * (2 * t * u[2]);
  }
};

// What the multipliers add for one view, times 2 UNIT.
class CellTerms {
 public:
  CellTerms(const Solid &solid, const Witness &witness, const Int3 &n) {
    if (witness.multipliers.empty()) return;

    size_t next = 0;
    for (size_t k = 0; k < solid.cell_axes.size(); k++) {
      const int64_t v = witness.multipliers[next++];
      axis = Add(axis, Scale(solid.cell_axes[k], v));
      axis_weight += std::abs(v) * solid.cell_bounds[k];
    }
    int64_t scalar = 0;
    Int3 vector = {0, 0, 0};
    for (size_t k = 0; k < solid.cell_reflections.size(); k++) {
      const auto &[m0, m1, m2, m3] = solid.cell_reflections[k];
      const int64_t v = witness.multipliers[next++];
      scalar += v * m0;
      vector = Add(vector, Scale({m1, m2, m3}, v));
      reflection_weight += std::abs(v) * solid.ReflectionBound(k);
    }
    reflection_t = Dot(n, vector);
    reflection_u = Add(Scale(n, scalar), Cross(vector, n));

    // With d = flip_root,
    // 2 UNIT^2 sqrt(d) |n| <= slope d |n|^2 + UNIT^4 / slope, for any slope.
    static constexpr int64_t UNIT2 = (int64_t)UNIT * UNIT;
    const int64_t slope = SlopeValue(witness.slope, solid.flip_root);
    root = slope * solid.flip_root * Dot(n, n) +
      UNIT2 * (UNIT2 / slope + 1);
  }

  int128 Value(int64_t t, const Int3 &u) const {
    static constexpr int64_t UNIT2 = (int64_t)UNIT * UNIT;
    const int128 axes =
      (int128)UNIT2 * (Dot(axis, u) - axis_weight * std::abs(t));
    const int128 reflections =
      (int128)UNIT * ((int128)t * reflection_t + Dot(u, reflection_u));
    return 2 * UNIT * (axes + reflections) -
      (int128)std::abs(t) * reflection_weight * root;
  }

 private:
  Int3 axis = {0, 0, 0};
  int64_t axis_weight = 0;
  int64_t reflection_t = 0;
  Int3 reflection_u = {0, 0, 0};
  int64_t reflection_weight = 0;
  int64_t root = 0;
};
}  // namespace

enum class Verdict { NO, YES, UNDECIDED };

// All directions of the witness for the view n.
template<class Number, class Coordinate>
static Form<Number, Coordinate> MakeForm(
    const std::vector<std::array<Coordinate, 3>> &vertices,
    const Witness &witness, const Int3 &n) {
  Form<Number, Coordinate> form;
  for (const Contact &contact : witness.contacts) {
    form.AddContact(vertices, n, contact);
  }
  form.AddContact(vertices, n, {.vertex = witness.balance,
                                .c = witness.BalanceVector()});
  return form;
}

static bool ExcludesSmall(const Solid &solid,
                          const std::vector<Int3> &vertices, const Box &box,
                          const Witness &witness) {
  for (const auto &[p, q] : ViewCorners(solid, box)) {
    const Int3 n = {UNIT, p, q};
    const Form form = MakeForm<int128>(vertices, witness, n);
    for (int i = 0; i < 3; i++) {
      if (i != box.chart - 1 && form.SquareCoefficient(i) > 0) return false;
    }

    const CellTerms cell(solid, witness, n);
    for (int r = 0; r < NUM_ROTATION_CORNERS; r++) {
      const std::array<int, 4> quat = RotationCorner(box, r);
      const int64_t t = quat[0];
      const Int3 u = {quat[1], quat[2], quat[3]};
      const int128 value =
        2 * UNIT * (form.Value(t, u) - Dot(u, u)) +
        solid.multiplier_unit * cell.Value(t, u);
      if (value < 0) return false;
    }
  }
  return true;
}

// The rounded vertices are those of a smaller copy of the solid, with errors
// of at most 1/2 for each coordinate. For a direction d this changes the inner
// side of f by at most sqrt(3)/2 |Q|^2 |d|_1, and the outer side by at most
// 1/2 |Q|^2 |d|_1; together less than 2 |Q|^2 |d|_1. The unit of the
// multipliers also has an error of at most 1/2.
static Verdict ExcludesRounded(const Solid &solid,
                               const std::vector<Int3> &vertices,
                               const Box &box, const Witness &witness) {
  Verdict verdict = Verdict::YES;
  for (const auto &[p, q] : ViewCorners(solid, box)) {
    const Int3 n = {UNIT, p, q};
    const Form form = MakeForm<int128>(vertices, witness, n);
    int128 error = 0;
    auto AddError = [&](const Int3 &c) {
      for (int64_t x : Cross(n, c)) error += 2 * std::abs(x);
    };
    for (const Contact &contact : witness.contacts) AddError(contact.c);
    AddError(witness.BalanceVector());

    for (int i = 0; i < 3; i++) {
      if (i == box.chart - 1) continue;
      const int128 square = form.SquareCoefficient(i);
      if (square > error) return Verdict::NO;
      if (square > -error) verdict = Verdict::UNDECIDED;
    }
    const CellTerms cell(solid, witness, n);
    for (int r = 0; r < NUM_ROTATION_CORNERS; r++) {
      const std::array<int, 4> quat = RotationCorner(box, r);
      const int64_t t = quat[0];
      const Int3 u = {quat[1], quat[2], quat[3]};
      const int128 terms = cell.Value(t, u);
      const int128 value =
        2 * UNIT * form.Value(t, u) + solid.multiplier_unit * terms;
      const int128 value_error = 2 * UNIT * error * (t * t + Dot(u, u)) +
        (terms < 0 ? -terms : terms);
      if (value < -value_error) return Verdict::NO;
      // The true solid is larger, so for it |u|^2 is even less.
      if (value < value_error + 2 * UNIT * Dot(u, u)) {
        verdict = Verdict::UNDECIDED;
      }
    }
  }
  return verdict;
}

static BigInt ToBig(int128 x) {
  static constexpr int64_t HALF = int64_t{1} << 62;
  return BigInt((int64_t)(x / HALF)) * BigInt(HALF) +
    BigInt((int64_t)(x % HALF));
}

static bool ExcludesLarge(const Solid &solid,
                          const std::vector<BigInt3> &vertices, const Box &box,
                          const Witness &witness) {
  for (const auto &[p, q] : ViewCorners(solid, box)) {
    const Int3 n = {UNIT, p, q};
    const Form form = MakeForm<BigInt>(vertices, witness, n);
    for (int i = 0; i < 3; i++) {
      if (i != box.chart - 1 && form.SquareCoefficient(i) > 0) return false;
    }
    const CellTerms cell(solid, witness, n);
    for (int r = 0; r < NUM_ROTATION_CORNERS; r++) {
      const std::array<int, 4> quat = RotationCorner(box, r);
      const int64_t t = quat[0];
      const Int3 u = {quat[1], quat[2], quat[3]};
      const BigInt value =
        (form.Value(t, u) - BigInt(Dot(u, u))) * int64_t{2 * UNIT} +
        solid.exact_multiplier_unit * ToBig(cell.Value(t, u));
      if (value < 0) return false;
    }
  }
  return true;
}

bool Excludes(const Solid &solid, const Box &box, const Witness &witness) {
  CheckRanges(solid, witness);
  auto List = [&](int k) -> const std::vector<Int3> & {
    return k == 0 ? solid.vertices : solid.other_lists[k - 1];
  };
  const int num_lists = 1 + (int)solid.other_lists.size();
  if (solid.exact_lists.empty()) {
    for (int k = 0; k < num_lists; k++) {
      if (!ExcludesSmall(solid, List(k), box, witness)) return false;
    }
    return true;
  }

  std::vector<int> undecided;
  for (int k = 0; k < num_lists; k++) {
    switch (ExcludesRounded(solid, List(k), box, witness)) {
    case Verdict::NO: return false;
    case Verdict::YES: break;
    case Verdict::UNDECIDED: undecided.push_back(k); break;
    }
  }
  for (int k : undecided) {
    if (!ExcludesLarge(solid, solid.exact_lists[k], box, witness)) return false;
  }
  return true;
}
