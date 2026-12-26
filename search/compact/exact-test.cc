#include "exact-test.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <limits>

#include "base/logging.h"
#include "box.h"
#include "certificate.h"
#include "solid.h"
#include "vec3.h"

using int128 = __int128;

// The sizes of the numbers, for 64 vertices with coordinates up to 2^20:
//   n                  2^14
//   c_s                2^15, and 2^21 for the one that is minus the sum
//   n x c_s            2^30                           2^36
//   (n x c_s).v        2^52                           2^58
//   sums over s        2^64  (so these need int128)
//   |Q|^2 sum          2^94, with all terms of f less than 2^97
//   times 2 UNIT       2^112
// There are at most 16 multipliers, up to 2^15. What they add is less than
// 2^87 for the unit 1, so less than 2^107 for units up to 2^20.
static constexpr int64_t MAX_CONTACT = 1 << 15;
static constexpr int64_t MAX_MULTIPLIER = 1 << 15;

static void CheckRanges(const Solid &solid, const Witness &witness) {
  CHECK(solid.NumVertices() <= MAX_VERTICES);
  CHECK(solid.inflate >= 0 && solid.inflate <= MAX_COORDINATE);
  CHECK(solid.multiplier_unit > 0 &&
        solid.multiplier_unit <= MAX_COORDINATE);
  CHECK(solid.NumMultipliers() <= 16);
  for (const Int3 &v : solid.vertices) {
    for (int64_t x : v) CHECK(std::abs(x) <= MAX_COORDINATE);
  }

  CHECK(witness.contacts.size() < (size_t)MAX_VERTICES);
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
// d_s = n x c_s, and `outer` is the sum of the maxima.
struct Form {
  std::array<std::array<int128, 3>, 3> w = {};
  int128 outer = 0;

  void AddContact(const Solid &solid, const Int3 &n, const Contact &contact) {
    const Int3 d = Cross(n, contact.c);
    int64_t support = std::numeric_limits<int64_t>::min();
    for (const Int3 &v : solid.vertices) support = std::max(support, Dot(d, v));
    support +=
      solid.inflate * (std::abs(d[0]) + std::abs(d[1]) + std::abs(d[2]));
    outer += support;
    const Int3 &inner = solid.vertices[contact.vertex];
    for (int i = 0; i < 3; i++) {
      for (int j = 0; j < 3; j++) w[i][j] += d[i] * inner[j];
    }
  }

  int128 Trace() const { return w[0][0] + w[1][1] + w[2][2]; }

  // The coefficient of u[i]^2.
  int128 SquareCoefficient(int i) const {
    return 2 * w[i][i] - Trace() - outer;
  }

  int128 Value(int64_t t, const Int3 &u) const {
    const int64_t uu = Dot(u, u);
    int128 value = (t * t - uu) * Trace() - (t * t + uu) * outer;
    for (int i = 0; i < 3; i++) {
      for (int j = 0; j < 3; j++) value += 2 * (u[i] * u[j]) * w[i][j];
    }
    value += 2 * t * ((w[2][1] - w[1][2]) * u[0] +
                      (w[0][2] - w[2][0]) * u[1] +
                      (w[1][0] - w[0][1]) * u[2]);
    return value;
  }
};

// What the multipliers add for one view, times 2 UNIT.
class CellTerms {
 public:
  CellTerms(const Solid &solid, const Witness &witness, const Int3 &n) {
    if (witness.multipliers.empty()) return;

    size_t next = 0;
    for (const Int3 &a : solid.cell_axes) {
      const int64_t v = witness.multipliers[next++];
      axis = Add(axis, Scale(a, v));
      axis_weight += std::abs(v);
    }
    int64_t scalar = 0;
    Int3 vector = {0, 0, 0};
    for (const auto &[m0, m1, m2, m3] : solid.cell_reflections) {
      const int64_t v = witness.multipliers[next++];
      scalar += v * m0;
      vector = Add(vector, Scale({m1, m2, m3}, v));
      reflection_weight += std::abs(v);
    }
    reflection_t = Dot(n, vector);
    reflection_u = Add(Scale(n, scalar), Cross(vector, n));

    // 2 UNIT^2 sqrt(2) |n| <= slope 2 |n|^2 + UNIT^4 / slope, for any slope.
    static constexpr int64_t UNIT2 = (int64_t)UNIT * UNIT;
    const int64_t slope = SlopeValue(witness.slope);
    root = slope * 2 * Dot(n, n) + UNIT2 * (UNIT2 / slope + 1);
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

bool Excludes(const Solid &solid, const Box &box, const Witness &witness) {
  CheckRanges(solid, witness);
  const Contact balance = {.vertex = witness.balance,
                           .c = witness.BalanceVector()};

  for (const auto &[p, q] : ViewCorners(solid, box)) {
    const Int3 n = {UNIT, p, q};
    Form form;
    for (const Contact &contact : witness.contacts) {
      form.AddContact(solid, n, contact);
    }
    form.AddContact(solid, n, balance);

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
