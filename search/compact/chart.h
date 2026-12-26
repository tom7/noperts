// A chart: the view and the quaternion as polynomials in x = (s, x1, x2, a, b)
// (see chart-spec.h), and the inequality of a leaf.
//
// A witness gives integer vectors c to some contacts. In a contact (i, j, e)
// the inner vertex i touches the outer vertex j; the direction n x c s^e has to
// have its maximum over the outer vertices at j. For each e the vectors have
// the sum 0. With N the matrix of the quaternion Q (|Q|^2 times a rotation),
//
//   f(x) = sum s^e (n x c).(N v_i - |Q|^2 v_j)
//
// isn't positive if the inner shadow fits, even with contact. So it is enough
// that in the box
//
//   f >= (l0 + l1 r) g + |u|^2,
//
// where g >= 0 is the inequality of the cell for a mirror (if there is one):
// then u = 0 for each fit, and the rotation is the identity.
//
// The support of n x c and f are polynomials whose coefficients are linear in
// c and l. A Chart has these linear forms; a box is closed if there is a
// witness for which all Bernstein coefficients on the box aren't negative.

#ifndef _COMPACT_CHART_H
#define _COMPACT_CHART_H

#include <array>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

#include "chart-poly.h"
#include "chart-spec.h"
#include "solid.h"
#include "vec3.h"

// The names of the variables.
enum ChartVariable { VAR_S = 0, VAR_X1 = 1, VAR_X2 = 2, VAR_A = 3, VAR_B = 4 };

struct ForcePair {
  int inner = 0;
  int outer = 0;
  // The power of s, 0 or 1.
  int power = 0;

  bool operator==(const ForcePair &other) const = default;
};

// The largest power of s for a contact.
inline constexpr int MAX_POWER = 1;

struct Chart {
  std::string name;
  ChartFace face;

  // The vertices, divided by the multiplier unit of the solid. The multipliers
  // here are for these vertices.
  std::vector<Vec<BigRat>> vertices;
  // That unit.
  BigRat unit = BigRat(1);

  // Divided by the view_scale.
  PolyVec view;
  // The quaternion (scalar, rotation).
  int64_t scalar = 1;
  PolyVec rotation;
  // Aren't negative in the cell: g, and r g in region 2.
  std::vector<Poly> multipliers;
  // |u|^2, and its coefficient in the inequality, if f is for these vertices
  // and this view.
  Poly turn;
  BigRat turn_weight = BigRat(1);

  ChartBox root;
  // To compare the sides of a box.
  std::array<double, NUM_VARIABLES> weight = {1, 1, 1, 1, 1};
  // In Lean the ends of the intervals are integers over these.
  std::array<int64_t, NUM_VARIABLES> denominators = {1, 16, 16, 16, 16};

  // What belongs to a pair and its vector c.
  struct Force {
    ForcePair pair;
    // The coefficients of c in f.
    PolyVec value;
    // The coefficients of c in (n x c).(v_j - v_k), for all vertices k.
    std::vector<PolyVec> support;
  };
  std::vector<Force> forces;

  // Of f and the multipliers; of the supports.
  Exponents degree = {}, support_degree = {};
  // The smallest powers that can have a positive coefficient: f vanishes to
  // the second order at s = 0, and to the first order at r = 0.
  Exponents vanishing = {2, 0, 0, 0, 0};

  // The chamber: a polynomial that isn't negative at the views that matter.
  std::vector<Poly> chamber;

  // Whether Lean can halve the box there. This is never so for s: the margins
  // depend little on it.
  bool CanHalve(const ChartBox &box, int axis) const;
};

Chart MakeChart(const Solid &solid, const ChartFamily &family,
                const ChartFace &face);

// The views of the box aren't in the chamber. (They can be in its boundary, if
// the box is followed by another one there.) This is the test of the checker
// in Lean: it returns the inequality that fails, and the variable that leads to
// the next box.
struct OutsideReason {
  int inequality = 0;
  int variable = 0;
};
std::optional<OutsideReason> Outside(const Chart &chart, const ChartBox &box);

#endif
