// The test of a leaf, with integers only. The search accepts nothing that
// doesn't pass this test; everything before it is a heuristic.
//
// A witness gives an integer vector c_s to some inner vertices s, with sum 0.
// For a view n and a quaternion Q = (t, u), N(Q) = |Q|^2 R(Q), let
//
//   f(n, Q) = sum_s (n x c_s).(N(Q) s) - |Q|^2 sum_s max_j (n x c_s).v_j.
//
// If f(n, Q) >= |u|^2, the pose isn't a passage: in the sum of the directions
// n x c_s the inner solid reaches farther than the outer one. If this holds
// at the corners of the box, and f - |u|^2 is concave in each coordinate, it
// holds in the whole box. It is concave in the view and in t; for u the
// squares must have coefficients that aren't positive, which is tested too.
// In chart i + 1 the coordinate u[i] is constant, so there is no condition for
// its square. (There can't be one: at the half-turn around that axis f is
// this coefficient, and it has to be positive.)
//
// If the coordinates are large (Solid::exact_vertices), the rounded ones are
// tried first, with a bound for the error. Only if that doesn't decide it, the
// test is done with big integers.
//
// If there are several lists of vertices, this is tested for each of them, with
// the same witness.
//
// In a symmetric solid, nonnegative multiples of the inequalities of the cell
// can be added to f, because only the poses in the cell matter. (A multiplier
// stands for Solid::multiplier_unit units.)

#ifndef _COMPACT_EXACT_TEST_H
#define _COMPACT_EXACT_TEST_H

#include "box.h"
#include "certificate.h"
#include "solid.h"

// True if the witness excludes all poses of the box.
bool Excludes(const Solid &solid, const Box &box, const Witness &witness);

// The number that belongs to a slope (0 to 15), about UNIT^2 / (sqrt(d) |n|)
// for a view with integer coordinates over UNIT, where d = flip_root. Any value
// is correct.
inline constexpr int64_t SlopeValue(int slope, int flip_root) {
  const int64_t value = 6656 + 320 * slope;
  return flip_root == 1 ? value / 2 * 3 : value;
}

#endif
