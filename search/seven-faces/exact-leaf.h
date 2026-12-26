// The exact test of a leaf, with integers only. It is the same as in
// proof/CompactSevenFaces/Check.lean; everything before it is a heuristic.
//
// On a box, write each parameter as (c + (c + 1) y) / (2^k (1 + y)) with
// y >= 0. An inequality times the powers of 2^k (1 + y) is a polynomial in y,
// and its coefficients are positive multiples of the Bernstein coefficients on
// the box. They are the digits of its value where the y are large powers of 2.

#ifndef _SEVEN_FACES_EXACT_LEAF_H
#define _SEVEN_FACES_EXACT_LEAF_H

#include <array>
#include <cstdint>

#include "chart.h"

// A constant, and the slopes for the parameters.
inline constexpr int NUM_LINEAR = 1 + NUM_PARAMETERS;

// The witness of a leaf: number j is a[j][0] + sum_i a[j][i + 1] t_i, where t_i
// goes from -1 to 1 in the box.
struct Leaf {
  int kind = 0;
  // The binary digits, with sign, of the constants and of the slopes.
  int constant_digits = 0, slope_digits = 0;
  std::array<std::array<int64_t, NUM_LINEAR>, NUM_WITNESS> a = {};
};

// Sets the smallest possible numbers of digits.
void SetDigits(Leaf *leaf);

// True if all the inequalities are strict on the closed box.
bool LeafIsCorrect(const Chart &chart, const Box &box, const Leaf &leaf);

#endif
