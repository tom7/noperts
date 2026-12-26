// The number field of the snub dodecahedron, with exact arithmetic.

#ifndef _COMPACT_SNUB_FIELD_H
#define _COMPACT_SNUB_FIELD_H

#include <array>
#include <cstdint>

#include "bignum/big-overloads.h"
#include "bignum/big.h"

constexpr int DEGREE = 6;

// The field Q(s, x), where s = sqrt(5), and x is the real number with
// x^3 + 2 x^2 = phi^2 for the golden ratio phi = (1 + s) / 2; it is about
// 0.943. The basis is 1, s, x, s x, x^2, s x^2.
struct Number {
  std::array<BigRat, DEGREE> c;

  bool operator==(const Number &other) const {
    for (int i = 0; i < DEGREE; i++) {
      if (c[i] != other.c[i]) return false;
    }
    return true;
  }
};

using Point = std::array<Number, 3>;

Number operator+(const Number &a, const Number &b);
Number operator-(const Number &a, const Number &b);
Number operator*(const Number &a, const Number &b);

// The number (a + b s) / denominator.
Number Root5(int64_t a, int64_t b, int64_t denominator = 1);

Number Dot(const Point &a, const Point &b);
Point Minus(const Point &a, const Point &b);
Point Cross(const Point &a, const Point &b);

// Wikipedia's first vertex of the snub dodecahedron. The others are its images
// under the rotations of the icosahedron.
Point SnubPoint();

#endif
