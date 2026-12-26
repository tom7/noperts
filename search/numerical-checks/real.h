// Real numbers with 320 binary digits after the point (96 decimal ones), and
// vectors of them. The results are rounded, without error bounds; this is
// only for numerical checks.

#ifndef _NUMERICAL_CHECKS_REAL_H
#define _NUMERICAL_CHECKS_REAL_H

#include <array>
#include <cmath>
#include <compare>
#include <cstdint>
#include <cstdlib>
#include <string_view>
#include <utility>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"

struct Real {
  static constexpr int BITS = 320;
  // The number times 2^BITS.
  BigInt scaled;

  Real() : scaled(0) {}
  Real(int64_t x) : scaled(BigInt::LeftShift(BigInt(x), BITS)) {}

  static Real FromScaled(BigInt x) {
    Real r;
    r.scaled = std::move(x);
    return r;
  }

  static Real FromRat(const BigRat &q) {
    const auto &[numerator, denominator] = q.Parts();
    return FromScaled(BigInt::DivFloor(
        BigInt::LeftShift(numerator, BITS), denominator));
  }

  static Real FromDecimal(std::string_view s) {
    // BigRat::FromDecimal doesn't negate the digits after the point.
    const bool negative = s.starts_with("-");
    if (negative) s.remove_prefix(1);
    const Real r = FromRat(BigRat::FromDecimal(s));
    return negative ? FromScaled(BigInt::Negate(r.scaled)) : r;
  }

  double ToDouble() const { return std::ldexp(scaled.ToDouble(), -BITS); }
};

inline Real operator+(const Real &a, const Real &b) {
  return Real::FromScaled(a.scaled + b.scaled);
}

inline Real operator-(const Real &a, const Real &b) {
  return Real::FromScaled(a.scaled - b.scaled);
}

inline Real operator-(const Real &a) {
  return Real::FromScaled(BigInt::Negate(a.scaled));
}

inline Real operator*(const Real &a, const Real &b) {
  return Real::FromScaled(BigInt::DivFloor(
      a.scaled * b.scaled, BigInt::LeftShift(BigInt(1), Real::BITS)));
}

inline Real operator/(const Real &a, const Real &b) {
  CHECK(b.scaled != 0) << "Division by zero.";
  return Real::FromScaled(BigInt::DivFloor(
      BigInt::LeftShift(a.scaled, Real::BITS), b.scaled));
}

inline bool operator==(const Real &a, const Real &b) {
  return a.scaled == b.scaled;
}

inline std::strong_ordering operator<=>(const Real &a, const Real &b) {
  return BigInt::Compare(a.scaled, b.scaled) <=> 0;
}

inline Real Abs(const Real &a) {
  return Real::FromScaled(BigInt::Abs(a.scaled));
}

inline Real PowerOf10(int exponent) {
  const Real power =
    Real::FromRat(BigRat(BigInt::Pow(BigInt(10), std::abs(exponent))));
  return exponent < 0 ? Real(1) / power : power;
}

inline Real Sqrt(const Real &a) {
  CHECK(a >= 0) << "Root of a negative number: " << a.ToDouble();
  return Real::FromScaled(
      BigInt::Sqrt(BigInt::LeftShift(a.scaled, Real::BITS)));
}

// The real cube root, by Newton's method.
inline Real Cbrt(const Real &a) {
  if (a < 0) return -Cbrt(-a);
  if (a == 0) return 0;
  Real root = Real::FromRat(BigRat::FromDouble(std::cbrt(a.ToDouble())));
  for (int i = 0; i < 8; i++) {
    root = root - (root * root * root - a) / (Real(3) * root * root);
  }
  return root;
}

// The cosine and the sine, for an angle that isn't large.
inline std::pair<Real, Real> CosSin(const Real &angle) {
  CHECK(Abs(angle) < 10);
  Real cosine = 0, sine = 0, term = 1;
  for (int k = 0; term != 0; k++) {
    Real &sum = k % 2 == 0 ? cosine : sine;
    sum = k % 4 < 2 ? sum + term : sum - term;
    term = term * angle / (k + 1);
    // Rounding down can't reach 0 from below.
    if (term.scaled == -1) break;
  }
  return {cosine, sine};
}

using RealVec = std::array<Real, 3>;

inline RealVec operator+(const RealVec &a, const RealVec &b) {
  return {a[0] + b[0], a[1] + b[1], a[2] + b[2]};
}

inline RealVec operator-(const RealVec &a, const RealVec &b) {
  return {a[0] - b[0], a[1] - b[1], a[2] - b[2]};
}

inline RealVec operator*(const Real &f, const RealVec &a) {
  return {f * a[0], f * a[1], f * a[2]};
}

inline Real Dot(const RealVec &a, const RealVec &b) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

inline RealVec Cross(const RealVec &a, const RealVec &b) {
  return {a[1] * b[2] - a[2] * b[1],
          a[2] * b[0] - a[0] * b[2],
          a[0] * b[1] - a[1] * b[0]};
}

inline Real Norm(const RealVec &a) { return Sqrt(Dot(a, a)); }

inline RealVec Unit(const RealVec &a) { return (Real(1) / Norm(a)) * a; }

#endif
