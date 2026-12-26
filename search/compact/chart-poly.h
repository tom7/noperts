// Polynomials in the five coordinates of a chart, with rational coefficients,
// and their Bernstein coefficients on a box. If those aren't negative, the
// polynomial isn't negative in the box.

#ifndef _COMPACT_CHART_POLY_H
#define _COMPACT_CHART_POLY_H

#include <array>
#include <cstddef>
#include <map>
#include <vector>

#include "bignum/big.h"
#include "vec3.h"

inline constexpr int NUM_VARIABLES = 5;

using Exponents = std::array<int, NUM_VARIABLES>;

struct Poly {
  // No coefficient is 0.
  std::map<Exponents, BigRat> terms;

  Poly() {}
  explicit Poly(const BigRat &constant);
  explicit Poly(int64_t constant) : Poly(BigRat(constant)) {}
  static Poly Variable(int i);

  double Eval(const std::array<double, NUM_VARIABLES> &x) const;
};

Poly operator+(const Poly &a, const Poly &b);
Poly operator-(const Poly &a, const Poly &b);
Poly operator*(const Poly &a, const Poly &b);

// Dot, Cross, Scale and Add in vec3.h work for these.
using PolyVec = Vec<Poly>;
PolyVec ToPoly(const Int3 &v);
PolyVec operator-(const PolyVec &a, const PolyVec &b);

struct ChartBox {
  std::array<double, NUM_VARIABLES> lo = {0, 0, 0, 0, 0};
  std::array<double, NUM_VARIABLES> hi = {0, 0, 0, 0, 0};

  double Width(int axis) const { return hi[axis] - lo[axis]; }
  // The lower and the upper half.
  std::pair<ChartBox, ChartBox> Halves(int axis) const;

  auto operator<=>(const ChartBox &other) const = default;
};

// degree[i] = max(degree[i], degree of p in the variable i).
void RaiseDegree(const Poly &p, Exponents *degree);
// How many Bernstein coefficients there are.
size_t NumCoefficients(const Exponents &degree);
// The coefficient `index` belongs to these exponents (the first variable is
// the fastest).
Exponents CoefficientExponents(const Exponents &degree, size_t index);

// The coefficients of p on the box. In a variable whose range begins at 0,
// those with exponent i are divided by (width)^i. This doesn't change signs,
// and it keeps the low orders from being tiny on small boxes.
void Bernstein(const Poly &p, const Exponents &degree, const ChartBox &box,
               std::vector<double> *out);
// The box has to consist of dyadic rationals; its doubles are exact.
std::vector<BigRat> BernsteinExact(const Poly &p, const Exponents &degree,
                                   const ChartBox &box);

#endif
