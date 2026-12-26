// Polynomials in the five coordinates of a chart (chart-poly.h) whose
// coefficients are in a number field Q(theta), for solids whose vertices need
// exact coordinates.
//
// An element of the field is a list of rationals a[0], a[1], ... for the sum of
// a[i] theta^i. To decide its sign, there are rational corners: the point
// (1, theta, theta^2, ...) is a combination of them with positive weights, so
// an element is positive if it is positive at each corner. The search and the
// checker in Lean only use this sufficient condition.

#ifndef _COMPACT_FIELD_POLY_H
#define _COMPACT_FIELD_POLY_H

#include <map>
#include <string>
#include <vector>

#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "chart-poly.h"
#include "vec3.h"

using FieldNumber = std::vector<BigRat>;

struct Field {
  // theta^D is the sum of rule[i] theta^i, where D is the degree.
  FieldNumber rule;
  // D points; the first coordinate is 1.
  std::vector<std::vector<BigRat>> corners;
  double theta = 0.0;

  int Degree() const { return (int)rule.size(); }
  // Aborts if theta isn't a root, or if (1, theta, ...) isn't inside of the
  // corners. In floating point.
  void Check() const;
};

struct FieldPoly {
  // The lists of numbers can have any length; no last element is 0.
  std::map<Exponents, FieldNumber> terms;

  FieldPoly() {}
  explicit FieldPoly(const BigRat &constant);
  explicit FieldPoly(int64_t constant) : FieldPoly(BigRat(constant)) {}
  static FieldPoly Variable(int i);
  static FieldPoly Theta();

  bool IsZero() const { return terms.empty(); }
  // Whether it is a rational number, or that number times a monomial.
  bool IsRational() const;
  bool IsRationalMonomial() const;

  bool operator==(const FieldPoly &other) const = default;
};

FieldPoly operator+(const FieldPoly &a, const FieldPoly &b);
FieldPoly operator-(const FieldPoly &a, const FieldPoly &b);
// Doesn't use the rule for theta.
FieldPoly operator*(const FieldPoly &a, const FieldPoly &b);

using FieldPolyVec = Vec<FieldPoly>;
FieldPolyVec operator-(const FieldPolyVec &a, const FieldPolyVec &b);

// The same polynomial, with coefficients of length D.
FieldPoly Reduce(const Field &field, const FieldPoly &p);
// p / m for a rational monomial. Aborts if this isn't a polynomial.
FieldPoly DivideByMonomial(const FieldPoly &p, const FieldPoly &m);

// The values at the corners, after the reduction. One polynomial for each
// corner.
using CornerPoly = std::vector<Poly>;
CornerPoly AtCorners(const Field &field, const FieldPoly &p);
// The coefficients of 1, theta, theta^2, ...
std::vector<Poly> Parts(const Field &field, const FieldPoly &p);

// With a floating-point approximation for theta.
Poly AtTheta(const Field &field, const FieldPoly &p);

// The least common denominator of all coefficients.
BigInt CommonDenominator(const FieldPoly &p);

// degree[i] = max(degree[i], degree of p in the variable i).
void RaiseDegree(const FieldPoly &p, Exponents *degree);

// The Bernstein coefficients on the box aren't negative.
bool IsNonnegative(const CornerPoly &p, const ChartBox &box);
// So p is positive in the box where x0 > box.lo[0]: also, the coefficients with
// the highest index for x0 are positive.
bool IsPositive(const CornerPoly &p, const ChartBox &box);

#endif
