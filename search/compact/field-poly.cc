#include "field-poly.h"

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdlib>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "chart-poly.h"

void Field::Check() const {
  const int degree = Degree();
  CHECK(degree > 0) << "There is no field.";
  double difference = std::pow(theta, degree);
  for (int i = 0; i < degree; i++) {
    difference -= rule[i].ToDouble() * std::pow(theta, i);
  }
  CHECK(std::abs(difference) < 1e-9) << "theta isn't a root.";

  // The weights, by Gaussian elimination.
  CHECK(corners.size() == degree) << "Wrong number of corners.";
  std::vector<std::vector<double>> rows;
  for (int i = 0; i < degree; i++) {
    std::vector<double> row;
    for (const std::vector<BigRat> &corner : corners) {
      CHECK(corner.size() == degree && corner[0] == BigRat(1)) << "Bad corner.";
      row.push_back(corner[i].ToDouble());
    }
    row.push_back(std::pow(theta, i));
    rows.push_back(row);
  }
  for (int c = 0; c < degree; c++) {
    int pivot = c;
    for (int r = c; r < degree; r++) {
      if (std::abs(rows[r][c]) > std::abs(rows[pivot][c])) pivot = r;
    }
    std::swap(rows[c], rows[pivot]);
    CHECK(std::abs(rows[c][c]) > 1e-12) << "The corners are dependent.";
    for (int r = 0; r < degree; r++) {
      if (r == c) continue;
      const double factor = rows[r][c] / rows[c][c];
      for (int k = c; k <= degree; k++) rows[r][k] -= factor * rows[c][k];
    }
  }
  for (int c = 0; c < degree; c++) {
    CHECK(rows[c][degree] / rows[c][c] > 1e-3) << "theta isn't inside of the "
      "corners.";
  }
}

FieldPoly::FieldPoly(const BigRat &constant) {
  if (!BigRat::IsZero(constant)) terms[Exponents{}] = {constant};
}

FieldPoly FieldPoly::Variable(int i) {
  FieldPoly p;
  Exponents e = {};
  e[i] = 1;
  p.terms[e] = {BigRat(1)};
  return p;
}

FieldPoly FieldPoly::Theta() {
  FieldPoly p;
  p.terms[Exponents{}] = {BigRat(0), BigRat(1)};
  return p;
}

bool FieldPoly::IsRationalMonomial() const {
  return terms.size() == 1 && terms.begin()->second.size() == 1;
}

bool FieldPoly::IsRational() const {
  return IsZero() || (IsRationalMonomial() &&
                      terms.begin()->first == Exponents{});
}

static void DropZeros(FieldNumber *x) {
  while (!x->empty() && BigRat::IsZero(x->back())) x->pop_back();
}

// p += factor * x, for the term with the exponents e.
static void AddTerm(const Exponents &e, const FieldNumber &x,
                    const BigRat &factor, FieldPoly *p) {
  FieldNumber &sum = p->terms[e];
  if (sum.size() < x.size()) sum.resize(x.size());
  for (size_t i = 0; i < x.size(); i++) sum[i] = sum[i] + factor * x[i];
  DropZeros(&sum);
  if (sum.empty()) p->terms.erase(e);
}

FieldPoly operator+(const FieldPoly &a, const FieldPoly &b) {
  FieldPoly sum = a;
  for (const auto &[e, x] : b.terms) AddTerm(e, x, BigRat(1), &sum);
  return sum;
}

FieldPoly operator-(const FieldPoly &a, const FieldPoly &b) {
  FieldPoly difference = a;
  for (const auto &[e, x] : b.terms) AddTerm(e, x, BigRat(-1), &difference);
  return difference;
}

FieldPoly operator*(const FieldPoly &a, const FieldPoly &b) {
  FieldPoly product;
  for (const auto &[e, x] : a.terms) {
    for (const auto &[f, y] : b.terms) {
      Exponents g = {};
      for (int i = 0; i < NUM_VARIABLES; i++) g[i] = e[i] + f[i];
      FieldNumber z(x.size() + y.size() - 1);
      for (size_t i = 0; i < x.size(); i++) {
        for (size_t j = 0; j < y.size(); j++) z[i + j] = z[i + j] + x[i] * y[j];
      }
      AddTerm(g, z, BigRat(1), &product);
    }
  }
  return product;
}

FieldPolyVec operator-(const FieldPolyVec &a, const FieldPolyVec &b) {
  return {a[0] - b[0], a[1] - b[1], a[2] - b[2]};
}

FieldPoly Reduce(const Field &field, const FieldPoly &p) {
  const int degree = field.Degree();
  FieldPoly reduced;
  for (const auto &[e, coefficient] : p.terms) {
    FieldNumber x = coefficient;
    while (x.size() > degree) {
      const BigRat top = x.back();
      x.pop_back();
      for (int i = 0; i < degree; i++) {
        BigRat &sum = x[x.size() - degree + i];
        sum = sum + top * field.rule[i];
      }
    }
    AddTerm(e, x, BigRat(1), &reduced);
  }
  return reduced;
}

FieldPoly DivideByMonomial(const FieldPoly &p, const FieldPoly &m) {
  CHECK(m.IsRationalMonomial()) << "Can only divide by monomials.";
  const auto &[divisor, coefficient] = *m.terms.begin();
  const BigRat factor = BigRat(1) / coefficient[0];
  FieldPoly quotient;
  for (const auto &[e, x] : p.terms) {
    Exponents g = {};
    for (int i = 0; i < NUM_VARIABLES; i++) {
      g[i] = e[i] - divisor[i];
      CHECK(g[i] >= 0) << "The quotient isn't a polynomial.";
    }
    AddTerm(g, x, factor, &quotient);
  }
  return quotient;
}

CornerPoly AtCorners(const Field &field, const FieldPoly &p) {
  CornerPoly values(field.corners.size());
  const FieldPoly reduced = Reduce(field, p);
  for (const auto &[e, x] : reduced.terms) {
    for (size_t k = 0; k < field.corners.size(); k++) {
      BigRat sum;
      for (size_t i = 0; i < x.size(); i++) {
        sum = sum + field.corners[k][i] * x[i];
      }
      if (!BigRat::IsZero(sum)) values[k].terms[e] = sum;
    }
  }
  return values;
}

std::vector<Poly> Parts(const Field &field, const FieldPoly &p) {
  std::vector<Poly> parts(field.Degree());
  const FieldPoly reduced = Reduce(field, p);
  for (const auto &[e, x] : reduced.terms) {
    for (size_t k = 0; k < x.size(); k++) {
      if (!BigRat::IsZero(x[k])) parts[k].terms[e] = x[k];
    }
  }
  return parts;
}

Poly AtTheta(const Field &field, const FieldPoly &p) {
  Poly value;
  for (const auto &[e, x] : p.terms) {
    double sum = 0.0;
    for (size_t i = 0; i < x.size(); i++) {
      sum += x[i].ToDouble() * std::pow(field.theta, i);
    }
    if (sum != 0.0) value.terms[e] = BigRat::FromDouble(sum);
  }
  return value;
}

BigInt CommonDenominator(const FieldPoly &p) {
  BigInt denominator(1);
  for (const auto &[e, x] : p.terms) {
    for (const BigRat &a : x) {
      denominator = BigInt::LCM(denominator, a.Denominator());
    }
  }
  return denominator;
}

void RaiseDegree(const FieldPoly &p, Exponents *degree) {
  for (const auto &[e, x] : p.terms) {
    for (int i = 0; i < NUM_VARIABLES; i++) {
      (*degree)[i] = std::max((*degree)[i], e[i]);
    }
  }
}

bool IsNonnegative(const CornerPoly &p, const ChartBox &box) {
  Exponents degree = {};
  for (const Poly &value : p) RaiseDegree(value, &degree);
  for (const Poly &value : p) {
    for (const BigRat &x : BernsteinExact(value, degree, box)) {
      if (BigRat::Sign(x) < 0) return false;
    }
  }
  return true;
}

bool IsPositive(const CornerPoly &p, const ChartBox &box) {
  Exponents degree = {};
  for (const Poly &value : p) RaiseDegree(value, &degree);
  for (const Poly &value : p) {
    const std::vector<BigRat> coefficients =
      BernsteinExact(value, degree, box);
    for (size_t index = 0; index < coefficients.size(); index++) {
      const int sign = BigRat::Sign(coefficients[index]);
      const bool highest =
        CoefficientExponents(degree, index)[0] == degree[0];
      if (sign < 0 || (highest && sign == 0)) return false;
    }
  }
  return true;
}
