#include "chart-poly.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"

static constexpr int MAX_DEGREE = 11;

// The binomial coefficients, up to MAX_DEGREE.
static constexpr auto BINOMIAL = []() {
  std::array<std::array<int, MAX_DEGREE + 1>, MAX_DEGREE + 1> c = {};
  for (int i = 0; i <= MAX_DEGREE; i++) {
    c[i][0] = 1;
    for (int j = 1; j <= i; j++) c[i][j] = c[i - 1][j - 1] + c[i - 1][j];
  }
  return c;
}();

Poly::Poly(const BigRat &constant) {
  if (!BigRat::IsZero(constant)) terms[Exponents{}] = constant;
}

Poly Poly::Variable(int i) {
  Poly p;
  Exponents e = {};
  e[i] = 1;
  p.terms[e] = BigRat(1);
  return p;
}

double Poly::Eval(const std::array<double, NUM_VARIABLES> &x) const {
  double sum = 0.0;
  for (const auto &[exponents, coefficient] : terms) {
    double value = coefficient.ToDouble();
    for (int i = 0; i < NUM_VARIABLES; i++) {
      for (int k = 0; k < exponents[i]; k++) value *= x[i];
    }
    sum += value;
  }
  return sum;
}

static void AddTerm(const Exponents &e, const BigRat &coefficient, Poly *p) {
  BigRat &sum = p->terms[e];
  sum = sum + coefficient;
  if (BigRat::IsZero(sum)) p->terms.erase(e);
}

Poly operator+(const Poly &a, const Poly &b) {
  Poly sum = a;
  for (const auto &[e, coefficient] : b.terms) AddTerm(e, coefficient, &sum);
  return sum;
}

Poly operator-(const Poly &a, const Poly &b) {
  Poly difference = a;
  for (const auto &[e, coefficient] : b.terms) {
    AddTerm(e, -coefficient, &difference);
  }
  return difference;
}

Poly operator*(const Poly &a, const Poly &b) {
  Poly product;
  for (const auto &[e, x] : a.terms) {
    for (const auto &[f, y] : b.terms) {
      Exponents g = {};
      for (int i = 0; i < NUM_VARIABLES; i++) g[i] = e[i] + f[i];
      AddTerm(g, x * y, &product);
    }
  }
  return product;
}

PolyVec ToPoly(const Int3 &v) { return {Poly(v[0]), Poly(v[1]), Poly(v[2])}; }

PolyVec operator-(const PolyVec &a, const PolyVec &b) {
  return {a[0] - b[0], a[1] - b[1], a[2] - b[2]};
}

std::pair<ChartBox, ChartBox> ChartBox::Halves(int axis) const {
  std::pair<ChartBox, ChartBox> halves = {*this, *this};
  const double middle = (lo[axis] + hi[axis]) / 2.0;
  halves.first.hi[axis] = middle;
  halves.second.lo[axis] = middle;
  return halves;
}

void RaiseDegree(const Poly &p, Exponents *degree) {
  for (const auto &[e, coefficient] : p.terms) {
    for (int i = 0; i < NUM_VARIABLES; i++) {
      (*degree)[i] = std::max((*degree)[i], e[i]);
      CHECK((*degree)[i] <= MAX_DEGREE);
    }
  }
}

size_t NumCoefficients(const Exponents &degree) {
  size_t num = 1;
  for (int d : degree) num *= d + 1;
  return num;
}

Exponents CoefficientExponents(const Exponents &degree, size_t index) {
  Exponents e = {};
  for (int i = 0; i < NUM_VARIABLES; i++) {
    e[i] = (int)(index % (degree[i] + 1));
    index /= degree[i] + 1;
  }
  return e;
}

static size_t CoefficientIndex(const Exponents &degree, const Exponents &e) {
  size_t index = 0;
  for (int i = NUM_VARIABLES - 1; i >= 0; i--) {
    index = index * (degree[i] + 1) + e[i];
  }
  return index;
}

// For one variable, the matrix that takes the coefficients of the powers to
// the Bernstein coefficients on [low, low + width]: first the substitution
// x = low + width y, then y^k = sum_i C(i, k) / C(d, k) B_i.
static void BernsteinMatrix(
    int degree, double low, double width,
    double (*matrix)[MAX_DEGREE + 1][MAX_DEGREE + 1]) {
  for (int j = 0; j <= degree; j++) {
    double substituted[MAX_DEGREE + 1] = {};
    for (int k = 0; k <= j; k++) {
      substituted[k] =
        BINOMIAL[j][k] * std::pow(low, j - k) * std::pow(width, k);
    }
    for (int i = 0; i <= degree; i++) {
      double sum = 0.0;
      for (int k = 0; k <= i; k++) {
        sum += (double)BINOMIAL[i][k] / BINOMIAL[degree][k] * substituted[k];
      }
      if (low == 0.0) sum /= std::pow(width, i);
      (*matrix)[i][j] = sum;
    }
  }
}

void Bernstein(const Poly &p, const Exponents &degree, const ChartBox &box,
               std::vector<double> *out) {
  out->assign(NumCoefficients(degree), 0.0);
  for (const auto &[e, coefficient] : p.terms) {
    (*out)[CoefficientIndex(degree, e)] = coefficient.ToDouble();
  }

  size_t stride = 1;
  for (int v = 0; v < NUM_VARIABLES; v++) {
    const int d = degree[v];
    if (d > 0) {
      double matrix[MAX_DEGREE + 1][MAX_DEGREE + 1];
      BernsteinMatrix(d, box.lo[v], box.Width(v), &matrix);
      for (size_t block = 0; block < out->size(); block += stride * (d + 1)) {
        for (size_t start = block; start < block + stride; start++) {
          double x[MAX_DEGREE + 1] = {};
          for (int j = 0; j <= d; j++) x[j] = (*out)[start + j * stride];
          for (int i = 0; i <= d; i++) {
            double sum = 0.0;
            for (int j = 0; j <= d; j++) sum += matrix[i][j] * x[j];
            (*out)[start + i * stride] = sum;
          }
        }
      }
    }
    stride *= d + 1;
  }
}

// The same as BernsteinMatrix.
static std::vector<std::vector<BigRat>> BernsteinMatrixExact(
    int degree, const BigRat &low, const BigRat &width) {
  std::vector<BigRat> low_power = {BigRat(1)}, width_power = {BigRat(1)};
  for (int i = 0; i < degree; i++) {
    low_power.push_back(low_power.back() * low);
    width_power.push_back(width_power.back() * width);
  }

  std::vector<std::vector<BigRat>> matrix(degree + 1);
  for (int i = 0; i <= degree; i++) {
    for (int j = 0; j <= degree; j++) {
      BigRat sum;
      for (int k = 0; k <= std::min(i, j); k++) {
        sum = sum + BigRat(BINOMIAL[i][k], BINOMIAL[degree][k]) *
          BINOMIAL[j][k] * low_power[j - k] * width_power[k];
      }
      if (BigRat::IsZero(low)) sum = sum / width_power[i];
      matrix[i].push_back(sum);
    }
  }
  return matrix;
}

std::vector<BigRat> BernsteinExact(const Poly &p, const Exponents &degree,
                                   const ChartBox &box) {
  std::vector<BigRat> out(NumCoefficients(degree));
  for (const auto &[e, coefficient] : p.terms) {
    out[CoefficientIndex(degree, e)] = coefficient;
  }

  size_t stride = 1;
  for (int v = 0; v < NUM_VARIABLES; v++) {
    const int d = degree[v];
    if (d > 0) {
      const BigRat low = BigRat::FromDouble(box.lo[v]);
      const std::vector<std::vector<BigRat>> matrix =
        BernsteinMatrixExact(d, low, BigRat::FromDouble(box.hi[v]) - low);
      for (size_t block = 0; block < out.size(); block += stride * (d + 1)) {
        for (size_t start = block; start < block + stride; start++) {
          std::vector<BigRat> x;
          bool all_zero = true;
          for (int j = 0; j <= d; j++) {
            x.push_back(out[start + j * stride]);
            if (!BigRat::IsZero(x.back())) all_zero = false;
          }
          if (all_zero) continue;
          for (int i = 0; i <= d; i++) {
            BigRat sum;
            for (int j = 0; j <= d; j++) {
              if (BigRat::IsZero(x[j]) || BigRat::IsZero(matrix[i][j])) {
                continue;
              }
              sum = sum + matrix[i][j] * x[j];
            }
            out[start + i * stride] = sum;
          }
        }
      }
    }
    stride *= d + 1;
  }
  return out;
}
