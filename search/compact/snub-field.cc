#include "snub-field.h"

#include <array>
#include <cstdint>

#include "bignum/big.h"

Number operator+(const Number &a, const Number &b) {
  Number sum;
  for (int i = 0; i < DEGREE; i++) sum.c[i] = a.c[i] + b.c[i];
  return sum;
}

Number operator-(const Number &a, const Number &b) {
  Number difference;
  for (int i = 0; i < DEGREE; i++) difference.c[i] = a.c[i] - b.c[i];
  return difference;
}

Number operator*(const Number &a, const Number &b) {
  // The coefficients of s^i x^j.
  std::array<std::array<BigRat, 5>, 4> product;
  for (int i = 0; i < DEGREE; i++) {
    for (int j = 0; j < DEGREE; j++) {
      BigRat &entry = product[i % 2 + j % 2][i / 2 + j / 2];
      entry = entry + a.c[i] * b.c[j];
    }
  }

  // x^3 = (3 + s) / 2 - 2 x^2.
  for (int j = 4; j >= 3; j--) {
    for (int i = 0; i < 3; i++) {
      const BigRat top = product[i][j];
      product[i][j - 1] = product[i][j - 1] - BigRat(2) * top;
      product[i][j - 3] = product[i][j - 3] + BigRat(3, 2) * top;
      product[i + 1][j - 3] = product[i + 1][j - 3] + BigRat(1, 2) * top;
    }
  }

  // s^2 = 5.
  Number result;
  for (int j = 0; j < 3; j++) {
    for (int i = 3; i >= 2; i--) {
      product[i - 2][j] = product[i - 2][j] + BigRat(5) * product[i][j];
    }
    result.c[2 * j] = product[0][j];
    result.c[2 * j + 1] = product[1][j];
  }
  return result;
}

Number Root5(int64_t a, int64_t b, int64_t denominator) {
  Number result;
  result.c[0] = BigRat(a, denominator);
  result.c[1] = BigRat(b, denominator);
  return result;
}

Number Dot(const Point &a, const Point &b) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

Point Minus(const Point &a, const Point &b) {
  return {a[0] - b[0], a[1] - b[1], a[2] - b[2]};
}

Point Cross(const Point &a, const Point &b) {
  return {a[1] * b[2] - a[2] * b[1],
          a[2] * b[0] - a[0] * b[2],
          a[0] * b[1] - a[1] * b[0]};
}

Point SnubPoint() {
  const Number phi = Root5(1, 1, 2);
  Number x;
  x.c[2] = BigRat(1);
  const Number two = Root5(2, 0), zero = Root5(0, 0);
  return {phi * phi - phi * phi * x,
          zero - phi * phi * phi + phi * x + two * phi * x * x,
          x};
}
