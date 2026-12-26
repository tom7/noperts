// Small dense linear systems.

#ifndef _SEVEN_FACES_LINEAR_H
#define _SEVEN_FACES_LINEAR_H

#include <array>
#include <cmath>

template <int N>
using Vector = std::array<double, N>;
// Only the lower triangle is used.
template <int N>
using SymmetricMatrix = std::array<std::array<double, N>, N>;

// Solves a x = b with the Cholesky decomposition; x replaces b. Returns false
// if the matrix is not positive definite.
template <int N>
bool SolveInPlace(SymmetricMatrix<N> *a, Vector<N> *b) {
  auto &m = *a;
  auto &x = *b;
  for (int i = 0; i < N; i++) {
    for (int j = 0; j <= i; j++) {
      double sum = m[i][j];
      for (int k = 0; k < j; k++) sum -= m[i][k] * m[j][k];
      if (i == j) {
        if (!(sum > 1e-14)) return false;
        m[i][i] = std::sqrt(sum);
      } else {
        m[i][j] = sum / m[j][j];
      }
    }
  }
  for (int i = 0; i < N; i++) {
    for (int k = 0; k < i; k++) x[i] -= m[i][k] * x[k];
    x[i] /= m[i][i];
  }
  for (int i = N - 1; i >= 0; i--) {
    for (int k = i + 1; k < N; k++) x[i] -= m[k][i] * x[k];
    x[i] /= m[i][i];
  }
  return true;
}

#endif
