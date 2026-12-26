#include "simplex.h"

#include <algorithm>
#include <cstddef>
#include <span>
#include <vector>

// Entries of a direction below this can't be pivots.
static constexpr double MIN_PIVOT = 1e-9;
// Ratios that are closer than this count as equal.
static constexpr double RATIO_TOLERANCE = 1e-13;

void Simplex::Reset(std::span<const double> rhs) {
  rows = (int)rhs.size();
  // Rounded up, so that the columns are aligned in the same way.
  stride = (rows + 2 + 7) / 8 * 8;
  inverse.assign((size_t)stride * (rows + 1), 0.0);
  direction.assign(stride, 0.0);

  double *values = &inverse[(size_t)stride * rows];
  for (int i = 0; i < rows; i++) {
    double *column = &inverse[(size_t)stride * i];
    column[i] = 1.0;
    column[rows + FEASIBILITY] = -1.0;
    values[i] = rhs[i];
    values[rows + FEASIBILITY] -= rhs[i];
  }
}

// y += f x
static inline void AddMultiple(double f, const double *__restrict x,
                               double *__restrict y, int n) {
  for (int i = 0; i < n; i++) y[i] += f * x[i];
}

bool Simplex::Enter(std::span<const double> column, double cost) {
  double *dir = direction.data();
  std::fill(direction.begin(), direction.end(), 0.0);
  dir[rows + OPTIMALITY] = cost;
  for (int i = 0; i < rows; i++) {
    if (column[i] != 0.0) {
      AddMultiple(column[i], &inverse[(size_t)stride * i], dir, stride);
    }
  }

  // The first basic variable that becomes 0. If several do, take the largest
  // pivot.
  const double *values = &inverse[(size_t)stride * rows];
  int leaving = -1;
  double best_ratio = 0.0;
  for (int i = 0; i < rows; i++) {
    if (dir[i] > MIN_PIVOT) {
      const double ratio = values[i] / dir[i];
      if (leaving < 0 || ratio < best_ratio - RATIO_TOLERANCE ||
          (ratio < best_ratio + RATIO_TOLERANCE && dir[i] > dir[leaving])) {
        leaving = i;
        best_ratio = ratio;
      }
    }
  }
  if (leaving < 0) return false;
  entered_row = leaving;

  const double pivot = dir[leaving];
  dir[leaving] = 0.0;
  for (int i = 0; i <= rows; i++) {
    double *col = &inverse[(size_t)stride * i];
    if (col[leaving] != 0.0) {
      const double f = col[leaving] / pivot;
      AddMultiple(-f, dir, col, stride);
      col[leaving] = f;
    }
  }
  return true;
}
