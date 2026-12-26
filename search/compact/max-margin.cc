#include "max-margin.h"

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <vector>

#include "base/logging.h"

static constexpr int MAX_ITERATIONS = 3000;
// A reduced cost has to be less than this.
static constexpr double MIN_GAIN = -1e-10;
static constexpr double MIN_PIVOT = 1e-9;
static constexpr double RATIO_TOLERANCE = 1e-13;

// An arbitrary number between 1 and 2 for each row.
static double Jitter(int row) {
  uint32_t h = row * uint32_t{2654435761};
  h ^= h >> 13;
  h *= 0x5bd1e995;
  h ^= h >> 15;
  return 1.0 + (h % 10007) / 10007.0;
}

void MaxMargin::Pivot(int row, int column) {
  double *__restrict pivot_row = Row(row);
  const double factor = 1.0 / pivot_row[column];
  for (int j = 0; j < stride; j++) pivot_row[j] *= factor;
  pivot_row[column] = 1.0;
  for (int i = 0; i < rows + 2; i++) {
    if (i == row) continue;
    double *__restrict other = Row(i);
    const double f = other[column];
    if (f == 0.0) continue;
    for (int j = 0; j < stride; j++) other[j] -= f * pivot_row[j];
    other[column] = 0.0;
  }
  basis[row] = column;
}

MaxMargin::Outcome MaxMargin::Run(Objective objective) {
  for (int iteration = 0; iteration < MAX_ITERATIONS; iteration++) {
    const double *costs = Row(rows + objective);
    int entering = -1;
    double least = MIN_GAIN;
    for (int j = 0; j < columns; j++) {
      if (costs[j] < least) {
        least = costs[j];
        entering = j;
      }
    }
    if (entering < 0) return OPTIMAL;

    // The first basic variable that becomes 0. If several do, take the largest
    // pivot.
    int leaving = -1;
    double best_ratio = 1e300, best_pivot = 0.0;
    for (int i = 0; i < rows; i++) {
      const double x = Row(i)[entering];
      if (x <= MIN_PIVOT) continue;
      const double ratio = Row(i)[right_side] / x;
      if (ratio < best_ratio - RATIO_TOLERANCE ||
          (ratio < best_ratio + RATIO_TOLERANCE && x > best_pivot)) {
        best_ratio = ratio;
        leaving = i;
        best_pivot = x;
      }
    }
    if (leaving < 0) return UNBOUNDED;
    Pivot(leaving, entering);
  }
  return GAVE_UP;
}

bool MaxMargin::Solve(const MarginProgram &program, MarginSolution *solution) {
  const int num_z = (int)program.norm.size();
  const int num_inequalities = (int)program.inequalities.size();
  const int num_bounds = num_z - program.num_free;
  const int num_equalities = (int)program.equalities.size();
  CHECK(num_inequalities == (int)program.weights.size());

  // The free dual variables, for equalities and the norm, are differences.
  rows = num_z + 1;
  columns = num_inequalities + num_bounds + 2 * num_equalities + 2;
  right_side = columns + rows;
  stride = (right_side + 1 + 7) / 8 * 8;
  tableau.assign((size_t)(rows + 2) * stride, 0.0);
  basis.assign(rows, 0);

  int column = 0;
  for (int k = 0; k < num_inequalities; k++, column++) {
    const std::vector<double> &row = program.inequalities[k];
    double largest = 0.0;
    for (double x : row) largest = std::max(largest, std::abs(x));
    const double factor = 1.0 / largest;
    Row(0)[column] = program.weights[k] * factor;
    for (int i = 0; i < num_z; i++) Row(1 + i)[column] = row[i] * factor;
  }
  for (int i = program.num_free; i < num_z; i++, column++) {
    Row(1 + i)[column] = 1.0;
  }
  for (const std::vector<double> &row : program.equalities) {
    for (int i = 0; i < num_z; i++) {
      Row(1 + i)[column] = row[i];
      Row(1 + i)[column + 1] = -row[i];
    }
    column += 2;
  }
  const int norm_column = column;
  for (int i = 0; i < num_z; i++) {
    Row(1 + i)[norm_column] = -program.norm[i];
    Row(1 + i)[norm_column + 1] = program.norm[i];
  }

  for (int i = 0; i < rows; i++) {
    Row(i)[right_side] =
      (i == 0 ? 1.0 : 0.0) + program.perturbation * Jitter(i);
    Row(i)[columns + i] = 1.0;
    basis[i] = columns + i;
  }
  Row(rows + OPTIMALITY)[norm_column] = 1.0;
  Row(rows + OPTIMALITY)[norm_column + 1] = -1.0;
  double *artificial = Row(rows + FEASIBILITY);
  for (int i = 0; i < rows; i++) {
    const double *row = Row(i);
    for (int j = 0; j < columns; j++) artificial[j] -= row[j];
    artificial[right_side] -= row[right_side];
  }

  if (Run(FEASIBILITY) != OPTIMAL) return false;
  if (Row(rows + FEASIBILITY)[right_side] < -1e-7) return false;
  if (Run(OPTIMALITY) == UNBOUNDED) return false;

  const double *costs = Row(rows + OPTIMALITY);
  solution->margin = -costs[right_side];
  solution->z.resize(num_z);
  for (int i = 0; i < num_z; i++) solution->z[i] = costs[columns + 1 + i];
  solution->dual.assign(num_inequalities + num_bounds, 0.0);
  for (int i = 0; i < rows; i++) {
    if (basis[i] < num_inequalities + num_bounds) {
      solution->dual[basis[i]] = Row(i)[right_side];
    }
  }
  return true;
}
