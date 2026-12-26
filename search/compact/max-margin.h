// The linear program of the charts: among all z with
//
//   row . z >= weight t      for each inequality,
//   row . z = 0              for each equality,
//   z_i >= 0                 from i = num_free on,
//   norm . z = 1,
//
// maximize t. Its dual has one row for each z_i and one for t, and many more
// columns; it is solved with a dense tableau. (simplex.h is for problems whose
// columns are generated on demand; here all of them are given, and the exact
// solution needs the dual values.)
//
// Many of the inequalities have right side 0, and then the simplex method can
// cycle. So the right side of the dual is perturbed.
//
// This is floating point, and nothing here is certain.

#ifndef _COMPACT_MAX_MARGIN_H
#define _COMPACT_MAX_MARGIN_H

#include <cstddef>
#include <span>
#include <vector>

struct MarginProgram {
  int num_free = 0;
  std::vector<double> norm;
  std::vector<std::vector<double>> inequalities;
  // One for each inequality.
  std::vector<double> weights;
  std::vector<std::vector<double>> equalities;
  double perturbation = 1e-5;
};

struct MarginSolution {
  // t
  double margin = 0.0;
  std::vector<double> z;
  // The dual values of the inequalities, and then of the z_i >= 0. Where they
  // are positive, there is equality in every optimal solution.
  std::vector<double> dual;
};

class MaxMargin {
 public:
  // Returns false if the solver failed. (The program always has a solution.)
  bool Solve(const MarginProgram &program, MarginSolution *solution);

 private:
  enum Objective { OPTIMALITY = 0, FEASIBILITY = 1 };
  enum Outcome { OPTIMAL, UNBOUNDED, GAVE_UP };

  double *Row(int i) { return &tableau[(size_t)i * stride]; }
  void Pivot(int row, int column);
  Outcome Run(Objective objective);

  // The rows of the tableau, and then the two objective functions. The columns
  // are the real ones, the artificial ones, and the right side.
  int rows = 0, columns = 0, stride = 0;
  int right_side = 0;
  std::vector<double> tableau;
  // The basic column of each row.
  std::vector<int> basis;
};

#endif
