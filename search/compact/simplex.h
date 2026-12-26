// The simplex method for linear programs with few rows and many columns.
//
//   minimize  cost . x   with  sum_j x_j column_j = rhs,  x >= 0,
//
// where rhs >= 0. The caller finds the columns: it looks at the reduced costs
// (Prices) and enters a column whose reduced cost is negative. So the columns
// never have to be stored, and there can be exponentially many of them.
//
// There are two phases. In the first one all real columns have cost 0, and
// the artificial variables of the start are driven out.
//
// This is floating point, and nothing here is certain.

#ifndef _COMPACT_SIMPLEX_H
#define _COMPACT_SIMPLEX_H

#include <span>
#include <vector>

class Simplex {
 public:
  enum Phase { FEASIBILITY, OPTIMALITY };

  // Start with a new problem.
  void Reset(std::span<const double> rhs);

  // The reduced cost of a column (a_0, ..., a_{m-1}) with this cost is
  //   cost + sum_i Price(i) a_i,
  // where cost must be taken as 0 in the first phase.
  double Price(Phase phase, int row) const {
    return inverse[row * stride + rows + phase];
  }

  // The value of the objective function of the phase (the first one is the
  // sum of the artificial variables).
  double Objective(Phase phase) const {
    return -inverse[rows * stride + rows + phase];
  }

  // The value of the basic variable number i.
  double Value(int i) const { return inverse[rows * stride + i]; }

  // Makes the column a part of the basis. Returns the number of the basic
  // variable that it replaces, or -1 if the objective is unbounded.
  int Enter(std::span<const double> column, double cost);


  int NumRows() const { return rows; }

 private:
  int rows = 0;
  int stride = 0;
  // By columns: the inverse of the basis, and then the values of the basic
  // variables. Below each column are two more entries for the two objective
  // functions; they belong to the first rows of prices.
  std::vector<double> inverse;
  // The entering column in the current basis.
  std::vector<double> direction;
};

#endif
