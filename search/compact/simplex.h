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

  // Makes the column a part of the basis. Returns false if the objective is
  // unbounded.
  bool Enter(std::span<const double> column, double cost);

  // The row of the column that was entered last, and the value of the basic
  // variable of a row.
  int EnteredRow() const { return entered_row; }
  double Value(int row) const { return inverse[rows * stride + row]; }

  int NumRows() const { return rows; }

 private:
  int rows = 0;
  int stride = 0;
  int entered_row = -1;
  // By columns: the inverse of the basis, and then the values of the basic
  // variables. Below each column are two more entries for the two objective
  // functions; they belong to the first rows of prices.
  std::vector<double> inverse;
  // The entering column in the current basis.
  std::vector<double> direction;
};

#endif
