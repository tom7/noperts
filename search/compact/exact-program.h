// Linear programs with rational coefficients, for the witnesses of the charts:
// a solution with small integers, where many of the inequalities can only hold
// with equality.
//
// The dual solution of a floating-point program shows which inequalities these
// are. They are solved exactly, and only the free part of the solution is
// rounded. Then all inequalities are tested exactly.

#ifndef _COMPACT_EXACT_PROGRAM_H
#define _COMPACT_EXACT_PROGRAM_H

#include <cstdint>
#include <set>
#include <vector>

#include "bignum/big.h"
#include "max-margin.h"

using RatRow = std::vector<BigRat>;

bool IsZeroRow(const RatRow &row);
double MaxAbs(const std::vector<double> &row);

// Multiplies the numbers by a positive rational, so that they are integers
// without a common factor. Returns the factor.
BigRat MakePrimitive(RatRow *row);

// The inequalities and equalities for z with exact coefficients.
struct ExactProgram {
  int num_free = 0;
  int num_z = 0;
  std::vector<RatRow> inequalities;
  // Inequalities with coefficients in a number field: the sum of
  // theta^k row[k].z isn't negative. If it is 0 for rational z, then all
  // row[k].z are 0.
  std::vector<std::vector<RatRow>> field_inequalities;
  double theta = 0.0;
  std::vector<RatRow> equalities;
  std::vector<double> norm;

  // A margin above this means that all remaining inequalities can be strict.
  double strict_margin = 2e-6;
  double perturbation = 1e-8;
};

// The equalities, solved for some of the z_i.
struct SolvedEqualities {
  // Fully reduced: row i has 1 at pivots[i], and the others have 0 there.
  std::vector<RatRow> rows;
  std::vector<int> pivots;

  explicit SolvedEqualities(const std::vector<RatRow> &equalities);

  // Replaces the values at the pivots by what the equalities demand.
  void Complete(RatRow *z) const;
};

// Finds which inequalities of the program are equalities for all solutions,
// and moves them (also z_i >= 0). Then all the others can be strict, and
// `z` is a solution for which they are, by a margin. Returns false if the
// solver failed, or if there is no solution.
//
// An equality over the number field can be more than one equation for rational
// z. This adds the set of its free variables to `irrational`, if that isn't
// null. When there is no solution, it can help to leave out some of these.
bool FindEqualities(ExactProgram *program, MaxMargin *solver,
                    int64_t *num_programs, std::vector<double> *z,
                    std::set<std::set<int>> *irrational = nullptr);

// Decides whether all inequalities hold for some z. They are multiplied by
// positive numbers first, so that they have small integers.
class InequalityTest {
 public:
  explicit InequalityTest(const std::vector<RatRow> &inequalities);

  bool Satisfied(RatRow z) const;

 private:
  struct Term {
    int index = 0;
    BigInt coefficient;
    double approximate = 0.0;
  };
  struct Row {
    std::vector<Term> terms;
  };
  std::vector<Row> rows;
};

#endif
