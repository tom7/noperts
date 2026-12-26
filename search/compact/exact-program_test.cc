#include "exact-program.h"

#include <cmath>
#include <cstdint>
#include <set>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "max-margin.h"

static constexpr double GOLDEN = 1.6180339887498949;

static RatRow Row(const std::vector<int64_t> &numbers) {
  RatRow row;
  for (int64_t x : numbers) row.push_back(BigRat(x));
  return row;
}

static bool Near(double a, double b) { return std::abs(a - b) < 1e-5; }

// 0 <= x - y <= 0 and x >= 0.
static void TestRational() {
  ExactProgram program = {
    .num_free = 2,
    .num_z = 2,
    .inequalities = {Row({1, -1}), Row({-1, 1}), Row({1, 0})},
    .norm = {1.0, 1.0},
  };
  MaxMargin solver;
  int64_t num_programs = 0;
  std::vector<double> z;
  std::set<std::set<int>> irrational;
  CHECK(FindEqualities(&program, &solver, &num_programs, &z, &irrational));
  CHECK(num_programs > 0);
  CHECK(irrational.empty());
  CHECK(z[0] > 0.1 && Near(z[0], z[1]));

  const SolvedEqualities solved(program.equalities);
  CHECK(solved.rows.size() == 1);
  // The value that isn't free doesn't matter.
  RatRow exact = Row({5, 5});
  exact[solved.pivots[0]] = BigRat(17);
  solved.Complete(&exact);
  CHECK(exact == Row({5, 5}));

  const InequalityTest test(program.inequalities);
  CHECK(test.Satisfied(exact));
  CHECK(!test.Satisfied(Row({5, 4})));
  CHECK(!test.Satisfied(Row({-5, -5})));
}

// (x - y) + golden (x - 2 w) is 0, so x = y = 2 w for rational numbers.
static ExactProgram GoldenProgram() {
  return ExactProgram{
    .num_free = 3,
    .num_z = 3,
    .field_inequalities = {{Row({1, -1, 0}), Row({1, 0, -2})},
                           {Row({-1, 1, 0}), Row({-1, 0, 2})},
                           {Row({1, 0, 0}), Row({0, 0, 0})}},
    .theta = GOLDEN,
    .norm = {1.0, 1.0, 1.0},
  };
}

static void TestField() {
  ExactProgram program = GoldenProgram();
  MaxMargin solver;
  int64_t num_programs = 0;
  std::vector<double> z;
  std::set<std::set<int>> irrational;
  CHECK(FindEqualities(&program, &solver, &num_programs, &z, &irrational));
  CHECK(z[0] > 0.1 && Near(z[0], z[1]) && Near(z[0], 2.0 * z[2]));
  CHECK(irrational == (std::set<std::set<int>>{{0, 1, 2}}));
  CHECK(SolvedEqualities(program.equalities).rows.size() == 2);
}

// There is a real solution with y >= 3 x, but no rational one except 0.
static void TestNoRationalSolution() {
  ExactProgram program = GoldenProgram();
  program.field_inequalities.push_back({Row({-3, 1, 0}), Row({0, 0, 0})});
  MaxMargin solver;
  int64_t num_programs = 0;
  std::vector<double> z;
  CHECK(!FindEqualities(&program, &solver, &num_programs, &z));
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestRational();
  TestField();
  TestNoRationalSolution();

  Print("OK\n");
  return 0;
}
