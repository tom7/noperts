#include "simplex.h"

#include <cmath>
#include <vector>

#include "ansi.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "randutil.h"

struct Program {
  std::vector<std::vector<double>> columns;
  std::vector<double> costs;
  std::vector<double> rhs;
};

enum Outcome { OPTIMAL, INFEASIBLE, UNBOUNDED };

static Outcome Solve(const Program &program, Simplex *simplex) {
  simplex->Reset(program.rhs);
  for (Simplex::Phase phase : {Simplex::FEASIBILITY, Simplex::OPTIMALITY}) {
    for (;;) {
      int best = -1;
      double least = -1e-10;
      for (int j = 0; j < (int)program.columns.size(); j++) {
        double reduced =
          phase == Simplex::OPTIMALITY ? program.costs[j] : 0.0;
        for (int i = 0; i < simplex->NumRows(); i++) {
          reduced += simplex->Price(phase, i) * program.columns[j][i];
        }
        if (reduced < least) {
          least = reduced;
          best = j;
        }
      }
      if (best < 0) break;
      if (simplex->Enter(program.columns[best], program.costs[best]) < 0) {
        return UNBOUNDED;
      }
    }
    if (phase == Simplex::FEASIBILITY &&
        simplex->Objective(phase) > 1e-7) {
      return INFEASIBLE;
    }
  }
  return OPTIMAL;
}

static void TestSmall() {
  // Maximize 3 x + 5 y with x <= 4, 2 y <= 12, 3 x + 2 y <= 18: 36 at (2, 6).
  const Program program = {
    .columns = {{1, 0, 3}, {0, 2, 2}, {1, 0, 0}, {0, 1, 0}, {0, 0, 1}},
    .costs = {-3, -5, 0, 0, 0},
    .rhs = {4, 12, 18}};
  Simplex simplex;
  CHECK(Solve(program, &simplex) == OPTIMAL);
  CHECK(std::abs(simplex.Objective(Simplex::OPTIMALITY) + 36.0) < 1e-9);
  // The dual solution.
  CHECK(std::abs(simplex.Price(Simplex::OPTIMALITY, 0)) < 1e-9);
  CHECK(std::abs(simplex.Price(Simplex::OPTIMALITY, 1) - 1.5) < 1e-9);
  CHECK(std::abs(simplex.Price(Simplex::OPTIMALITY, 2) - 1.0) < 1e-9);
}

static void TestNoSolution() {
  Simplex simplex;
  // x + y = 1 and x + y = 2.
  CHECK(Solve({.columns = {{1, 1}, {1, 1}}, .costs = {0, 0}, .rhs = {1, 2}},
              &simplex) == INFEASIBLE);
  // x - y = 1, minimize -x.
  CHECK(Solve({.columns = {{1}, {-1}}, .costs = {-1, 0}, .rhs = {1}},
              &simplex) == UNBOUNDED);
}

// The prices are a solution of the dual program with the same value.
static void TestDuality() {
  ArcFour rc("simplex");
  int optimal = 0;
  for (int k = 0; k < 200; k++) {
    Program program;
    const int rows = 1 + (int)RandTo(&rc, 12);
    for (int i = 0; i < rows; i++) program.rhs.push_back(RandDouble(&rc));
    for (int j = 0; j < 3 * rows; j++) {
      std::vector<double> column;
      for (int i = 0; i < rows; i++) {
        column.push_back(2.0 * RandDouble(&rc) - 0.7);
      }
      program.columns.push_back(column);
      program.costs.push_back(RandDouble(&rc));
    }
    Simplex simplex;
    if (Solve(program, &simplex) != OPTIMAL) continue;
    optimal++;
    double value = 0.0;
    for (int i = 0; i < rows; i++) {
      value -= simplex.Price(Simplex::OPTIMALITY, i) * program.rhs[i];
    }
    CHECK(std::abs(value - simplex.Objective(Simplex::OPTIMALITY)) < 1e-7);
  }
  CHECK(optimal > 50);
}

int main(int argc, char **argv) {
  ANSI::Init();
  TestSmall();
  TestNoSolution();
  TestDuality();
  Print("OK\n");
  return 0;
}
