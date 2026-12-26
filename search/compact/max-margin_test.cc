#include "max-margin.h"

#include <algorithm>
#include <cmath>
#include <vector>

#include "ansi.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "randutil.h"

static double Dot(const std::vector<double> &a, const std::vector<double> &b) {
  double sum = 0.0;
  for (size_t i = 0; i < a.size(); i++) sum += a[i] * b[i];
  return sum;
}

// The largest t with x >= t, y >= t, x + y = 1 is 1/2.
static void TestSmall() {
  MarginProgram program;
  program.num_free = 2;
  program.norm = {1, 1};
  program.inequalities = {{1, 0}, {0, 1}};
  program.weights = {1, 1};
  MaxMargin solver;
  MarginSolution solution;
  CHECK(solver.Solve(program, &solution));
  CHECK(std::abs(solution.margin - 0.5) < 1e-3);
  CHECK(std::abs(solution.z[0] - 0.5) < 1e-3);

  // With x = 3 y, it is 1/4, and the inequality for x isn't tight.
  program.equalities = {{1, -3}};
  CHECK(solver.Solve(program, &solution));
  CHECK(std::abs(solution.margin - 0.25) < 1e-3);
  CHECK(std::abs(solution.z[0] - 0.75) < 1e-3);
  CHECK(solution.dual[0] < 1e-3 && solution.dual[1] > 0.1);

  // x >= t, -x >= t: the margin is 0 and both are equalities.
  program.equalities.clear();
  program.inequalities = {{1, 0}, {-1, 0}};
  CHECK(solver.Solve(program, &solution));
  CHECK(std::abs(solution.margin) < 1e-3);
  CHECK(solution.dual[0] > 0.1 && solution.dual[1] > 0.1);
}

// Solutions satisfy the constraints, and no random point is better.
static void TestRandom() {
  ArcFour rc("max-margin");
  auto Random = [&rc]() { return 2.0 * RandDouble(&rc) - 1.0; };
  MaxMargin solver;
  int solved = 0;
  for (int trial = 0; trial < 200; trial++) {
    const int size = 3 + (int)RandTo(&rc, 4);
    MarginProgram program;
    program.num_free = size - 1;
    // The sum of the inequalities is minus the norm, so that t is bounded.
    program.norm.assign(size, 0.0);
    for (int i = 0; i < 20; i++) {
      std::vector<double> row;
      for (int j = 0; j < size; j++) row.push_back(Random());
      for (int j = 0; j < size; j++) program.norm[j] += row[j];
      program.inequalities.push_back(row);
      program.weights.push_back(1.0);
    }

    MarginSolution solution;
    if (!solver.Solve(program, &solution)) continue;
    solved++;
    const std::vector<double> &z = solution.z;
    CHECK(std::abs(Dot(program.norm, z) - 1.0) < 1e-3);
    CHECK(z.back() > -1e-3);
    auto Worst = [&program](const std::vector<double> &point) {
      double worst = 1e30;
      for (const std::vector<double> &row : program.inequalities) {
        worst = std::min(worst, Dot(row, point));
      }
      return worst;
    };
    CHECK(Worst(z) > solution.margin - 1e-2);
    for (int i = 0; i < 100; i++) {
      std::vector<double> point = z;
      for (double &x : point) x += 0.1 * Random();
      if (point.back() < 0.0) continue;
      const double norm = Dot(program.norm, point);
      if (norm < 0.1) continue;
      for (double &x : point) x /= norm;
      CHECK(Worst(point) < solution.margin + 1e-2);
    }
  }
  CHECK(solved > 150) << solved;
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestSmall();
  TestRandom();

  Print("OK\n");
  return 0;
}
