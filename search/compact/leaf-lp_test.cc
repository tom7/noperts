#include "leaf-lp.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <vector>

#include "ansi.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "box.h"
#include "randutil.h"
#include "solid.h"
#include "vec3.h"

static Box RandomBox(ArcFour *rc, const Solid &solid) {
  Box box = RootBox(solid, (int)RandTo(rc, 4));
  const int splits = 8 + (int)RandTo(rc, 12);
  for (int i = 0; i < splits; i++) {
    const auto &[low, high] = box.Halves(i % NUM_AXES);
    box = RandTo(rc, 2) == 0 ? low : high;
  }
  return box;
}

// The smallest value of the form at the corners, from the definition, and
// scaled like the linear program.
static double Margin(const Solid &solid, const Box &box,
                     const LeafSolution &solution) {
  double size = 0.0;
  for (const Int3 &v : solid.vertices) {
    for (int64_t x : v) size = std::max(size, std::abs((double)x));
  }
  double margin = 1.0e300;
  for (const auto &[p, q] : ViewCorners(solid, box)) {
    const Vec3 n = {1.0, p / (double)UNIT, q / (double)UNIT};
    for (int r = 0; r < NUM_ROTATION_CORNERS; r++) {
      if (r == IdentityCorner(box)) continue;
      const std::array<int, 4> corner = RotationCorner(box, r);
      const double t = corner[0] / (double)UNIT;
      const Vec3 u = {corner[1] / (double)UNIT, corner[2] / (double)UNIT,
                      corner[3] / (double)UNIT};
      double value = 0.0;
      for (int s = 0; s < solid.NumVertices(); s++) {
        const Vec3 d = Cross(n, solution.c[s]);
        const Vec3 v = Scale(ToDouble(solid.vertices[s]), 7.0 / size);
        const Vec3 image =
          Add(Add(Scale(v, t * t - Dot(u, u)), Scale(u, 2.0 * Dot(u, v))),
              Scale(Cross(u, v), 2.0 * t));
        double support = -1.0e300;
        for (const Int3 &w : solid.vertices) {
          support = std::max(support, Dot(d, ToDouble(w)) * 7.0 / size);
        }
        value += Dot(d, image) - (t * t + Dot(u, u)) * support;
      }
      margin = std::min(margin, value / std::max(std::abs(u[0]), std::max(
          std::abs(u[1]), std::abs(u[2]))));
    }
  }
  return margin;
}

static void TestMargins(const char *filename) {
  ArcFour rc(filename);
  const Solid solid = ReadSolid(filename);
  LeafLP lp(solid);
  int positive = 0, num = 0, failed = 0;
  for (int i = 0; i < 400; i++) {
    const Box box = RandomBox(&rc, solid);
    if (OutsideViews(solid, box)) continue;
    num++;
    lp.SetBox(box);

    LeafSolution solution;
    if (!lp.Solve(lp.RelevantVertices(), false, -1.0e9, &solution)) {
      failed++;
      continue;
    }
    if (solution.margin > 1.0e-6) {
      positive++;
      // The program can overestimate the outer side, so the true margin can
      // be larger, but not in the normalized view.
      CHECK(Margin(solid, box, solution) > solution.true_margin - 1.0e-5)
        << Margin(solid, box, solution) << " " << solution.true_margin;
      CHECK(solution.true_margin > solution.margin - 3.0e-2)
        << solution.true_margin << " " << solution.margin;
    }

    // Multipliers can only help. (The program can end a little before the
    // optimum.)
    LeafSolution other;
    CHECK(lp.Solve(lp.RelevantVertices(), true, -1.0e9, &other));
    CHECK(other.margin > solution.margin - 1.0e-2);

    // A smaller support can't be better.
    const VertexSet support = lp.RelevantVertices() & ~SingleVertex(1);
    if (lp.Solve(support, false, -1.0e9, &other)) {
      CHECK(other.margin < solution.margin + 1.0e-2);
      CHECK(other.c[1] == (Vec3{0.0, 0.0, 0.0}));
    }

    // Giving up is consistent.
    CHECK(!lp.Solve(lp.RelevantVertices(), false, solution.margin + 1.0e-2,
                    &other));
  }
  Print("{}: {} of {} have a positive margin; the solver failed for {}\n",
        filename, positive, num, failed);
  CHECK(failed <= num / 100);
  CHECK(positive > num / 20);
}

// In tiny boxes near the identity, small errors of the program are large ones of
// the margin. The solution knows about them.
static void TestNearIdentity(const char *filename) {
  ArcFour rc(filename);
  const Solid solid = ReadSolid(filename);
  LeafLP lp(solid);
  int num = 0, failed = 0;
  for (int i = 0; i < 1000; i++) {
    Box box{.chart = 0};
    for (int axis = 0; axis < NUM_AXES; axis++) {
      // Half of them contain the identity.
      const int lo = axis < 2 ? (int)RandTo(&rc, UNIT) :
        i % 2 == 0 ? -(int)RandTo(&rc, 2) : (int)RandTo(&rc, 8) - 4;
      box.side[axis] = Interval{lo, lo + 1};
    }
    if (OutsideViews(solid, box)) continue;
    lp.SetBox(box);
    num++;
    LeafSolution solution;
    if (!lp.SolveRelevant(false, -1.0e9, &solution)) {
      failed++;
      continue;
    }
    // The solids are noperts, and the boxes are tiny.
    if (solution.true_margin <= 0.0) failed++;
    const double margin = Margin(solid, box, solution);
    CHECK(std::abs(margin - solution.true_margin) < 1.0e-6)
      << margin << " " << solution.true_margin;
  }
  Print("{}: {} boxes near the identity; the solver failed for {}\n",
        filename, num, failed);
  CHECK(num > 100 && failed <= num / 50);
}

// Adding vertices one by one leads to the same answer as all of them.
static void TestRelevant(const char *filename) {
  ArcFour rc(filename);
  const Solid solid = ReadSolid(filename);
  LeafLP lp(solid);
  int positive = 0, num = 0;
  for (int i = 0; i < 400; i++) {
    const Box box = RandomBox(&rc, solid);
    if (OutsideViews(solid, box)) continue;
    lp.SetBox(box);
    LeafSolution all, some;
    if (!lp.Solve(lp.RelevantVertices(), true, -1.0e9, &all)) continue;
    CHECK(lp.SolveRelevant(true, -1.0e9, &some));
    num++;
    // The program of all vertices can end a little before the optimum.
    CHECK(some.margin < all.margin + 1.0e-2);
    if (all.margin > 1.0e-2) {
      positive++;
      CHECK(some.margin > 0.0) << all.margin << " " << some.margin;
    }
  }
  Print("{}: {} of {} have a positive margin with all vertices\n",
        filename, positive, num);
  CHECK(positive > num / 20);
}

int main(int argc, char **argv) {
  ANSI::Init();
  TestMargins("solids/septopert.txt");
  TestMargins("solids/small8.txt");
  TestMargins("solids/small14.txt");
  TestNearIdentity("solids/septopert.txt");
  TestNearIdentity("solids/chipped-m18.txt");
  TestNearIdentity("solids/snub-dodecahedron.txt");
  TestRelevant("solids/small14.txt");
  TestRelevant("solids/chipped-m18.txt");
  Print("OK\n");
  return 0;
}
