#include "solid.h"

#include <array>
#include <cmath>
#include <cstdint>
#include <string>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "bignum/big-overloads.h"
#include "box.h"

static constexpr const char *EXAMPLE = R"(
# A comment.
symmetry none
vertex 1 2 3     # Another comment.
vertex -4 5 -6
vertex 7 -8 9
vertex 0 0 -1
region ball
rot 8 0 0 1
rot 0 4 0 1
rot 0 0 2 1
)";

static void TestParse() {
  const Solid solid = ParseSolid(EXAMPLE);
  CHECK(solid.NumVertices() == 4);
  CHECK(solid.vertices[1] == (Int3{-4, 5, -6}));
  CHECK(solid.exact_lists.empty());
  CHECK(solid.handled.size() == 1);
  CHECK(solid.handled[0].rot.size() == 3);
  CHECK(solid.NumMultipliers() == 0);
  CHECK(solid.num_view_charts == 3);
}

// Rounding, for coordinates that don't fit in 64 bits.
static void TestLargeCoordinates() {
  const Solid solid = ParseSolid(
      "symmetry data-all-charts\n"
      "cell 0 0 40 13\n"
      "multiplier_unit 500000000000000000000000000001\n"
      "vertex 1000000000000000000000000000000 0 0\n"
      "vertex 0 -500000000000000000000000000000 1\n"
      "vertex 0 0 -1000000000000000000000000000000\n"
      "vertex -1 -1 250000000000000000000000000001\n"
      "list\nvertex 5 0 0\nvertex 0 1 0\nvertex 0 0 1\n"
      "vertex 250000000000000000000000000000 0 0\n");
  CHECK(solid.exact_lists.size() == 2);
  CHECK(solid.vertices[0] == (Int3{MAX_COORDINATE, 0, 0}));
  CHECK(solid.vertices[1] == (Int3{0, -MAX_COORDINATE / 2, 0}));
  CHECK(solid.vertices[2] == (Int3{0, 0, -MAX_COORDINATE}));
  CHECK(solid.vertices[3] == (Int3{0, 0, MAX_COORDINATE / 4}));
  // The factor is the same for all lists.
  CHECK(solid.other_lists.size() == 1);
  CHECK(solid.other_lists[0][0] == (Int3{0, 0, 0}));
  CHECK(solid.other_lists[0][3] == (Int3{MAX_COORDINATE / 4, 0, 0}));
  CHECK(solid.multiplier_unit == MAX_COORDINATE / 2);
  CHECK(solid.exact_multiplier_unit == solid.exact_lists[0][0][0] / 2 + 1);
  const std::vector<std::vector<Vec3>> lists = ScaledLists(solid, 7.0);
  CHECK(lists.size() == 2);
  CHECK(lists[1][3] == (Vec3{1.75, 0.0, 0.0}));
  const std::vector<Vec3> &scaled = lists[0];
  CHECK(scaled[0] == (Vec3{7.0, 0.0, 0.0}));
  CHECK(std::abs(scaled[1][2] - 7e-30) < 1e-17);
  CHECK(std::abs(scaled[3][2] - 1.75) < 1e-15);
  const Solid shifted = ViewChart(solid, 2);
  CHECK(shifted.exact_lists[0][1][0] == 1);
}

static void TestRegionRows() {
  const Solid solid = ParseSolid(
      "symmetry data-all-charts\n"
      "vertex 1 0 0\nvertex 0 1 0\nvertex 0 0 1\nvertex -1 -1 -1\n"
      "region tube\n"
      "rot 0 8 0 1\n"
      "row 1 -8 0 0 0 8\n"
      "row 1 8 0 0 0 -8\n"
      "row 0 0 200000000 0 0 0\n");
  CHECK(solid.handled[0].rows.size() == 3);
  // |z - p| <= 1/8, |y| <= 1/8 and 0 <= q.
  const int a = UNIT / 16;
  Box box{.side = {Interval{4 * a, 5 * a}, Interval{0, UNIT},
                   Interval{-UNIT, UNIT}, Interval{0, 2 * a},
                   Interval{3 * a, 6 * a}}};
  CHECK(HandledRegion(solid, box) == 0);
  box.side[4].hi++;
  CHECK(HandledRegion(solid, box) == -1);
  box.side[4] = {3 * a - 1, 6 * a};
  CHECK(HandledRegion(solid, box) == -1);
  box.side[4].lo++;
  box.side[1].lo = -1;
  CHECK(HandledRegion(solid, box) == -1);
  box.side[1].lo = 0;
  box.chart = 1;
  CHECK(HandledRegion(solid, box) == -1);
}

static void TestGoldenRegions() {
  // b1 = (1, 0, 0), b2 = (0, 1, 0), b3 = (0, 0, phi), e2 = (0, -phi, 0) and
  // e3 = (0, 0, 1).
  const std::string frame =
    "golden_frame 2 0 0 0 0 0  0 0 2 0 0 0  0 0 0 0 0 2  "
    "0 0 0 -2 0 0  0 0 0 0 2 0\n";
  const std::string solid_text =
    "symmetry data\n"
    "vertex 1 0 0\nvertex 0 1 0\nvertex 0 0 1\nvertex -1 -1 -1\n";
  const Solid cap = ParseSolid(
      solid_text + "region cap\n" + frame + "cap 1/4 1/2 1\n");
  // p <= 1/4, q <= phi / 4 (0.4045), |w0| <= 1/16, |w1| <= phi / 8 (0.2023),
  // |w2| <= 1/8.
  const Box inside{.side = {Interval{0, UNIT / 4}, Interval{0, 6627},
                            Interval{-UNIT / 16, UNIT / 16},
                            Interval{-3313, 3313},
                            Interval{-UNIT / 8, UNIT / 8}}};
  CHECK(HandledRegion(cap, inside) == 0);
  for (int axis = 0; axis < NUM_AXES; axis++) {
    Box box = inside;
    box.side[axis].hi++;
    CHECK(HandledRegion(cap, box) == -1) << axis;
  }

  // N = 1, W1 = p, W2 = q / phi, T = (0, -q, p), and for p = 1/4 and q = 0:
  // D = (1 + w2 / 4, w0 - w1 / 4, w1 + w0 / 4, w2 - 1/4).
  const Solid tube = ParseSolid(
      solid_text + "region tube\n" + frame + "tube 1/4 1 1/2 1\n");
  const int quarter = UNIT / 4, small = UNIT / 32;
  Box box{.side = {Interval{quarter - 1, quarter}, Interval{0, 1},
                   Interval{-small, small}, Interval{-small, small},
                   Interval{quarter - small, quarter + small}}};
  CHECK(HandledRegion(tube, box) == 0);
  box.side[0] = {quarter, quarter + 1};
  CHECK(HandledRegion(tube, box) == -1);
  box.side[0] = {0, quarter};
  CHECK(HandledRegion(tube, box) == -1);
  box.side[0] = {quarter - 1, quarter};
  box.side[2].hi = UNIT / 8;
  CHECK(HandledRegion(tube, box) == -1);
  box.side[2].hi = small;
  box.side[4].hi = UNIT / 2;
  CHECK(HandledRegion(tube, box) == -1);
  box.side[4] = {-quarter, -quarter};
  CHECK(HandledRegion(tube, box) == -1);
}

static void TestViewChart() {
  const Solid solid = ParseSolid(EXAMPLE);
  const Solid shifted = ViewChart(solid, 1);
  CHECK(shifted.vertices[0] == (Int3{2, 3, 1}));
  // A box of rotations that is in the region only in one of the charts.
  const Interval view = {-UNIT, UNIT};
  Box box{.side = {view, view, Interval{0, UNIT / 8}, Interval{0, UNIT / 4},
                   Interval{0, UNIT / 2}}};
  CHECK(HandledRegion(solid, box) == 0);
  CHECK(HandledRegion(shifted, box) == -1);
  // The same rotations in the other coordinates.
  box.side = {view, view, Interval{0, UNIT / 4}, Interval{0, UNIT / 2},
              Interval{0, UNIT / 8}};
  CHECK(HandledRegion(shifted, box) == 0);
}

static void TestBoxes() {
  Solid solid;
  solid.ordered_views = true;
  const Box root = RootBox(solid, 2);
  CHECK(root.WidestAxis() == 0);
  const auto &[low, high] = root.Halves(1);
  CHECK(low.side[1] == (Interval{-UNIT, 0}));
  CHECK(high.side[1] == (Interval{0, UNIT}));
  CHECK(!OutsideViews(solid, high));
  CHECK(OutsideViews(solid, high.Halves(0).first));
  CHECK(IdentityCorner(root) == -1);

  Box corner = RootBox(solid, 0);
  for (int axis : {2, 3, 4}) corner = corner.Halves(axis).second;
  CHECK(IdentityCorner(corner) == 0);
  CHECK(RotationCorner(corner, 5) == (std::array<int, 4>{UNIT, UNIT, 0, UNIT}));
}

static void TestCube() {
  Solid solid;
  solid.handled.push_back(CubeRegion(1, 8));
  Box box = RootBox(solid, 0);
  for (int axis : {2, 3, 4}) box.side[axis] = {0, UNIT / 8};
  CHECK(HandledRegion(solid, box) == 0);
  box.side[3] = {0, UNIT / 4};
  CHECK(HandledRegion(solid, box) == -1);
}

// Inequalities as data, and two lists of vertices.
static void TestData() {
  const Solid solid = ParseSolid(
      "symmetry data-all-charts\n"
      "supports list\n"
      "cell 1 2 3 4\n"
      "domain 5 6 7\n"
      "vertex 1 0 0\nvertex 0 1 0\nvertex 0 0 1\nvertex 0 0 0\n"
      "list\n"
      "vertex 9 8 0\nvertex 0 9 0\nvertex 0 0 9\nvertex 1 1 1\n");
  CHECK(solid.support_as_list);
  CHECK(solid.other_lists.size() == 1);
  CHECK(solid.num_view_charts == 3 && solid.num_rotation_charts == 4);
  const Solid shifted = ViewChart(solid, 1);
  CHECK(shifted.cell_axes[0] == (Int3{2, 3, 1}));
  CHECK(shifted.cell_bounds[0] == 4);
  CHECK(shifted.view_domain[0] == (Int3{6, 7, 5}));
  CHECK(shifted.other_lists[0][0] == (Int3{8, 0, 9}));
}

static void TestFlips() {
  static constexpr const char *VERTICES =
    "vertex 1 0 0\nvertex 0 1 0\nvertex 0 0 1\nvertex 0 0 0\n";
  const std::string flip = "symmetry data\ncell 1 2 3 4\nflip 0 0 5 -5 5\n";
  const Solid solid = ParseSolid(flip + VERTICES);
  CHECK(solid.flip_root == 2);
  CHECK(solid.NumMultipliers() == 2);
  CHECK(solid.cell_reflections[0] == (std::array<int64_t, 4>{0, 0, 5, -5}));
  CHECK(solid.ReflectionBound(0) == 5);

  const Solid other = ParseSolid(
      std::string("symmetry data\nflip_root 1\nflip 0 34 0 0 34\n"
                  "flip 21 -55 0 -34 69\n") + VERTICES);
  CHECK(other.flip_root == 1);
  CHECK(other.ReflectionBound(0) == 34 && other.ReflectionBound(1) == 69);

  // The built-in symmetries have the bound 1.
  const Solid s3 = ParseSolid(std::string("symmetry S3\n") + VERTICES);
  CHECK(s3.flip_root == 2 && s3.ReflectionBound(2) == 1);
}

int main(int argc, char **argv) {
  ANSI::Init();
  TestParse();
  TestLargeCoordinates();
  TestRegionRows();
  TestGoldenRegions();
  TestViewChart();
  TestBoxes();
  TestCube();
  TestData();
  TestFlips();
  Print("OK\n");
  return 0;
}
