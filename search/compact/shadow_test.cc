#include "shadow.h"

#include <algorithm>
#include <vector>

#include "ansi.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "randutil.h"
#include "vec3.h"

static void TestCube() {
  std::vector<Int3> cube;
  for (int i = 0; i < 8; i++) cube.push_back({i & 1, i >> 1 & 1, i >> 2 & 1});
  // Along an edge, along a diagonal of a face, and along a diagonal.
  CHECK(ShadowCorners(cube, Int3{1, 0, 0}).size() == 4);
  CHECK(ShadowCorners(cube, Int3{1, 1, 0}).size() == 4);
  const std::vector<int> hexagon = ShadowCorners(cube, Int3{1, 1, 1});
  CHECK(hexagon == (std::vector<int>{1, 2, 3, 4, 5, 6}));
}

// In each direction one of the corners is a farthest point.
static void TestRandom() {
  ArcFour rc("shadow");
  for (int i = 0; i < 500; i++) {
    const Int3 n = {16384, (int64_t)RandTo(&rc, 32769) - 16384,
                    (int64_t)RandTo(&rc, 32769) - 16384};
    std::vector<Int3> points;
    std::vector<Vec3> same;
    for (int j = 0; j < 30; j++) {
      Int3 v;
      for (int64_t &x : v) x = (int64_t)RandTo(&rc, 2097153) - 1048576;
      points.push_back(v);
      same.push_back(ToDouble(v));
    }
    const std::vector<int> corners = ShadowCorners(points, n);
    CHECK(corners == ShadowCorners(same, ToDouble(n)));
    CHECK(corners.size() >= 3 && corners.size() < points.size());

    for (int k = 0; k < 20; k++) {
      Int3 c;
      for (int64_t &x : c) x = (int64_t)RandTo(&rc, 201) - 100;
      const Int3 d = Cross(n, c);
      int64_t farthest = Dot(d, points[0]);
      for (const Int3 &v : points) farthest = std::max(farthest, Dot(d, v));
      int64_t reach = Dot(d, points[corners[0]]);
      for (int j : corners) reach = std::max(reach, Dot(d, points[j]));
      CHECK(reach == farthest);
    }
  }
}

int main(int argc, char **argv) {
  ANSI::Init();
  TestCube();
  TestRandom();
  Print("OK\n");
  return 0;
}
