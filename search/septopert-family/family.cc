#include "family.h"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <optional>
#include <vector>

namespace family {

namespace {

// The numbers a, b, c, d, h of the Septopert Classic, and their derivatives
// in the directions x, y, z of the parameters.
constexpr int64_t CLASSIC[5] = {
  -94063800, 32765100, 70396800, 4778800, -51420700};
constexpr int64_t DERIVATIVE[3][5] = {
  {17512, 1029, 9724, -5437, -18421},
  {0, 15463, -14470, -7481, -1495},
  {0, 0, 13044, -14137, 15230},
};
constexpr int HALF_SIDE = 16;

// Which of the numbers a, b, c, d, h is the coordinate k of the vertex v.
int NumberAt(int v, int k) {
  if (v < 3) return v == k ? 0 : 1;
  if (v < 6) return v - 3 == k ? 2 : 3;
  return 4;
}

Int Abs(Int x) { return x < 0 ? -x : x; }

// u . v > 0 on the cube. The value of a polynomial of degree 2 is at least
// its constant term minus the absolute values of the other coefficients;
// positive coefficients of squares do no harm. The callers keep the
// coordinates of u below 2^45 and those of v below 2^76, so nothing
// overflows.
bool DotPositive(const Affine3 &u, const Affine3 &v) {
  Int c[4][4] = {};
  for (int k = 0; k < 3; k++)
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < 4; j++) c[i][j] += u[k][i] * v[k][j];
  Int low = c[0][0];
  for (int i = 1; i < 4; i++) {
    low -= Abs(c[0][i] + c[i][0]);
    low += std::min(c[i][i], Int(0));
    for (int j = i + 1; j < 4; j++) low -= Abs(c[i][j] + c[j][i]);
  }
  return low > 0;
}

Affine3 Edge(const Cube &cube, int a, int b) {
  Affine3 e;
  for (int k = 0; k < 3; k++)
    for (int i = 0; i < 4; i++) e[k][i] = cube.x[b][k][i] - cube.x[a][k][i];
  return e;
}

// dir x (edge from a to b).
Affine3 SideNormal(const Cube &cube, const ViewDir &dir, int a, int b) {
  const Affine3 e = Edge(cube, a, b);
  Affine3 n;
  for (int k = 0; k < 3; k++) {
    const int p = (k + 1) % 3, q = (k + 2) % 3;
    for (int i = 0; i < 4; i++) n[k][i] = dir[p] * e[q][i] - dir[q] * e[p][i];
  }
  return n;
}

}  // namespace

const std::vector<Center> &Centers() {
  static const std::vector<Center> centers = {
    {-80, -16, -48}, {-80, -16, -16}, {-80, 16, -48}, {-80, 16, -16},
    {-48, -16, -48}, {-48, -16, -16}, {-48, -16, 16}, {-48, 16, -48},
    {-48, 16, -16}, {-48, 16, 16}, {-48, 48, -48}, {-48, 48, -16},
    {-16, -16, -80}, {-16, -16, -48}, {-16, -16, -16}, {-16, -16, 16},
    {-16, -16, 48}, {-16, 16, -80}, {-16, 16, -48}, {-16, 16, -16},
    {-16, 16, 16}, {-16, 48, -48}, {-16, 48, -16}, {-16, 48, 16},
    {-16, 80, -48}, {-16, 80, -16}, {16, -48, 16}, {16, -48, 48}, {16, -48, 80},
    {16, -16, -48}, {16, -16, -16}, {16, -16, 16}, {16, -16, 48}, {16, -16, 80},
    {16, 16, -48}, {16, 16, -16}, {16, 16, 16}, {16, 16, 48}, {16, 48, -16},
    {16, 48, 16}, {48, -48, 16}, {48, -48, 48}, {48, -48, 80}, {48, -16, 16},
    {48, -16, 48}, {48, -16, 80}, {48, 16, 16}, {48, 16, 48}, {80, -48, 80},
  };
  return centers;
}

Cube::Cube(const Center &center) {
  for (int v = 0; v < 7; v++) {
    for (int k = 0; k < 3; k++) {
      const int n = NumberAt(v, k);
      Affine &a = x[v][k];
      a[0] = CLASSIC[n];
      for (int j = 0; j < 3; j++) {
        a[0] += center[j] * DERIVATIVE[j][n];
        a[1 + j] = HALF_SIDE * DERIVATIVE[j][n];
      }
      for (int s = 0; s < 9; s++) {
        Int value = a[0];
        for (int j = 0; s > 0 && j < 3; j++)
          value += ((s - 1) >> j) & 1 ? a[1 + j] : -a[1 + j];
        solids[s][v][k] = (double)value / DIAMETER;
      }
    }
  }
}

std::optional<View> MakeView(const Cube &cube, const ViewDir &dir) {
  // left[a][b][c]: c is to the left of the side from a to b.
  bool left[7][7][7] = {};
  View view;
  view.dir = dir;
  std::array<int, 7> next, prev;
  next.fill(-1);
  prev.fill(-1);
  std::array<std::array<Affine3, 7>, 7> normal;
  for (int a = 0; a < 7; a++) {
    for (int b = 0; b < 7; b++) {
      if (a == b) continue;
      normal[a][b] = SideNormal(cube, dir, a, b);
      bool all = true;
      for (int c = 0; c < 7; c++) {
        if (c == a || c == b) continue;
        left[a][b][c] = DotPositive(normal[a][b], Edge(cube, a, c));
        all = all && left[a][b][c];
      }
      if (all) {
        next[a] = b;
        prev[b] = a;
      }
    }
  }

  int start = 0;
  while (start < 7 && next[start] < 0) start++;
  if (start == 7) return std::nullopt;
  int v = start;
  do {
    if (v < 0 || view.rim.size() == 7) return std::nullopt;
    view.rim.push_back(v);
    if (next[v] >= 0) view.normal.push_back(normal[v][next[v]]);
    v = next[v];
  } while (v != start);

  for (int c = 0; c < 7; c++) {
    if (next[c] >= 0) {
      if (prev[c] < 0) return std::nullopt;
      view.hold[c] = 343 + next[c] + 7 * prev[c];
      continue;
    }
    view.hold[c] = -1;
    for (int a = 0; a < 7; a++)
      for (int b = a + 1; b < 7; b++)
        for (int d = a + 1; d < 7; d++)
          if (view.hold[c] < 0 && b != d && a != c && b != c && d != c &&
              left[a][b][d] && left[a][b][c] && left[b][d][c] && left[d][a][c])
            view.hold[c] = a + 7 * b + 49 * d;
    if (view.hold[c] < 0) return std::nullopt;
  }
  return view;
}

bool MotionWorks(const Cube &cube, const View &view, const Ray &y,
                 const Motion &motion) {
  const Int LIMIT = Int(1) << 76;
  Int w[6];
  for (int i = 0; i < 6; i++)
    w[i] = Int(motion.w[i]) << (i < 3 ? motion.e : motion.g);
  const int n = view.rim.size();
  for (int j = 0; j < n; j++) {
    const int v = view.rim[j];
    const std::array<Int, 3> d = Displacement(y, v);
    // The velocity 2^k d + w x (vertex) + translation.
    Affine3 velocity;
    for (int c = 0; c < 3; c++) {
      const int p = (c + 1) % 3, q = (c + 2) % 3;
      for (int i = 0; i < 4; i++)
        velocity[c][i] = w[p] * cube.x[v][q][i] - w[q] * cube.x[v][p][i];
      if (Abs(d[c]) >> (76 - motion.k)) return false;
      velocity[c][0] += (d[c] << motion.k) + w[3 + c];
      for (Int z : velocity[c])
        if (Abs(z) > LIMIT) return false;
    }
    if (!DotPositive(view.normal[j], velocity) ||
        !DotPositive(view.normal[(j + n - 1) % n], velocity))
      return false;
  }
  return true;
}

}  // namespace family
