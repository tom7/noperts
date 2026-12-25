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

// A lower bound for u . v on the cube. The value of a polynomial of degree 2 is at least
// its constant term minus the absolute values of the other coefficients;
// positive coefficients of squares do no harm. The callers keep the
// coordinates of u below 2^45 and those of v below 2^76, so nothing
// overflows.
Int DotLow(const Affine3 &u, const Affine3 &v) {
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
  return low;
}

bool DotPositive(const Affine3 &u, const Affine3 &v) {
  return DotLow(u, v) > 0;
}

// An upper bound for the length of u on the cube.
double LengthBound(const Affine3 &u) {
  double s = 0;
  for (int i = 0; i < 4; i++)
    s += std::hypot((double)u[0][i], (double)u[1][i], (double)u[2][i]);
  return s;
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

Margins MakeMargins(const Cube &cube, const View &view, double move) {
  Margins m;
  m.move = move;
  m.view_length = std::hypot((double)view.dir[0], (double)view.dir[1],
                             (double)view.dir[2]);
  for (size_t j = 0; j < view.rim.size(); j++)
    m.side.push_back(LengthBound(view.normal[j]));
  m.stable = 1e18;
  // The vertex c is to the left of the side from a to b.
  auto Left = [&](int c, int a, int b) {
    const Affine3 n = SideNormal(cube, view.dir, a, b);
    const double gap = (double)DotLow(n, Edge(cube, a, c));
    // gap > s (length of the sides) + s^2 |view|,  s = 2 b.
    const double p = LengthBound(n) +
      LengthBound(SideNormal(cube, view.dir, a, c));
    const double s = 2 * gap / (p + std::sqrt(p * p + 4 * m.view_length * gap));
    m.stable = std::min(m.stable, s / 2);
  };
  for (int c = 0; c < 7; c++) {
    const int h = view.hold[c] % 343;
    const int a = h % 7, b = (h / 7) % 7, d = h / 49;
    if (view.hold[c] >= 343) {
      Left(b, c, a);
    } else {
      Left(d, a, b);
      Left(c, a, b);
      Left(c, b, d);
      Left(c, d, a);
    }
  }
  m.stable *= 0.995;
  return m;
}

Height MakeHeight(const std::vector<Ray> &rays) {
  Height h;
  for (const Ray &r : rays) {
    Int sum = 0;
    for (Int x : r) sum += Abs(x);
    if (sum == 0) continue;
    for (int k = 0; k < 6; k++) {
      const Int x = r[k] << 20;
      // Rounds down.
      h.form[k] += x >= 0 ? x / sum : -((-x + sum - 1) / sum);
    }
  }
  double z = 0;
  for (Int x : h.form) z += (double)x * (double)x;
  h.length = std::sqrt(z);
  return h;
}

bool MotionWorksFor(const Cube &cube, const View &view, const Margins &margins,
                    const Height &height, double drift, const Ray &y,
                    const Motion &motion) {
  const Int LIMIT = Int(1) << 76;
  // The bounds of the second order are below 3.
  const double move = margins.move + 3;
  Int w[6];
  for (int i = 0; i < 6; i++)
    w[i] = Int(motion.w[i]) << (i < 3 ? motion.e : motion.g);
  double value = 0;
  for (int k = 0; k < 6; k++) value += (double)height.form[k] * (double)y[k];
  value = std::ldexp(value, motion.k);
  if (value <= 0) return false;
  // A displacement (y1, y4) has length at most sqrt(8) move < 3 move. This is
  // how often it can use this motion.
  const double times = 1.004 * 3 * margins.move * height.length / value;
  const double omega = std::hypot((double)w[0], (double)w[1], (double)w[2]);
  if (omega * times > 4.8e-4) return false;

  const int n = view.rim.size();
  for (int v = 0; v < 7; v++) {
    const std::array<Int, 3> d = Displacement(y, v);
    Affine3 velocity, across;
    for (int c = 0; c < 3; c++) {
      const int p = (c + 1) % 3, q = (c + 2) % 3;
      for (int i = 0; i < 4; i++)
        velocity[c][i] = w[p] * cube.x[v][q][i] - w[q] * cube.x[v][p][i];
      if (Abs(d[c]) >> (76 - motion.k)) return false;
      velocity[c][0] += (d[c] << motion.k) + w[3 + c];
      for (Int z : velocity[c])
        if (Abs(z) > LIMIT) return false;
    }
    for (int c = 0; c < 3; c++) {
      const int p = (c + 1) % 3, q = (c + 2) % 3;
      for (int i = 0; i < 4; i++)
        across[c][i] =
            velocity[p][i] * view.dir[q] - velocity[q][i] * view.dir[p];
    }
    const double speed = LengthBound(across);
    if (2 * move + 0.5 * times * speed / margins.view_length + 1.5 > drift)
      return false;
    for (int j = 0; j < n; j++) {
      if (view.rim[j] != v) continue;
      for (int side : {j, (j + n - 1) % n}) {
        const double gain = (double)DotLow(view.normal[side], velocity);
        const double loss =
          move * omega * (margins.side[side] + drift * margins.view_length) +
          drift * speed;
        if (gain <= 1.004 * loss) return false;
      }
    }
  }
  return true;
}

}  // namespace family
