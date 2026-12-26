#include "family.h"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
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

// Which of the numbers a, b, c, d, h is the coordinate k of the vertex v.
int NumberAt(int v, int k) {
  if (v < 3) return v == k ? 0 : 1;
  if (v < 6) return v - 3 == k ? 2 : 3;
  return 4;
}

Int Abs(Int x) { return x < 0 ? -x : x; }

// u . v is positive on the box, by the size of its coefficients: the constant
// term minus the absolute values of the other ones; positive coefficients of
// squares do no harm.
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

}  // namespace

const std::vector<Center> &Centers() {
  static const std::vector<Center> centers = {
    {-80, -16, -48}, {-80, -16, -16}, {-80, 16, -48}, {-80, 16, -16},
    {-48, -16, -48}, {-48, -16, -16}, {-48, -16, 16}, {-48, 16, -48},
    {-48, 16, -16}, {-48, 16, 16}, {-48, 48, -48}, {-48, 48, -16},
    {-16, -16, -80}, {-16, -16, -48}, {-16, -16, -16}, {-16, -16, 16},
    {-16, -16, 48}, {-16, 16, -80}, {-16, 16, -48}, {-16, 16, -16},
    {-16, 16, 16}, {-16, 48, -48}, {-16, 48, -16}, {-16, 48, 16},
    {-16, 80, -48}, {-16, 80, -16}, {16, -48, 16}, {16, -48, 48},
    {16, -48, 80}, {16, -16, -48}, {16, -16, -16}, {16, -16, 16},
    {16, -16, 48}, {16, -16, 80}, {16, 16, -48}, {16, 16, -16},
    {16, 16, 16}, {16, 16, 48}, {16, 48, -16},
    {16, 48, 16}, {48, -48, 16}, {48, -48, 48}, {48, -48, 80}, {48, -16, 16},
    {48, -16, 48}, {48, -16, 80}, {48, 16, 16}, {48, 16, 48}, {80, -48, 80},
  };
  return centers;
}

std::array<Box, 2> Halves(const Box &box, int axis) {
  std::array<Box, 2> out = {box, box};
  for (int up : {0, 1}) {
    out[up].radius[axis] /= 2;
    out[up].center[axis] += (up ? 1 : -1) * out[up].radius[axis];
  }
  return out;
}

bool MeetsCubes(const Box &box) {
  for (const Center &c : Centers()) {
    bool meets = true;
    for (int k = 0; k < 3; k++)
      meets = meets && std::abs(c[k] - box.center[k]) < 16 + box.radius[k];
    if (meets) return true;
  }
  return false;
}

double SampleAt(int sample, int axis) {
  if (sample == 0) return 0;
  return ((sample - 1) >> axis) & 1 ? 1 : -1;
}

Solids::Solids(const Box &box) {
  for (int v = 0; v < 7; v++) {
    for (int k = 0; k < 3; k++) {
      const int n = NumberAt(v, k);
      Affine &a = x[v][k];
      a[0] = CLASSIC[n];
      for (int j = 0; j < 3; j++) {
        a[0] += box.center[j] * DERIVATIVE[j][n];
        a[1 + j] = box.radius[j] * DERIVATIVE[j][n];
      }
      for (int s = 0; s < 9; s++) {
        double value = (double)a[0];
        for (int j = 0; j < 3; j++) value += SampleAt(s, j) * (double)a[1 + j];
        samples[s][v][k] = value / DIAMETER;
      }
    }
  }
}

Affine3 Edge(const Solids &solids, int a, int b) {
  Affine3 e;
  for (int k = 0; k < 3; k++)
    for (int i = 0; i < 4; i++)
      e[k][i] = solids.x[b][k][i] - solids.x[a][k][i];
  return e;
}

Affine3 Cross(const ViewDir &w, const Affine3 &v) {
  Affine3 n;
  for (int k = 0; k < 3; k++) {
    const int p = (k + 1) % 3, q = (k + 2) % 3;
    for (int i = 0; i < 4; i++) n[k][i] = w[p] * v[q][i] - w[q] * v[p][i];
  }
  return n;
}

std::optional<View> MakeView(const Solids &solids, const ViewDir &dir) {
  // left[a][b][c]: c is to the left of the side from a to b.
  bool left[7][7][7] = {};
  View view;
  view.dir = dir;
  std::array<int, 7> next, prev;
  next.fill(-1);
  prev.fill(-1);
  for (int a = 0; a < 7; a++) {
    for (int b = 0; b < 7; b++) {
      if (a == b) continue;
      const Affine3 normal = Cross(dir, Edge(solids, a, b));
      bool all = true;
      for (int c = 0; c < 7; c++) {
        if (c == a || c == b) continue;
        left[a][b][c] = DotPositive(normal, Edge(solids, a, c));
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
    v = next[v];
  } while (v != start);

  for (int c = 0; c < 7; c++) {
    if (next[c] >= 0) {
      if (prev[c] < 0) return std::nullopt;
      view.outline[c] = {.a = next[c], .b = prev[c]};
      continue;
    }
    bool found = false;
    for (int a = 0; a < 7 && !found; a++) {
      for (int b = a + 1; b < 7 && !found; b++) {
        for (int d = a + 1; d < 7 && !found; d++) {
          if (b != d && a != c && b != c && d != c && left[a][b][d] &&
              left[a][b][c] && left[b][d][c] && left[d][a][c]) {
            view.outline[c] = {.a = a, .b = b, .c = d};
            found = true;
          }
        }
      }
    }
    if (!found) return std::nullopt;
  }
  return view;
}

std::vector<Side> Lefts(const Outline &outline) {
  std::vector<Side> out;
  for (int c = 0; c < 7; c++) {
    const Hold &h = outline[c];
    if (h.c < 0) {
      out.push_back({h.b, c, h.a});
    } else {
      out.push_back({h.c, h.a, h.b});
      out.push_back({c, h.a, h.b});
      out.push_back({c, h.b, h.c});
      out.push_back({c, h.c, h.a});
    }
  }
  return out;
}

std::vector<Side> Moves(const Outline &outline) {
  std::vector<Side> out;
  for (int c = 0; c < 7; c++) {
    const Hold &h = outline[c];
    if (h.c >= 0) continue;
    out.push_back({c, c, h.a});
    out.push_back({c, h.b, c});
  }
  return out;
}

}  // namespace family
