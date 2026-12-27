#include "solid-type.h"

#include <algorithm>
#include <bit>
#include <cstdint>
#include <map>
#include <set>
#include <utility>
#include <vector>

#include "base/logging.h"

std::pair<int, int> EdgeEnds(int e) {
  for (int a = 0; a < 7; a++) {
    if (e < 6 - a) return {a, a + 1 + e};
    e -= 6 - a;
  }
  LOG(FATAL) << "Not an edge.";
}

std::pair<int, int> EdgeIndex(int a, int b) {
  if (a > b) return {EdgeIndex(b, a).first, -1};
  int e = 0;
  for (int i = 0; i < a; i++) e += 6 - i;
  return {e + (b - a - 1), 1};
}

SolidType::SolidType(int number, const std::vector<std::vector<int>> &faces,
                     bool flip) : number(number) {
  for (const std::vector<int> &face : faces) {
    uint8_t m = 0;
    for (int v : face) m |= 1 << v;
    masks.push_back(m);
  }

  // Order the vertices of each face along its sides: two vertices are joined
  // by a side if another face contains both.
  for (int t = 0; t < (int)faces.size(); t++) {
    auto IsSide = [&](int a, int b) {
        for (int s = 0; s < (int)faces.size(); s++)
          if (s != t && Contains(s, a) && Contains(s, b)) return true;
        return false;
      };
    std::vector<int> cycle = {faces[t][0]};
    while (cycle.size() < faces[t].size()) {
      bool found = false;
      for (int v : faces[t]) {
        if (std::find(cycle.begin(), cycle.end(), v) == cycle.end() &&
            IsSide(cycle.back(), v)) {
          cycle.push_back(v);
          found = true;
          break;
        }
      }
      CHECK(found) << "Not a polyhedron.";
    }
    CHECK(IsSide(cycle.back(), cycle[0]));
    cycles.push_back(cycle);
  }

  // Orient the faces so that neighbors run along their common side in opposite
  // directions.
  auto Runs = [&](int t, int a, int b) {
      const std::vector<int> &c = cycles[t];
      for (int i = 0; i < (int)c.size(); i++)
        if (c[i] == a && c[(i + 1) % c.size()] == b) return true;
      return false;
    };
  std::vector<bool> done(faces.size(), false);
  if (flip) std::reverse(cycles[0].begin(), cycles[0].end());
  done[0] = true;
  for (int round = 0; round < (int)faces.size(); round++) {
    for (int t = 0; t < (int)faces.size(); t++) {
      if (!done[t]) continue;
      for (int s = 0; s < (int)faces.size(); s++) {
        if (done[s] || SharedEdge(s, t) < 0) continue;
        const auto &[a, b] = EdgeEnds(SharedEdge(s, t));
        if (Runs(s, a, b) == Runs(t, a, b))
          std::reverse(cycles[s].begin(), cycles[s].end());
        done[s] = true;
      }
    }
  }
}

bool SolidType::ContainsEdge(int face, int e) const {
  const auto &[a, b] = EdgeEnds(e);
  return Contains(face, a) && Contains(face, b);
}

int SolidType::Orientation(int face, int p, int q, int r) const {
  const std::vector<int> &c = cycles[face];
  int ip = -1, iq = -1, ir = -1;
  for (int i = 0; i < (int)c.size(); i++) {
    if (c[i] == p) ip = i;
    if (c[i] == q) iq = i;
    if (c[i] == r) ir = i;
  }
  CHECK(ip >= 0 && iq >= 0 && ir >= 0);
  if (ip == iq || iq == ir || ip == ir) return 0;
  const int n = c.size();
  return (iq - ip + n) % n < (ir - ip + n) % n ? 1 : -1;
}

int SolidType::EdgeOrientation(int face, int e1, int e2) const {
  if (e1 == e2) return 0;
  const auto &[a, b] = EdgeEnds(e1);
  const auto &[c, d] = EdgeEnds(e2);
  // det(a - b, c - d, N) is a sum of two orientations.
  const int s1 = Orientation(face, b, a, c);
  const int s2 = Orientation(face, b, a, d);
  // a - b against c - b, minus a - b against d - b.
  if (s1 == s2) return s1 == 0 ? 0 : 2;
  return s1 - s2 > 0 ? 1 : -1;
}

int SolidType::SharedEdge(int s, int t) const {
  if (s == t) return -1;
  const uint8_t both = masks[s] & masks[t];
  if (std::popcount(both) != 2) return -1;
  const int a = std::countr_zero(both);
  const int b = std::countr_zero((uint8_t)(both & (both - 1)));
  return EdgeIndex(a, b).first;
}

std::vector<int> SolidType::Silhouette(uint32_t front) const {
  std::map<int, int> next;
  int num_sides = 0;
  for (int t = 0; t < NumFaces(); t++) {
    if (!((front >> t) & 1)) continue;
    const std::vector<int> &c = cycles[t];
    for (int i = 0; i < (int)c.size(); i++) {
      const int a = c[i];
      const int b = c[(i + 1) % c.size()];
      bool rim = false;
      for (int s = 0; s < NumFaces(); s++)
        if (!((front >> s) & 1) && Contains(s, a) && Contains(s, b)) rim = true;
      if (!rim) continue;
      num_sides++;
      next[a] = b;
    }
  }
  if (num_sides < 3 || (int)next.size() != num_sides) return {};
  std::vector<int> cycle;
  int v = next.begin()->first;
  do {
    cycle.push_back(v);
    if (!next.contains(v)) return {};
    v = next[v];
  } while (v != cycle[0] && (int)cycle.size() <= num_sides);
  if ((int)cycle.size() != num_sides) return {};
  return cycle;
}

SolidType GetSolidType(int number, bool flip) {
  // In the numbering of the faces that each type's Lean files use.
  static const std::map<int, std::vector<std::vector<int>>> faces = {
    {2, {{0, 1, 2}, {0, 1, 3, 4}, {0, 2, 3, 5}, {1, 2, 4, 6}, {2, 5, 6},
         {3, 4, 5, 6}}},
    {8, {{0, 1, 2, 3}, {0, 1, 4}, {0, 2, 4, 5}, {1, 3, 6}, {1, 4, 6},
         {2, 3, 5, 6}, {4, 5, 6}}},
    {9, {{0, 1, 2}, {0, 1, 3, 4}, {0, 2, 5, 6}, {0, 4, 6}, {1, 2, 3},
         {2, 3, 5}, {3, 4, 5, 6}}},
    {16, {{0, 2, 3, 5}, {1, 3, 5, 6}, {0, 2, 4}, {0, 3, 6}, {0, 4, 6},
          {1, 4, 5}, {1, 4, 6}, {2, 4, 5}}},
    {18, {{0, 1, 4}, {0, 1, 5}, {0, 3, 4}, {0, 3, 5, 6}, {1, 2, 4, 5},
          {2, 4, 6}, {2, 5, 6}, {3, 4, 6}}},
    {20, {{0, 1, 3, 5}, {0, 1, 6}, {0, 2, 5}, {0, 2, 6}, {1, 3, 4},
          {1, 4, 6}, {2, 4, 5, 6}, {3, 4, 5}}},
    {21, {{0, 1, 4}, {0, 1, 5}, {0, 2, 5, 6}, {0, 4, 6}, {1, 3, 4},
          {1, 3, 5}, {2, 3, 4, 6}, {2, 3, 5}}},
    {24, {{0, 1, 2}, {0, 1, 6}, {0, 2, 5}, {0, 3, 4, 5}, {0, 4, 6},
          {1, 2, 6}, {2, 3, 5}, {2, 3, 6}, {3, 4, 6}}},
    {29, {{0, 1, 2}, {0, 1, 5}, {0, 2, 3}, {0, 3, 5}, {1, 2, 4},
          {1, 4, 5, 6}, {2, 3, 4}, {3, 4, 6}, {3, 5, 6}}},
  };
  CHECK(faces.contains(number)) << "No faces for type " << number;
  return SolidType(number, faces.at(number), flip);
}
