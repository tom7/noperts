// The solids of the family of the Septopert, boxes of such solids, and their
// outlines.
//
// A solid of the family has seven vertices and the symmetry of a triangular
// pyramid, here the permutations of the three coordinates:
//   0, 1, 2 = (a, b, b), (b, a, b), (b, b, a)
//   3, 4, 5 = (c, d, d), (d, c, d), (d, d, c)
//   6       = (h, h, h)
// We work near the Septopert Classic. Up to similarity there are three
// parameters (x, y, z).

#ifndef _NOPERT_FAMILY_H
#define _NOPERT_FAMILY_H

#include <array>
#include <compare>
#include <cstdint>
#include <optional>
#include <vector>

#include "yocto-math.h"

namespace family {

using Int = __int128;
using vec3 = yocto::vec<double, 3>;

// Six numbers: a displacement of the vertices 1 and 4 (three coordinates
// each), or a linear form on such displacements. See Displacement.
using Form = std::array<int64_t, 6>;
using Ray = std::array<Int, 6>;
using Vec6 = std::array<double, 6>;

// About one diameter of the solids, in the units of their coordinates.
inline constexpr double DIAMETER = 1.8e8;

// The function a[0] + a[1] t_0 + a[2] t_1 + a[3] t_2.
using Affine = std::array<Int, 4>;
using Affine3 = std::array<Affine, 3>;

using Center = std::array<int, 3>;

// The 49 cubes that the theorem is about have these centers and half side 16.
const std::vector<Center> &Centers();

// The parameters with |x - center[0]| <= radius[0], and so on.
struct Box {
  Center center;
  std::array<int, 3> radius;
  auto operator<=>(const Box &other) const = default;
};

// The lower and the upper half, for one of the parameters.
std::array<Box, 2> Halves(const Box &box, int axis);

// Some of the 49 cubes have interior points in the box.
bool MeetsCubes(const Box &box);

// The solids of a box, as affine functions of |t_0|, |t_1|, |t_2| <= 1.
struct Solids {
  explicit Solids(const Box &box);
  // The vertices.
  std::array<Affine3, 7> x;
  // The solids at the center (first) and at the eight corners, divided by
  // DIAMETER.
  std::array<std::array<vec3, 7>, 9> samples;
};

// The value of t[axis] for one of the nine samples.
double SampleAt(int sample, int axis);

// The displacements considered here are odd under the mirror that exchanges
// the last two coordinates (and the vertices 1 and 2, 4 and 5). Every odd
// displacement becomes one that fixes the vertices 0, 3 and 6 when a rigid
// motion is subtracted; then the vertices 1 and 4 determine it. This is the
// displacement of the vertex v.
template <class T>
std::array<T, 3> Displacement(const std::array<T, 6> &y, int v) {
  switch (v) {
  case 1: return {y[0], y[1], y[2]};
  case 2: return {-y[0], -y[2], -y[1]};
  case 4: return {y[3], y[4], y[5]};
  case 5: return {-y[3], -y[5], -y[4]};
  default: return {T(0), T(0), T(0)};
  }
}

using ViewDir = std::array<int64_t, 3>;

// A vertex c and a side from a to b.
struct Side {
  int c, a, b;
};

// How the outline catches a vertex: as the corner between the vertices a and
// b of the outline (c = -1), or inside the triangle a, b, c.
struct Hold {
  int a = 0, b = 0, c = -1;
  auto operator<=>(const Hold &other) const = default;
};
using Outline = std::array<Hold, 7>;

// A view of all solids in a box, with the same outline for all of them.
struct View {
  ViewDir dir;
  // The vertices of the outline, counterclockwise.
  std::vector<int> rim;
  Outline outline;
};

// nullopt if the outline cannot be shown to be constant on the box.
std::optional<View> MakeView(const Solids &solids, const ViewDir &dir);

// The vertex c is to the left of the side from a to b, for each of these.
std::vector<Side> Lefts(const Outline &outline);
// The sides at the corners.
std::vector<Side> Moves(const Outline &outline);

// a x b, for vectors of constants or affine functions.
Affine3 Cross(const ViewDir &w, const Affine3 &v);
Affine3 Edge(const Solids &solids, int a, int b);

}  // namespace family

#endif
