// The solids of the family of the Septopert, cubes of such solids, and the
// inequalities that a certificate claims, exactly as the Lean checker
// (proof/MinimalityExtra/FamilyCubeCheck.lean, FamilyCubeMargin.lean) tests
// them.
//
// A solid of the family has seven vertices and the symmetry of a triangular
// pyramid, here the permutations of the three coordinates:
//   0, 1, 2 = (a, b, b), (b, a, b), (b, b, a)
//   3, 4, 5 = (c, d, d), (d, c, d), (d, d, c)
//   6       = (h, h, h)
// We work near the Septopert Classic. Up to similarity there are three
// parameters; a cube of solids has a center (x, y, z) and half side 16, and
// its solids are the affine image of |t_0|, |t_1|, |t_2| <= 1.

#ifndef _NOPERT_FAMILY_H
#define _NOPERT_FAMILY_H

#include <array>
#include <cstdint>
#include <optional>
#include <vector>

#include "yocto-math.h"

namespace family {

using Int = __int128;
using vec3 = yocto::vec<double, 3>;

// Six numbers: a displacement of the vertices 1 and 4 (three coordinates
// each), or a linear form on such displacements. See Displacement.
using Row = std::array<int64_t, 6>;
using Ray = std::array<Int, 6>;
using Vec6 = std::array<double, 6>;

// About one diameter of the solids, in the units of their coordinates.
inline constexpr double DIAMETER = 1.8e8;

// The function a[0] + a[1] t_0 + a[2] t_1 + a[3] t_2.
using Affine = std::array<Int, 4>;
using Affine3 = std::array<Affine, 3>;

using Center = std::array<int, 3>;

// The centers of the 49 cubes, `centres` in the Lean file.
const std::vector<Center> &Centers();

struct Cube {
  explicit Cube(const Center &center);
  // The vertices.
  std::array<Affine3, 7> x;
  // The solids at the center (first) and at the eight corners, diameter
  // about 1.
  std::array<std::array<vec3, 7>, 9> solids;
};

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

// A view of all solids in a cube, with the same outline for all of them.
struct View {
  ViewDir dir;
  // The vertices of the outline, counterclockwise.
  std::vector<int> rim;
  // normal[j]: the inner normal, in the picture, of the side from rim[j] to
  // the next vertex.
  std::vector<Affine3> normal;
  // For every vertex, how it is caught, in the encoding of the file format:
  // 343 + a + 7 b: a vertex of the outline between b and a.
  // a + 7 b + 49 c: inside the triangle a, b, c.
  std::array<int, 7> hold;
};

// nullopt if the outline cannot be shown to be constant on the cube.
std::optional<View> MakeView(const Cube &cube, const ViewDir &dir);

// The infinitesimal rigid motion with the angular velocity
// 2^e (w[0], w[1], w[2]) and the velocity 2^g (w[3], w[4], w[5]); it is meant
// for 2^k times a displacement.
struct Motion {
  int k = 0, e = 0, g = 0;
  std::array<int64_t, 6> w = {};
};

// The bounds of a view for displacements that move every vertex by at most
// `move`, in the units of the coordinates.
struct Margins {
  double move = 0.0;
  // The largest number b for which the outline is stable: no vertex crosses a
  // side if all vertices move by at most b in the picture.
  double stable = 0.0;
  // For every vertex of the outline (in the order of View::rim), a bound for
  // the length of the side to the next vertex, times the length of the view.
  std::vector<double> side;
  double view_length = 0.0;
};

Margins MakeMargins(const Cube &cube, const View &view, double move);

// A linear form that is positive on the cone of the rays (if there is one that
// is easy to find), and its length.
struct Height {
  Ray form = {};
  double length = 0.0;
};
Height MakeHeight(const std::vector<Ray> &rays);

// The displacement y, followed by the motion, moves every vertex of the
// outline strictly into the outline, for all solids of the cube: that is, to
// the inner side of its two sides. This holds after all terms of higher order
// are taken into account, if no vertex moves by more than `drift` in the
// picture. (Doubles with a safety factor; Lean repeats the test in integers.)
bool MotionWorksFor(const Cube &cube, const View &view, const Margins &margins,
                    const Height &height, double drift, const Ray &y,
                    const Motion &motion);

}  // namespace family

#endif
