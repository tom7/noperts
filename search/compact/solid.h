// The solid, and what is known about it before the search.
//
// A solid is a text file (solids/*.txt). Each line is a keyword and integers:
//
//   symmetry S3           or "none", or "tetrahedral", or "data": then there
//                         is one view chart and one chart of the quaternion,
//                         and the next keywords describe the group; or
//                         "data-all-charts": the same with all charts, like
//                         "none", and without flips
//   cell A B C K          |(A, B, C) . u| <= K |t|
//   flip_root D           1 or 2, before the next ones; 2 if it is absent
//   flip M0 M1 M2 M3 K    |t (n.m) + u.(M0 n + m x n)| <= K sqrt(D) |n| |t|,
//                         where m = (M1, M2, M3)
//   domain A B C          0 <= A n0 + B n1 + C n2 for the views n
//   supports list         see below; "mask" if this line is absent
//   multiplier_unit K     see below; 1 if this line is absent
//   vertex X Y Z          of any size
//   list                  the vertices that follow are another list, see below
//   region NAME           a set of poses that is handled elsewhere;
//   view A B C              0 <= A + B p + C q
//   rot A0 A1 A2 B          |A0 w0 + A1 w1 + A2 w2| <= B
//   row A B C D0 D1 D2      0 <= A + B p + C q + D0 w0 + D1 w1 + D2 w2
//   golden_frame F1 .. F30  see below, before one of the next two; then the
//   cap S K1 K2             region has no other lines. The numbers of cap and
//   tube S R K1 K2          tube are a/b.
//
// Everything after a # is a comment. A pose is a view n = (1, p, q) and a
// relative rotation with quaternion (t, u); in a region it is (1, w).
//
// The regions cap and tube. The golden frame consists of the vectors
// b1, b2, b3, e2, e3. Each has three coordinates a + b phi, which are given as
// the two integers 2a, 2b, where phi^2 = phi + 1. The vectors b_i are
// orthogonal, e2 = b1 x b3 / |b1|^2 and e3 = b1 x b2 / |b1|^2. Let
//
//   N = n.b1 / |b1|^2,  W1 = n.b2 / |b2|^2,  W2 = n.b3 / |b3|^2,
//   T = W1 e3 + W2 e2,  D = (1, w) (N, -T) = (N + w.T, N w - T - w x T).
//
// (N, T) is the rotation for which two edges are pinned. For the quaternions
// Q = (1, w) and D the coordinates are Q1 = w.b1 / |b1|^2, Q2 = w.e2 / |e2|^2,
// Q3 = w.e3 / |e3|^2, and D1, D2, D3 with the vector part of D instead of w; D0
// is the real part of D. The regions are
//
//   cap:   0 < N,  |W1|, |W2| <= S N,  |Q1| <= K2 S^2,  |Q2|, |Q3| <= K1 S;
//   tube:  0 < N,  0 < W1 <= S N,  |W2| <= R W1,  0 < D0,
//          N^2 |D1| <= K2 W1^2 D0,  N |D2|, N |D3| <= K1 W1 D0.
//
// A box is in such a region if this holds at the corners of its polygon of
// views times its cube of w, where in the last line of the tube, N and W1 are
// from any two corners of the polygon, and not only from the one of D. An
// inequality of numbers a + b phi has to hold with 987/610 and with 1597/987 in
// place of phi. There is only one view chart then.

#ifndef _COMPACT_SOLID_H
#define _COMPACT_SOLID_H

#include <array>
#include <bit>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "bignum/big.h"
#include "golden-region.h"
#include "vec3.h"

// The coordinates of boxes are integers over UNIT.
inline constexpr int UNIT = 1 << 14;

inline constexpr int MAX_VERTICES = 96;

// Bit masks for vertices.
using VertexSet = unsigned __int128;
inline constexpr VertexSet SingleVertex(int s) { return VertexSet{1} << s; }
inline constexpr bool HasVertex(VertexSet set, int s) { return set >> s & 1; }
inline constexpr int NumVerticesIn(VertexSet set) {
  return std::popcount((uint64_t)set) + std::popcount((uint64_t)(set >> 64));
}
// If the coordinates in a file are larger, there are exact_lists, and the
// rounded vertices have coordinates up to this.
inline constexpr int64_t MAX_COORDINATE = 1 << 28;

// The numbers of a flip line.
inline constexpr int64_t MAX_FLIP = 128;

using BigInt3 = std::array<BigInt, 3>;

struct Region {
  std::string name;
  std::vector<Int3> view;
  std::vector<std::array<int64_t, 4>> rot;
  std::vector<std::array<int64_t, 6>> rows;
  // A cap or a tube.
  std::optional<GoldenRegion> golden;
};

struct Solid {
  std::vector<Int3> vertices;

  // With several lists of vertices, a witness must pass the test for each of
  // them. Then it also excludes the poses for all solids whose list is a
  // convex combination: the form of the test is concave in the vertices. This
  // is for solids with irrational vertices. The lists are close together, and
  // the first one (`vertices`) is used where only one is needed. The
  // symmetries are those of the true solid.
  std::vector<std::vector<Int3>> other_lists;

  // Empty if the vertices above are exact. If a coordinate in the file is
  // larger than MAX_COORDINATE, these are all the true lists, and the ones
  // above are the nearest integers for a smaller copy of the solid.
  std::vector<std::vector<BigInt3>> exact_lists;

  // An integer multiplier in a certificate stands for so many units. With large
  // coordinates the multipliers wouldn't fit the format otherwise. It should be
  // about 1/7 of the largest coordinate.
  int64_t multiplier_unit = 1;
  // The true one, if there are exact_lists. (The one above is rounded.)
  BigInt exact_multiplier_unit;

  // How a certificate stores the vertices of a witness: as a mask with a digit
  // for each vertex of the solid, or their number and then their indices, in
  // increasing order. The mask is shorter if there are at most 14 vertices.
  bool support_as_list = false;

  // With symmetries, one only has to exclude the poses in a cell, those
  // whose rotation has the largest trace among the equivalent ones:
  //   |a . u| <= b |t|              for a in cell_axes, b in cell_bounds,
  //   |t (n.m) + u.(m0 n + m x n)| <= k sqrt(d) |n| |t|
  //                                        for (m0, m) in cell_reflections,
  // with k in reflection_bounds (all 1 if that is empty) and d = flip_root.
  // The first ones are for the rotations of the group. An improper symmetry is
  // minus the rotation with the quaternion (m0, m), and m0^2 + |m|^2 is at most
  // k^2 d; for a mirror with the normal m this is a half-turn, and m0 = 0. At
  // the identity only a mirror can have equality, for the view n = m, and only
  // if |m|^2 = k^2 d. So d is 2 for normals like (0, 1, -1), 1 for (1, 0, 0).
  std::vector<Int3> cell_axes;
  std::vector<int64_t> cell_bounds;
  std::vector<std::array<int64_t, 4>> cell_reflections;
  std::vector<int64_t> reflection_bounds;
  int flip_root = 2;

  // The views are the (1, p, q) with p and q in [view_min, 1]. If they are
  // ordered, only q <= p.
  int view_min = -1;
  bool ordered_views = false;
  // Or they are in the polygon 0 <= A + B p + C q for all these rows.
  // (With several view charts, the rows are shifted like the vertices.)
  std::vector<Int3> view_domain;
  // Without symmetries the largest coordinate of the view can also be the
  // second or third: then there are three view charts (see ViewChart).
  int num_view_charts = 3;
  // How many of the four charts of the quaternion are needed (from chart 0).
  int num_rotation_charts = 4;

  std::vector<Region> handled;

  int NumVertices() const { return (int)vertices.size(); }
  int NumMultipliers() const {
    return (int)(cell_axes.size() + cell_reflections.size());
  }
  int64_t ReflectionBound(size_t k) const {
    return reflection_bounds.empty() ? 1 : reflection_bounds[k];
  }
  // With many inequalities, a leaf stores only the multipliers that aren't 0.
  bool SparseMultipliers() const { return NumMultipliers() > 4; }
};

// All lists of vertices, scaled so that the largest coordinate is `size`. This
// is more precise than the rounded vertices: near the identity the margins can
// be less than the error of those.
std::vector<std::vector<Vec3>> ScaledLists(const Solid &solid, double size);

// These abort if the input isn't a solid.
Solid ParseSolid(std::string_view contents);
Solid ReadSolid(const std::string &filename);

// The same solid with cyclically shifted coordinates, so that views whose
// coordinate number c is 1 become views (1, p, q).
Solid ViewChart(const Solid &solid, int c);

// The rotations with |w_i| <= num / den for all i, for all views.
Region CubeRegion(int64_t num, int64_t den);

#endif
