// A combinatorial type of convex solids with seven vertices.

#ifndef _SIGN_CORES_SOLID_TYPE_H
#define _SIGN_CORES_SOLID_TYPE_H

#include <cstdint>
#include <utility>
#include <vector>

// The 21 pairs of vertices a < b, in lexicographic order. Edge e stands for
// the vector x_a - x_b.
inline constexpr int NUM_EDGES = 21;
std::pair<int, int> EdgeEnds(int e);
// The edge {a, b} and the sign s with x_a - x_b = s * (vector of the edge).
std::pair<int, int> EdgeIndex(int a, int b);

struct SolidType {
  // From the list of vertex sets of the faces. With `flip`, the opposite one
  // of the two orientations.
  SolidType(int number, const std::vector<std::vector<int>> &faces, bool flip);

  int number = 0;
  // The vertices of each face, counterclockwise as seen from outside.
  std::vector<std::vector<int>> cycles;
  // The vertex set of each face.
  std::vector<uint8_t> masks;

  int NumFaces() const { return (int)cycles.size(); }
  bool Contains(int face, int v) const { return (masks[face] >> v) & 1; }
  bool ContainsEdge(int face, int e) const;

  // The sign of det(x_q - x_p, x_r - x_p, N) for three vertices of the face.
  int Orientation(int face, int p, int q, int r) const;
  // The sign of det(e1, e2, N) for two edges in the face, if the type forces
  // it. It doesn't for the opposite sides of a quadrilateral, and then
  // the result is 2.
  int EdgeOrientation(int face, int e1, int e2) const;
  // The edge that two faces share, or -1.
  int SharedEdge(int s, int t) const;

  // The silhouette when exactly the faces of the mask face the viewer, or
  // empty if their boundary isn't a single cycle.
  std::vector<int> Silhouette(uint32_t front) const;
};

// The types that the sign cores prove, by their number in SevenTypes.lean.
SolidType GetSolidType(int number, bool flip);

#endif
