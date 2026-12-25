// eight-face-nopert: the polytope with eight faces of MinimalityExtra.eightFaceNopertNormals, 12 vertices, no symmetry, 4 charts, views in the octant roots 0..3.
#ifndef _NOPERT_SOLID_H
#define _NOPERT_SOLID_H

// Only certificate leaves that also exclude the fits with contact (../common/solve5d.cc).
#define SOLID_STRICT_LEAVES

#include "matrix-table.h"
#include "model-vertices.h"

namespace solid {

// The vertices are exact.
inline constexpr bool kModelExact = true;

// The 5D search's charts are 0..kMaxChart (chart 3 is a fixed table in
// Lean).
inline constexpr int kMaxChart = 3;
inline constexpr bool kFivefold = false;

// No icosahedral prune (the symmetry is only C5), no half-turn prune and no
// tie leaves.
inline constexpr MatrixTable kSymmetryNeighbors{};
inline constexpr MatrixTable kHalfTurnGroup{};
inline constexpr MatrixTable kTieHalfTurns{};

// No bridge contacts (contacts5d::PoolParams::bridge_ratio's default).
inline constexpr double kBridgeRatio = 0;

// The view triangle is in root 0; geom5d::OuterDyadicTriangle does not check
// that the enlarged triangle stays in the octant (the certificates over one
// that leaves it fail, and are kept over the exact triangle).
inline constexpr bool kOuterTriangleInRoot = true;

// geom5d::OuterDyadicTriangle measures the triangle by the differences of
// its corners rounded to double (as #231's search did; the others take exact
// differences).
inline constexpr bool kTriangleSizeInDouble = false;

}  // namespace solid

#endif
