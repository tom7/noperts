// The 11 nontrivial rotations of the tetrahedral group, exact.
#ifndef _NOPERT_SYMMETRY_NEIGHBORS_H
#define _NOPERT_SYMMETRY_NEIGHBORS_H
#include <cstdint>
inline constexpr int NUM_SYMMETRY_NEIGHBORS = 11;
inline constexpr int64_t SYMMETRY_NEIGHBOR_DENOM = 1;
inline constexpr bool SYMMETRY_NEIGHBOR_EXACT = true;
inline constexpr int64_t SYMMETRY_NEIGHBOR_NUM[NUM_SYMMETRY_NEIGHBORS][9] = {
  {1, 0, 0, 0, -1, 0, 0, 0, -1},
  {-1, 0, 0, 0, 1, 0, 0, 0, -1},
  {-1, 0, 0, 0, -1, 0, 0, 0, 1},
  {0, 1, 0, 0, 0, 1, 1, 0, 0},
  {0, 1, 0, 0, 0, -1, -1, 0, 0},
  {0, -1, 0, 0, 0, 1, -1, 0, 0},
  {0, -1, 0, 0, 0, -1, 1, 0, 0},
  {0, 0, 1, 1, 0, 0, 0, 1, 0},
  {0, 0, 1, -1, 0, 0, 0, -1, 0},
  {0, 0, -1, 1, 0, 0, 0, -1, 0},
  {0, 0, -1, -1, 0, 0, 0, 1, 0}
};
#endif
