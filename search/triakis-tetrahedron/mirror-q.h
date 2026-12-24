// Q = -g for the 12 improper symmetries g of the solid (6 half turns, 6 quarter turns), exact.
#ifndef _NOPERT_MIRROR_Q_H
#define _NOPERT_MIRROR_Q_H
#include <cstdint>
inline constexpr int MIRROR_Q_SIZE = 12;
inline constexpr int64_t MIRROR_Q_DENOM = 1;
inline constexpr bool MIRROR_Q_EXACT = true;
inline constexpr int64_t MIRROR_Q_NUM[MIRROR_Q_SIZE][9] = {
  {-1, 0, 0, 0, 0, -1, 0, -1, 0},
  {-1, 0, 0, 0, 0, 1, 0, 1, 0},
  {1, 0, 0, 0, 0, -1, 0, 1, 0},
  {1, 0, 0, 0, 0, 1, 0, -1, 0},
  {0, -1, 0, -1, 0, 0, 0, 0, -1},
  {0, -1, 0, 1, 0, 0, 0, 0, 1},
  {0, 1, 0, -1, 0, 0, 0, 0, 1},
  {0, 1, 0, 1, 0, 0, 0, 0, -1},
  {0, 0, -1, 0, -1, 0, -1, 0, 0},
  {0, 0, -1, 0, 1, 0, 1, 0, 0},
  {0, 0, 1, 0, -1, 0, 1, 0, 0},
  {0, 0, 1, 0, 1, 0, -1, 0, 0}
};
#endif
