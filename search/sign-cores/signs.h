// Sets of signs, and what is known about products and sums of real numbers
// when only their signs are known.
//
// A set of signs is a mask of the three bits below. The knowledge about a
// number is the set of the signs that are excluded.

#ifndef _SIGN_CORES_SIGNS_H
#define _SIGN_CORES_SIGNS_H

#include <cstdint>

inline constexpr int NEG = 1;
inline constexpr int ZERO = 2;
inline constexpr int POS = 4;
inline constexpr int ALL_SIGNS = 7;

// The mask of the sign s, one of -1, 0, 1.
inline constexpr int SignBit(int s) { return 1 << (s + 1); }

// The set of the negated signs.
inline constexpr int Negate(int m) {
  return (m & ZERO) | ((m & NEG) << 2) | ((m & POS) >> 2);
}

inline constexpr int Scale(int s, int m) {
  return s < 0 ? Negate(m) : m;
}

// The signs excluded for x * y, when ex and ey are excluded for x and y.
inline constexpr int ExcludedProduct(int ex, int ey) {
  int allowed = 0;
  for (int s = -1; s <= 1; s++)
    for (int r = -1; r <= 1; r++)
      if (!(ex & SignBit(s)) && !(ey & SignBit(r)))
        allowed |= SignBit(s * r);
  return ALL_SIGNS & ~allowed;
}

// The signs excluded for x, when ey is excluded for y and exy for x * y.
inline constexpr int ExcludedFactor(int exy, int ey) {
  int excluded = 0;
  for (int s = -1; s <= 1; s++) {
    bool possible = false;
    for (int r = -1; r <= 1; r++)
      if (!(ey & SignBit(r)) && !(exy & SignBit(s * r))) possible = true;
    if (!possible) excluded |= SignBit(s);
  }
  return excluded;
}

// The signs excluded for x * x and, from those of a square, for x.
inline constexpr int ExcludedSquare(int ex) {
  int allowed = 0;
  for (int s = -1; s <= 1; s++)
    if (!(ex & SignBit(s))) allowed |= SignBit(s * s);
  return ALL_SIGNS & ~allowed;
}
inline constexpr int ExcludedRoot(int exx) {
  int excluded = 0;
  for (int s = -1; s <= 1; s++)
    if (exx & SignBit(s * s)) excluded |= SignBit(s);
  return excluded;
}

// A sum is zero. `common` is excluded for every other term, and `nonzero` says
// that some other term is not zero. The signs excluded for the last term.
inline constexpr int ExcludedTerm(int common, bool nonzero) {
  int excluded = 0;
  if (common & NEG) excluded |= nonzero ? (ZERO | POS) : POS;
  if (common & POS) excluded |= nonzero ? (ZERO | NEG) : NEG;
  return excluded;
}

#endif
