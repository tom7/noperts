// Regions around the poses where two edges are pinned, for solids with
// coordinates in Z[phi]. The definition of `cap` and `tube` is in solid.h. The
// test is exact: all numbers are a + b phi, phi^2 = phi + 1.

#ifndef _COMPACT_GOLDEN_REGION_H
#define _COMPACT_GOLDEN_REGION_H

#include <cstdint>
#include <vector>

#include "bignum/big.h"
#include "vec3.h"

struct Golden {
  // a + b phi
  BigRat a, b;

  Golden() {}
  explicit Golden(const BigRat &a) : a(a) {}
  Golden(const BigRat &a, const BigRat &b) : a(a), b(b) {}
};

Golden operator+(const Golden &x, const Golden &y);
Golden operator-(const Golden &x, const Golden &y);
Golden operator*(const Golden &x, const Golden &y);
bool operator==(const Golden &x, const Golden &y);

// Whether x is (strictly) positive at two rational numbers around phi. Then it
// is at phi.
bool NonNegative(const Golden &x);
bool Positive(const Golden &x);

struct GoldenRegion {
  enum Kind { CAP, TUBE };
  Kind kind = CAP;

  // b1, b2, b3, e2, e3, and b1 / |b1|^2 and so on.
  std::vector<Vec<Golden>> frame, dual;
  // S, K1, K2, and R for a tube.
  BigRat size, linear, quadratic, slope;

  // The 30 integers of a line `golden_frame`.
  void SetFrame(const std::vector<int64_t> &numbers);

  // The convex hull of `views` times the convex hull of `rotations` (w in the
  // quaternion (1, w)) is in the region. The condition is sufficient.
  bool Contains(const std::vector<Vec<BigRat>> &views,
                const std::vector<Vec<BigRat>> &rotations) const;

 private:
  bool CapContains(const std::vector<Vec<Golden>> &views,
                   const std::vector<Vec<Golden>> &rotations) const;
  bool TubeContains(const std::vector<Vec<Golden>> &views,
                    const std::vector<Vec<Golden>> &rotations) const;
};

#endif
