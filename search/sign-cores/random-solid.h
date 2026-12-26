// Random solids of a given type, to test the relations and leaves.

#ifndef _SIGN_CORES_RANDOM_SOLID_H
#define _SIGN_CORES_RANDOM_SOLID_H

#include <array>
#include <vector>

#include "algebra.h"
#include "arcfour.h"
#include "solid-type.h"

using Vec = std::array<double, 3>;

double Dot3(const Vec &a, const Vec &b);
Vec Cross3(const Vec &a, const Vec &b);
Vec Minus3(const Vec &a, const Vec &b);

struct Solid {
  std::array<Vec, 7> points;
  std::vector<Vec> normals;

  Vec Basis(int v) const;
  double Value(const AtomKey &k) const;
};

Solid RandomSolid(const SolidType &type, ArcFour *rc);

#endif
