// The best rigid motion for a displacement in a view, in floating point.

#ifndef _NOPERT_MOTION_LP_H
#define _NOPERT_MOTION_LP_H

#include <array>
#include <vector>

#include "family.h"

namespace family {

// A vertex of the outline against one of its two sides, in one of the solids.
struct Contact {
  int vertex;
  // The inner normal of the side, length 1.
  vec3 normal;
  // The speed of the vertex along the normal is linear in the motion; these
  // are the coefficients. A motion is given by its translation in the picture
  // (in the frame e1, e2) and its angular velocity.
  std::array<double, 5> coeff;
};

// A view with its contacts for the nine samples of the solids of a box.
struct Contacts {
  Contacts(const Solids &solids, const View &view);
  vec3 e1, e2;
  std::vector<Contact> contacts;
};

struct BestMotion {
  // After the displacement and the motion, every contact opens at least at
  // this speed.
  double rate = 0.0;
  std::array<double, 5> motion = {};
  // The dual solution: weights of the contacts, sum 1. The best rate of any
  // displacement is at most the weighted sum of the speeds that it gives to
  // the contacts, plus a constant that is 0 if the bound on the motion does
  // not matter.
  std::vector<double> weight;
};

// The motion with coefficients in [-bound, bound] for which the slowest
// contact opens as fast as possible.
BestMotion FindMotion(const Contacts &contacts, const Vec6 &y, double bound);

// The linear form on displacements given by weights of the contacts.
Vec6 Load(const Contacts &contacts, const std::vector<double> &weight);

}  // namespace family

#endif
