// The search for the certificate of one cube of solids: a decomposition of
// the half space of odd displacements into cones, with a view for each cone.

#ifndef _NOPERT_DECOMPOSE_H
#define _NOPERT_DECOMPOSE_H

#include <cstdint>
#include <memory>
#include <vector>

#include "cone.h"
#include "family.h"

namespace family {

struct Tree {
  enum class Kind {
    // The cone is only the origin.
    EMPTY,
    // One view serves the cone.
    LEAF,
    // The two parts of the cone on the sides of the hyperplane `cut`.
    CUT,
  };
  Kind kind = Kind::EMPTY;

  View view;
  // One for each ray of the cone, in the order of Cone::Rays.
  std::vector<Motion> motions;

  Row cut = {};
  // The parts cut <= 0 and 0 <= cut.
  std::shared_ptr<const Tree> below, above;

  int leaves = 0;
};
using TreePtr = std::shared_ptr<const Tree>;

struct Certificate {
  // The tree is for the half space 0 <= half.
  Row half = {};
  TreePtr tree;
};

// Deterministic: the result depends only on the arguments. Aborts if no
// decomposition is found.
// The certificate is meant for displacements that move no vertex by more than
// `move`, in the units of the coordinates.
Certificate Decompose(const Center &center, double move);

// The file format, described in proof/checkSeptopertFamilyWithin.lean.
std::vector<uint8_t> Encode(const Certificate &certificate);

}  // namespace family

#endif
