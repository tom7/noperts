// Decomposes the space of displacements and the box of solids: a tree with a
// rule at each leaf.

#ifndef _NOPERT_DECOMPOSE_H
#define _NOPERT_DECOMPOSE_H

#include <memory>
#include <vector>

#include "cone.h"
#include "family.h"
#include "rule.h"

namespace family {

struct Tree;
using TreePtr = std::shared_ptr<const Tree>;

struct Tree {
  enum class Kind {
    // One rule serves the cone.
    LEAF,
    // The hyperplane cut = 0 divides the cone.
    CUT,
    // The two halves of the box have their own trees and rules.
    HALVES,
    // There is no solid of the 49 cubes in the box.
    OUTSIDE,
  };
  Kind kind = Kind::OUTSIDE;

  // LEAF
  int rule = -1;
  std::vector<Ray> rays;

  // CUT: `below` is the part cut <= 0. HALVES: `below` is the lower half.
  Form cut = {};
  int axis = 0;
  TreePtr below, above;
  // HALVES: the rules for the leaves of the halves.
  std::shared_ptr<const std::vector<Rule>> below_rules, above_rules;
};

struct Certificate {
  Box box;
  std::vector<Rule> rules;
  // One tree for each of the orthants of the half space 0 <= y[0]. The bit
  // k - 1 of the index says that 0 <= y[k].
  std::vector<TreePtr> trees;
};

// The result depends only on the box. Aborts if no decomposition is found.
Certificate Decompose(const Box &box);

int NumLeaves(const TreePtr &tree);

}  // namespace family

#endif
