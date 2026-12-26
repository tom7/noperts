// Cuts the tree of a certificate into parts of limited size.
//
// Lean checks the parts separately, so it can do them in parallel. Reading a
// tree also takes time and memory proportional to the square of its size.

#ifndef _COMPACT_TREE_PARTS_H
#define _COMPACT_TREE_PARTS_H

#include <cstdint>
#include <vector>

#include "certificate.h"
#include "solid.h"

// A node above the parts, or a part.
struct PartNode {
  // The axis of the split, or -1 for a part.
  int axis = -1;
  // The two halves, as indices of nodes.
  int low = -1, high = -1;

  // Only for a part: its tree, and the number of leaves in it.
  Bits tree;
  int leaves = 0;

  bool IsPart() const { return axis < 0; }
};

// The parts are the largest subtrees with at most max_digits binary digits
// (or a single leaf). Node 0 is the root, and the parts are in the order of
// the certificate. This aborts if the tree is incomplete, if it has open
// boxes, or if anything but zeros follows it.
std::vector<PartNode> CutTree(const Solid &solid, const RootTree &root,
                              int64_t max_digits);

#endif
