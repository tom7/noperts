// Chooses the axes of a tree of boxes by rollout.
//
// Policy 0 looks one step ahead: it splits the axis whose halves have the best
// margins. Policy L + 1 tries every axis, and takes the one for which policy L
// needs the fewest digits for the two halves. All sizes are remembered, so the
// trees of the simpler policies share their work.

#ifndef _COMPACT_ROLLOUT_H
#define _COMPACT_ROLLOUT_H

#include <array>
#include <cstddef>
#include <cstdint>
#include <unordered_map>

#include "box.h"
#include "certificate.h"
#include "leaf-search.h"
#include "solid.h"

struct RolloutOptions {
  // The policy.
  int level = 1;
  // Boxes at this depth aren't split. If they can't be closed, they stay open.
  int max_depth = 40;
  // The same for all boxes once so many boxes have been looked at.
  int64_t max_boxes = INT64_MAX;
};

inline constexpr int MAX_ROLLOUT_LEVEL = 3;

// Why boxes stayed open.
struct OpenBoxes {
  // The linear program has no positive margin, so there is no witness.
  int64_t no_witness = 0;
  // There is a margin, but no witness was found with numbers and contacts that
  // fit into the format.
  int64_t not_rounded = 0;
  // The linear program couldn't be solved, or not well enough to know if there
  // is a margin. This says nothing about the box.
  int64_t solver_failed = 0;

  void Add(const OpenBoxes &other) {
    no_witness += other.no_witness;
    not_rounded += other.not_rounded;
    solver_failed += other.solver_failed;
  }
};

class Rollout {
 public:
  // The solid must outlive the object.
  Rollout(const Solid &solid, const RolloutOptions &options);

  // The tree for the box, which is at this depth of the whole tree. Forgets
  // the boxes of the previous call.
  Bits MakeTree(const Box &box, int depth);

  // For the last call.
  int64_t NumBoxes() const { return (int64_t)boxes.size(); }
  bool OutOfBudget() const { return NumBoxes() >= options.max_boxes; }

  const OpenBoxes &Open() const { return open; }

  const LeafSearch &Leaves() const { return leaf_search; }

 private:
  struct Info {
    bool closed = false;
    bool solver_failed = false;
    bool positive = false;
    // For policy 0; at most a small number.
    float margin = 0.0f;
    // The digits of the tree, and the first axis, for each policy. The axis is
    // -1 if this isn't known yet.
    std::array<float, MAX_ROLLOUT_LEVEL + 1> size = {};
    std::array<int8_t, MAX_ROLLOUT_LEVEL + 1> axis = {-1, -1, -1, -1};
  };

  struct BoxHash {
    size_t operator()(const Box &box) const;
  };

  const Info &GetInfo(const Box &box);
  // An axis shorter than the longest one divided by max_ratio isn't split.
  static bool CanSplit(const Box &box, int axis, double max_ratio);
  double TreeSize(const Box &box, int level, int depth);
  int FindAxis(const Box &box, int level, int depth);
  void WriteTree(const Box &box, int depth, Bits *out);

  const Solid &solid;
  const RolloutOptions options;
  LeafSearch leaf_search;
  OpenBoxes open;
  std::unordered_map<Box, Info, BoxHash> boxes;
};

// The parts of the tree that don't need a choice.
//
// If nothing has to be proved for the box, writes the leaf and returns true.
bool PutTrivialLeaf(const Solid &solid, const Box &box, Bits *out);

#endif
