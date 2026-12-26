#include "tree-parts.h"

#include <cstdint>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "box.h"
#include "certificate.h"
#include "solid.h"
#include "stats.h"

namespace {

// A node of the whole tree, with its place among the digits.
struct Subtree {
  int axis = -1;
  int low = -1, high = -1;
  int64_t begin = 0, end = 0;
  int leaves = 0;
};

struct Cutter {
  const Solid &solid;
  const Bits &digits;
  const int64_t max_digits = 0;
  BitReader reader;
  std::vector<Subtree> subtrees;
  std::vector<PartNode> nodes;

  Cutter(const Solid &solid, const Bits &digits, int64_t max_digits) :
    solid(solid), digits(digits), max_digits(max_digits), reader(digits) {}

  // Returns the index of the subtree.
  int Read(const Box &box) {
    const int index = (int)subtrees.size();
    subtrees.emplace_back();
    Subtree tree = {.begin = reader.Position()};
    CHECK(tree.begin < digits.Size()) << "The tree is incomplete.";

    BitReader ahead = reader;
    const int kind = (int)ahead.Get(KIND_DIGITS);
    if (kind < NUM_AXES) {
      reader.Get(KIND_DIGITS);
      tree.axis = kind;
      const auto &[low, high] = box.Halves(kind);
      tree.low = Read(low);
      tree.high = Read(high);
      tree.leaves = subtrees[tree.low].leaves + subtrees[tree.high].leaves;

    } else {
      ReadTree(solid, box, &reader, [&](const CertificateLeaf &leaf) {
        CHECK(leaf.type != CertificateLeaf::OPEN)
          << "The certificate has an open box: " << BoxString(leaf.box);
        tree.leaves++;
      });
    }

    tree.end = reader.Position();
    subtrees[index] = tree;
    return index;
  }

  // Returns the index of the node.
  int Cut(int subtree) {
    const Subtree &tree = subtrees[subtree];
    const int index = (int)nodes.size();
    nodes.emplace_back();
    if (tree.axis < 0 || tree.end - tree.begin <= max_digits) {
      nodes[index].leaves = tree.leaves;
      for (int64_t i = tree.begin; i < tree.end; i++) {
        nodes[index].tree.Put(i < digits.Size() && digits[i] ? 1 : 0, 1);
      }

    } else {
      const int low = Cut(tree.low);
      const int high = Cut(tree.high);
      nodes[index].axis = tree.axis;
      nodes[index].low = low;
      nodes[index].high = high;
    }
    return index;
  }
};

}  // namespace

std::vector<PartNode> CutTree(const Solid &solid, const RootTree &root,
                              int64_t max_digits) {
  Cutter cutter(solid, root.tree, max_digits);
  cutter.Read(RootBox(solid, root.rotation_chart));
  for (int64_t i = cutter.reader.Position(); i < root.tree.Size(); i++) {
    CHECK(!root.tree[i]) << "There are digits after the tree.";
  }
  cutter.Cut(0);
  return std::move(cutter.nodes);
}
