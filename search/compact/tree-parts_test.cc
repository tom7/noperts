#include "tree-parts.h"

#include <algorithm>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "box.h"
#include "certificate.h"
#include "solid.h"

// Puts the digits of the subtree together again.
static void Rebuild(const std::vector<PartNode> &nodes, int index,
                    Bits *out) {
  const PartNode &node = nodes[index];
  if (node.IsPart()) {
    out->Append(node.tree);
    return;
  }
  out->Put(node.axis, KIND_DIGITS);
  Rebuild(nodes, node.low, out);
  Rebuild(nodes, node.high, out);
}

static void TestCertificate() {
  const Solid solid = ReadSolid("solids/septopert.txt");
  const std::vector<RootTree> roots = ReadCertificate("test-certificate.txt");
  for (const RootTree &root : roots) {
    int num_leaves = 0;
    int64_t largest_leaf = 0;
    BitReader reader(root.tree);
    ReadTree(solid, RootBox(solid, root.rotation_chart), &reader,
             [&](const CertificateLeaf &leaf) {
      num_leaves++;
      largest_leaf = std::max(largest_leaf, (int64_t)leaf.size);
    });

    for (int64_t max_digits : {1, 100, 1000, 10000, 1000000}) {
      const std::vector<PartNode> nodes = CutTree(solid, root, max_digits);
      int num_parts = 0, leaves = 0;
      for (const PartNode &node : nodes) {
        if (!node.IsPart()) continue;
        num_parts++;
        leaves += node.leaves;
        CHECK(node.leaves > 0);
        CHECK(node.tree.Size() <= std::max(max_digits, largest_leaf));
      }
      CHECK(leaves == num_leaves);
      CHECK((int)nodes.size() == 2 * num_parts - 1);
      if (max_digits == 1) {
        CHECK(num_parts == num_leaves);
      }
      if (max_digits == 1000000) {
        CHECK(num_parts == 1);
      }

      Bits tree;
      Rebuild(nodes, 0, &tree);
      CHECK(tree.Hex() == root.tree.Hex());
    }
  }
}

// A tree that ends with zeros, which a hexadecimal number doesn't have.
static void TestLastZeros() {
  const Solid solid = ReadSolid("solids/septopert.txt");
  RootTree root;
  root.tree.Put(3, KIND_DIGITS);
  PutHandled(1, &root.tree);
  PutHandled(0, &root.tree);
  const int64_t size = root.tree.Size();
  root.tree = Bits::FromHex(root.tree.Hex());
  CHECK(root.tree.Size() < size);

  const std::vector<PartNode> nodes = CutTree(solid, root, 1);
  CHECK(nodes.size() == 3);
  CHECK(nodes[0].axis == 3);
  CHECK(nodes[nodes[0].high].tree.Size() == HANDLED_SIZE);
  Bits tree;
  Rebuild(nodes, 0, &tree);
  CHECK(tree.Size() == size);
}

int main(int argc, char **argv) {
  ANSI::Init();
  TestCertificate();
  TestLastZeros();
  Print("OK\n");
  return 0;
}
