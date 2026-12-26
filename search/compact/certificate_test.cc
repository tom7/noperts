#include "certificate.h"

#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "box.h"
#include "solid.h"

static void TestBits() {
  Bits bits;
  bits.Put(5, 3);
  bits.Put(0x1234, 16);
  bits.Put(0, 7);
  CHECK(bits.Size() == 26);
  CHECK(bits.Hex() == "0x91a5");

  const Bits copy = Bits::FromHex(bits.Hex());
  BitReader reader(copy);
  CHECK(reader.Get(3) == 5);
  CHECK(reader.Get(16) == 0x1234);
  CHECK(reader.Get(20) == 0);
  CHECK(reader.Position() == 39);
}

static void TestWidth() {
  CHECK(SignedWidth(0) == 1);
  CHECK(SignedWidth(-1) == 1);
  CHECK(SignedWidth(1) == 2);
  CHECK(SignedWidth(-8) == 4);
  CHECK(SignedWidth(8) == 5);
}

// A split with a leaf of each kind.
static void TestTree() {
  for (int num_vertices : {7, 8, 14, 64}) {
    Solid solid;
    solid.vertices.assign(num_vertices, Int3{0, 0, 0});
    solid.cell_axes = {{1, 1, 1}};
    solid.cell_mirrors = {{0, 1, -1}};

    const Witness plain = {
      .contacts = {{0, {3, -4, 1}}, {num_vertices - 1, {0, 2, 0}}},
      .balance = 5};
    CHECK(plain.BalanceVector() == (Int3{-3, 2, -1}));
    Witness other = plain;
    other.multipliers = {-100, 7};
    other.slope = 9;

    Bits tree;
    tree.Put(1, KIND_DIGITS);
    PutLeaf(num_vertices, plain, &tree);
    CHECK(tree.Size() == KIND_DIGITS + LeafSize(num_vertices, plain));
    tree.Put(4, KIND_DIGITS);
    PutLeaf(num_vertices, other, &tree);
    CHECK(tree.Size() == 2 * KIND_DIGITS + LeafSize(num_vertices, plain) +
          LeafSize(num_vertices, other));
    tree.Put(0, KIND_DIGITS);
    PutHandled(3, &tree);
    tree.Put(0, KIND_DIGITS);
    PutHandled(OPEN_BOX, &tree);
    PutOutsideViews(&tree);

    std::vector<CertificateLeaf> leaves;
    BitReader reader(tree);
    const Box root = RootBox(solid, 1);
    ReadTree(solid, root, &reader, [&](const CertificateLeaf &leaf) {
      leaves.push_back(leaf);
    });
    CHECK(reader.Position() == tree.Size());
    CHECK(leaves.size() == 5);
    CHECK(leaves[0].type == CertificateLeaf::WITNESS);
    CHECK(leaves[0].box == root.Halves(1).first);
    CHECK(leaves[0].witness.multipliers.empty());
    CHECK(leaves[0].witness.contacts.size() == 2);
    CHECK(leaves[0].witness.contacts[1].vertex == num_vertices - 1);
    CHECK(leaves[1].witness.multipliers == other.multipliers);
    CHECK(leaves[1].witness.slope == 9);
    CHECK(leaves[1].witness.BalanceVector() == plain.BalanceVector());
    CHECK(leaves[2].type == CertificateLeaf::HANDLED);
    CHECK(leaves[2].region == 3);
    CHECK(leaves[3].type == CertificateLeaf::OPEN);
    CHECK(leaves[4].type == CertificateLeaf::OUTSIDE);
    CHECK(leaves[4].depth == 4);
  }
}

int main(int argc, char **argv) {
  ANSI::Init();
  TestBits();
  TestWidth();
  TestTree();
  Print("OK\n");
  return 0;
}
