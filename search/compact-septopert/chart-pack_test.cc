#include "chart-pack.h"

#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <vector>

#include "ansi.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "randutil.h"

namespace {

// Decodes as proof/CompactSeptopert/LocalPack.lean does, with the same names.
struct Decoder {
  explicit Decoder(const BitPacker &packer) : rest(packer.bits) {}

  int64_t Nat(int width) {
    const uint64_t value = rest & ((uint64_t{1} << width) - 1);
    rest = rest >> width;
    return (int64_t)value;
  }

  int64_t Num(int width) { return Nat(width) - (int64_t{1} << (width - 1)); }

  std::vector<LeanContact> Contacts(int width) {
    const int num = Nat(4);
    std::vector<LeanContact> list(num);
    std::array<int64_t, 3> sum = {0, 0, 0};
    for (int i = 0; i < num; i++) {
      list[i].inner = Nat(3);
      list[i].outer = Nat(3);
      for (int j = 0; j < 3; j++) {
        list[i].force[j] = i + 1 < num ? Num(width) : -sum[j];
        sum[j] += list[i].force[j];
      }
    }
    return list;
  }

  LeanTree Leaf() {
    LeanTree leaf{.kind = LeanTree::Kind::LEAF};
    const int cb = Nat(5);
    if (Nat(1) == 1) {
      const int width = Nat(5);
      for (int64_t &x : leaf.multipliers) x = Nat(width);
    }
    for (std::vector<LeanContact> &list : leaf.contacts) {
      list = Contacts(cb + 1);
    }

    // The checker needs this.
    const int64_t limit = int64_t{1} << cb;
    for (int64_t x : leaf.multipliers) CHECK(x <= limit);
    for (const std::vector<LeanContact> &list : leaf.contacts) {
      for (const LeanContact &contact : list) {
        for (int64_t x : contact.force) CHECK(std::abs(x) <= limit);
      }
    }
    return leaf;
  }

  LeanTree Tree() {
    if (Nat(1) == 1) return Leaf();
    const int tag = Nat(3);
    LeanTree tree;
    if (tag == 5) {
      tree.kind = LeanTree::Kind::OUTSIDE;
      tree.inequality = Nat(2);
      tree.variable = Nat(3);
    } else {
      tree.kind = LeanTree::Kind::SPLIT;
      tree.axis = tag;
      tree.halves.push_back(Tree());
      tree.halves.push_back(Tree());
    }
    return tree;
  }

  BigInt rest;
};

}  // namespace

static LeanTree Pair(int64_t x, int64_t y, int64_t z) {
  LeanTree leaf{.kind = LeanTree::Kind::LEAF};
  leaf.contacts[0] = {{0, 6, {x, y, z}}, {6, 1, {-x, -y, -z}}};
  return leaf;
}

// Everything is decoded, and gives the same trees.
static void CheckRoundTrip(const std::vector<LeanTree> &trees) {
  BitPacker packer;
  for (const LeanTree &tree : trees) PackTree(tree, &packer);
  Decoder decoder(packer);
  for (const LeanTree &tree : trees) CHECK(decoder.Tree() == tree);
  CHECK(decoder.rest == 0);
}

static void TestPacker() {
  BitPacker packer;
  packer.Put(1, 1);
  packer.Put(0, 3);
  packer.Put(0xab, 8);
  packer.Put(0, 0);
  packer.Put(1, 2);
  CHECK(packer.size == 14);
  CHECK(packer.ToHex() == "0x1ab1");
}

static void TestLeaves() {
  CheckRoundTrip({LeanTree{.kind = LeanTree::Kind::LEAF}});
  CheckRoundTrip({Pair(0, 0, 1)});
  CheckRoundTrip({Pair(5, -3, 0), Pair(0, 0, -1)});

  LeanTree leaf = Pair(1, 2, 3);
  leaf.multipliers = {0, 1000};
  leaf.contacts[1] = {{3, 1, {4, 0, -9}}, {4, 4, {1, 1, 1}},
                      {2, 0, {-5, -1, 8}}};
  CheckRoundTrip({leaf});
  leaf.multipliers = {1, 0};
  CheckRoundTrip({leaf});
}

static void TestPowersOfTwo() {
  // Both signs, stored and not stored.
  for (int e = 0; e < 25; e++) {
    const int64_t x = int64_t{1} << e;
    for (int64_t y : {x - 1, x, x + 1}) {
      CheckRoundTrip({Pair(y, 0, 0)});
      CheckRoundTrip({Pair(-y, 0, 0)});
      LeanTree leaf = Pair(1, 0, 0);
      leaf.multipliers = {y, 0};
      CheckRoundTrip({leaf});
    }
  }
}

static void TestInnerNodes() {
  LeanTree outside{.kind = LeanTree::Kind::OUTSIDE,
                   .inequality = 0, .variable = 2};
  CheckRoundTrip({outside});
  for (int axis = 0; axis < 5; axis++) {
    LeanTree split{.kind = LeanTree::Kind::SPLIT, .axis = axis,
                   .halves = {Pair(7, 8, 9), outside}};
    LeanTree root{.kind = LeanTree::Kind::SPLIT, .axis = 1,
                  .halves = {split, Pair(-1, 0, 2)}};
    CheckRoundTrip({root, outside, split});
  }
}

static LeanTree RandomTree(ArcFour *rc, int depth) {
  auto RandInt = [rc](int n) { return (int)RandTo(rc, n); };
  LeanTree tree;
  const int kind = RandInt(4);
  if (kind == 0) {
    tree.kind = LeanTree::Kind::OUTSIDE;
    tree.inequality = RandInt(4);
    tree.variable = RandInt(5);

  } else if (kind == 1 || depth == 0) {
    tree.kind = LeanTree::Kind::LEAF;
    const int limit = 1 << RandInt(22);
    for (std::vector<LeanContact> &list : tree.contacts) {
      list.resize(RandInt(16));
      std::array<int64_t, 3> sum = {0, 0, 0};
      for (size_t i = 0; i < list.size(); i++) {
        list[i].inner = RandInt(7);
        list[i].outer = RandInt(7);
        for (int j = 0; j < 3; j++) {
          list[i].force[j] = i + 1 < list.size() ?
            RandInt(2 * limit + 1) - limit : -sum[j];
          sum[j] += list[i].force[j];
        }
      }
    }
    if (RandInt(2) == 0) tree.multipliers = {RandInt(limit), RandInt(limit)};

  } else {
    tree.kind = LeanTree::Kind::SPLIT;
    tree.axis = RandInt(5);
    tree.halves.push_back(RandomTree(rc, depth - 1));
    tree.halves.push_back(RandomTree(rc, depth - 1));
  }
  return tree;
}

static void TestRandom() {
  ArcFour rc("chart-pack");
  for (int i = 0; i < 1000; i++) {
    std::vector<LeanTree> trees;
    for (int j = 0; j < 6; j++) trees.push_back(RandomTree(&rc, 5));
    CheckRoundTrip(trees);
  }
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestPacker();
  TestLeaves();
  TestPowersOfTwo();
  TestInnerNodes();
  TestRandom();

  Print("OK\n");
  return 0;
}
