#include "chart-pack.h"

#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <string>
#include <vector>

#include "ansi.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "certificate.h"
#include "chart-certificate.h"
#include "chart-poly.h"
#include "chart-spec.h"
#include "chart.h"
#include "randutil.h"
#include "solid.h"

namespace {
// Decodes as LocalPack.lean does, with the same names.
struct Decoder {
  Decoder(const Bits &digits, int vertices)
      : reader(digits), bits(std::bit_width((uint64_t)vertices - 1)) {}

  int64_t Nat(int width) { return (int64_t)reader.Get(width); }
  int64_t Num(int width) { return Nat(width) - (int64_t{1} << (width - 1)); }

  ChartWitness Leaf() {
    ChartWitness witness;
    const int cb = (int)Nat(5);
    // The checker needs this.
    const int64_t limit = int64_t{1} << cb;
    if (Nat(1) == 1) {
      const int width = (int)Nat(5);
      for (int64_t &x : witness.multipliers) {
        x = Nat(width);
        CHECK(x <= limit);
      }
    }
    for (int power = 0; power <= MAX_POWER; power++) {
      const int num = (int)Nat(4);
      Int3 sum = {0, 0, 0};
      for (int i = 0; i < num; i++) {
        ChartContact contact;
        contact.pair.inner = (int)Nat(bits);
        contact.pair.outer = (int)Nat(bits);
        contact.pair.power = power;
        for (int j = 0; j < 3; j++) {
          contact.c[j] = i + 1 < num ? Num(cb + 1) : -sum[j];
          sum[j] += contact.c[j];
          CHECK(std::abs(contact.c[j]) <= limit);
        }
        witness.contacts.push_back(contact);
      }
    }
    return witness;
  }

  ChartTree Tree() {
    ChartTree tree;
    if (Nat(1) == 1) {
      tree.kind = ChartTree::Kind::LEAF;
      tree.witness = Leaf();
      return tree;
    }
    const int tag = (int)Nat(3);
    if (tag == 5) {
      tree.kind = ChartTree::Kind::OUTSIDE;
      Nat(2);
      CHECK(Nat(3) < NUM_VARIABLES);
      return tree;
    }
    tree.kind = ChartTree::Kind::SPLIT;
    tree.axis = tag;
    tree.halves.push_back(Tree());
    tree.halves.push_back(Tree());
    return tree;
  }

  BitReader reader;
  int bits = 0;
};
}  // namespace

static ChartTree Leaf(const ChartWitness &witness) {
  return ChartTree{.kind = ChartTree::Kind::LEAF, .witness = witness};
}

static ChartWitness Pair(int64_t x, int64_t y, int64_t z) {
  ChartWitness witness;
  witness.contacts = {{{0, 6, 0}, {x, y, z}}, {{6, 1, 0}, {-x, -y, -z}}};
  return witness;
}

static void CheckRoundTrip(const Chart &chart, const ChartTree &tree) {
  Bits digits;
  PackChartTree(chart, tree, &digits);
  Decoder decoder(digits, (int)chart.vertices.size());
  CHECK(decoder.Tree() == tree);
  CHECK(decoder.reader.Position() == digits.Size());
}

static Chart SomeChart(const std::string &solid, const std::string &family) {
  return MakeChart(
      ReadSolid("solids/" + solid + ".txt"),
      GetChartFamily(ReadChartFamilies("charts/" + solid + ".txt"), family),
      {.region = 1});
}

static void TestLeafBits() {
  CHECK(LeafBits(Pair(1, 0, 0), 1) == 1);
  // The largest number is stored, and doesn't fit; or only its negative.
  CHECK(LeafBits(Pair(4, 0, 0), 1) == 3);
  CHECK(LeafBits(Pair(-4, 0, 0), 1) == 2);
  CHECK(LeafBits(Pair(5, 0, 0), 1) == 3);
}

static void TestLeaves() {
  const Chart chart = SomeChart("septopert", "A1");
  // Both signs, stored and not stored.
  for (int e = 0; e < 25; e++) {
    const int64_t x = int64_t{1} << e;
    for (int64_t y : {x - 1, x, x + 1}) {
      CheckRoundTrip(chart, Leaf(Pair(y, 0, 0)));
      CheckRoundTrip(chart, Leaf(Pair(-y, 0, 0)));
      ChartWitness witness = Pair(1, 0, 0);
      witness.multipliers = {y, 0};
      CheckRoundTrip(chart, Leaf(witness));
    }
  }
}

// More vertices than in the Septopert, with random trees.
static ChartTree RandomTree(ArcFour *rc, int vertices, int depth) {
  auto RandInt = [rc](int n) { return (int)RandTo(rc, n); };
  if (depth > 0 && RandInt(3) > 0) {
    ChartTree tree = {.kind = ChartTree::Kind::SPLIT, .axis = RandInt(5)};
    tree.halves.push_back(RandomTree(rc, vertices, depth - 1));
    tree.halves.push_back(RandomTree(rc, vertices, depth - 1));
    return tree;
  }

  ChartWitness witness;
  const int limit = 1 << RandInt(22);
  for (int power = 0; power <= MAX_POWER; power++) {
    const int num = RandInt(16);
    Int3 sum = {0, 0, 0};
    for (int i = 0; i < num; i++) {
      ChartContact contact;
      contact.pair = {RandInt(vertices), RandInt(vertices), power};
      for (int j = 0; j < 3; j++) {
        contact.c[j] = i + 1 < num ? RandInt(2 * limit + 1) - limit : -sum[j];
        sum[j] += contact.c[j];
      }
      witness.contacts.push_back(contact);
    }
  }
  if (RandInt(2) == 0) witness.multipliers = {RandInt(limit), RandInt(limit)};
  return Leaf(witness);
}

static void TestRandom() {
  ArcFour rc("chart-pack");
  const Chart chart = SomeChart("septopert", "A1");
  const Chart larger = SomeChart("tetoct", "M");
  CHECK(chart.vertices.size() == 7);
  for (int i = 0; i < 500; i++) {
    CheckRoundTrip(chart, RandomTree(&rc, 7, 5));
    CheckRoundTrip(
        larger, RandomTree(&rc, (int)larger.vertices.size(), 5));
  }
}

// Boxes outside of the chamber.
static void TestOutside() {
  const Chart chart = SomeChart("septopert", "M");
  ChartTree tree = {.kind = ChartTree::Kind::SPLIT, .axis = VAR_X2};
  tree.halves.push_back(ChartTree{.kind = ChartTree::Kind::OUTSIDE});
  tree.halves.push_back(Leaf(Pair(1, 2, 3)));
  CheckRoundTrip(chart, tree);
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestLeafBits();
  TestLeaves();
  TestRandom();
  TestOutside();

  Print("OK\n");
  return 0;
}
