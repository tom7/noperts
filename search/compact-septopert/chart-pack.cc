#include "chart-pack.h"

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <format>
#include <string>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"

// Instead of an axis: the box is outside of the chamber.
static constexpr int OUTSIDE_TAG = 5;

void BitPacker::Put(uint64_t value, int width) {
  CHECK(width >= 0 && width < 64 && value >> width == 0) << value <<
    " doesn't fit in " << width << " bits.";
  bits = std::move(bits) + (BigInt(value) << size);
  size += width;
}

std::string BitPacker::ToHex() const {
  return std::format("0x{}", bits.ToString(16));
}

int LeafBits(const LeanTree &leaf) {
  int64_t max_abs = 1, max_stored = 0;
  for (int64_t x : leaf.multipliers) max_abs = std::max(max_abs, x);
  for (const std::vector<LeanContact> &list : leaf.contacts) {
    for (size_t i = 0; i < list.size(); i++) {
      for (int64_t x : list[i].force) {
        max_abs = std::max(max_abs, std::abs(x));
        // The last one isn't stored.
        if (i + 1 < list.size()) max_stored = std::max(max_stored, x);
      }
    }
  }

  const int bits = std::bit_width((uint64_t)(max_abs - 1));
  // The range of the stored numbers is [-2^bits, 2^bits).
  return max_stored == int64_t{1} << bits ? bits + 1 : bits;
}

static void PackLeaf(const LeanTree &leaf, BitPacker *packer) {
  const int bits = LeafBits(leaf);
  packer->Put(bits, 5);

  const auto &[l0, l1] = leaf.multipliers;
  CHECK(l0 >= 0 && l1 >= 0);
  const bool has_multipliers = l0 > 0 || l1 > 0;
  packer->Put(has_multipliers ? 1 : 0, 1);
  if (has_multipliers) {
    const int width = std::bit_width((uint64_t)std::max(l0, l1));
    packer->Put(width, 5);
    packer->Put(l0, width);
    packer->Put(l1, width);
  }

  for (const std::vector<LeanContact> &list : leaf.contacts) {
    packer->Put(list.size(), 4);
    std::array<int64_t, 3> sum = {0, 0, 0};
    for (size_t i = 0; i < list.size(); i++) {
      const LeanContact &contact = list[i];
      packer->Put(contact.inner, 3);
      packer->Put(contact.outer, 3);
      for (int j = 0; j < 3; j++) {
        sum[j] += contact.force[j];
        // The decoder computes the last force from the sum.
        if (i + 1 < list.size()) {
          packer->Put(contact.force[j] + (int64_t{1} << bits), bits + 1);
        }
      }
    }
    CHECK(sum[0] == 0 && sum[1] == 0 && sum[2] == 0) <<
      "The sum of the forces isn't zero.";
  }
}

void PackTree(const LeanTree &tree, BitPacker *packer) {
  switch (tree.kind) {
  case LeanTree::Kind::SPLIT:
    CHECK(tree.axis >= 0 && tree.axis < 5 && tree.halves.size() == 2);
    packer->Put(0, 1);
    packer->Put(tree.axis, 3);
    for (const LeanTree &half : tree.halves) PackTree(half, packer);
    break;

  case LeanTree::Kind::OUTSIDE:
    packer->Put(0, 1);
    packer->Put(OUTSIDE_TAG, 3);
    packer->Put(tree.inequality, 2);
    packer->Put(tree.variable, 3);
    break;

  case LeanTree::Kind::LEAF:
    packer->Put(1, 1);
    PackLeaf(tree, packer);
    break;
  }
}
