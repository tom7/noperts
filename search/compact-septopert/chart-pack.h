// Packs the trees of the local charts into numbers. The format is defined by
// its decoder, proof/CompactSeptopert/LocalPack.lean.

#ifndef _COMPACT_SEPTOPERT_CHART_PACK_H
#define _COMPACT_SEPTOPERT_CHART_PACK_H

#include <array>
#include <cstdint>
#include <string>
#include <vector>

#include "bignum/big.h"

// The largest power of s for a contact.
inline constexpr int MAX_POWER = 1;

struct LeanContact {
  int inner = 0;
  int outer = 0;
  std::array<int64_t, 3> force = {0, 0, 0};

  bool operator==(const LeanContact &other) const = default;
};

// A tree as the checker in Lean has it (`Tree` in LocalCheck.lean).
struct LeanTree {
  enum class Kind { SPLIT, OUTSIDE, LEAF };
  Kind kind = Kind::LEAF;

  // For SPLIT: the lower and the upper half.
  int axis = 0;
  std::vector<LeanTree> halves;

  // For OUTSIDE: the inequality of the chamber that fails, and the variable
  // that shows it.
  int inequality = 0;
  int variable = 0;

  // For LEAF. The contacts are listed for each power of s, and the sum of the
  // forces in each list is zero.
  std::array<std::vector<LeanContact>, MAX_POWER + 1> contacts;
  std::array<int64_t, 2> multipliers = {0, 0};

  bool operator==(const LeanTree &other) const = default;
};

// Appends numbers of fixed width, the lowest bits first.
struct BitPacker {
  // Aborts if the value doesn't fit.
  void Put(uint64_t value, int width);
  // Like "0x1f".
  std::string ToHex() const;

  BigInt bits;
  int size = 0;
};

// The number `cb` of a leaf: no integer in it is larger than 2^cb, and all of
// those that are stored fit in cb + 1 bits.
int LeafBits(const LeanTree &leaf);

void PackTree(const LeanTree &tree, BitPacker *packer);

#endif
