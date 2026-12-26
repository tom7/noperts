// The certificate of a chart: a tree of boxes for each of its roots.

#ifndef _SEVEN_FACES_CERTIFICATE_H
#define _SEVEN_FACES_CERTIFICATE_H

#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <vector>

#include "bignum/big.h"
#include "chart.h"
#include "exact-leaf.h"

struct Tree {
  enum class Type { SPLIT, SMALL, LEAF };
  Type type = Type::SMALL;

  // For SPLIT.
  int axis = 0;
  std::unique_ptr<Tree> low, high;

  // For LEAF.
  Leaf leaf;

  int NumLeaves() const;
  int Depth() const;
};

struct Certificate {
  std::string chart;
  // One for each root of the chart.
  std::vector<std::unique_ptr<Tree>> trees;
};

// The text format has a line for each node, in prefix order.
std::string CertificateToString(const Certificate &certificate);
// Aborts if the text is not a certificate.
Certificate ParseCertificate(std::string_view text);

// A number with the lowest digits first.
struct Bits {
  void Put(uint64_t value, int width);
  void Append(const Bits &other);

  BigInt value = BigInt(0);
  int64_t size = 0;
};

// The format of `readTree` in proof/CompactSevenFaces/Check.lean.
Bits PackTree(const Tree &tree);

#endif
