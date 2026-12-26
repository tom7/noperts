// The certificates of charts, as text.
//
//   chart NAME REGION VIEW_FACE ROTATION_FACE
//
// begins the tree of one chart of the family NAME (see chart-spec.h). The nodes
// follow in preorder:
//
//   split AXIS             halve the box; the lower half is first
//   outside                the views aren't in the chamber
//   leaf L0 L1             the multipliers of g and r g, and then
//   contact I J E  X Y Z   for each contact: inner and outer vertex, the power
//                          of s, and the vector c (see chart.h)

#ifndef _COMPACT_CHART_CERTIFICATE_H
#define _COMPACT_CHART_CERTIFICATE_H

#include <array>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "chart-spec.h"
#include "chart.h"
#include "vec3.h"

struct ChartContact {
  ForcePair pair;
  Int3 c = {0, 0, 0};

  bool operator==(const ChartContact &other) const = default;
};

struct ChartWitness {
  std::vector<ChartContact> contacts;
  std::array<int64_t, 2> multipliers = {0, 0};

  bool operator==(const ChartWitness &other) const = default;
};

struct ChartTree {
  enum class Kind {
    SPLIT,
    OUTSIDE,
    LEAF,
    // Not closed. A certificate doesn't have these.
    OPEN,
  };
  Kind kind = Kind::OPEN;

  // For SPLIT: the lower and the upper half.
  int axis = 0;
  std::vector<ChartTree> halves;

  // For LEAF.
  ChartWitness witness;

  int Count(Kind which) const;

  bool operator==(const ChartTree &other) const = default;
};

struct ChartCertificate {
  std::string family;
  ChartFace face;
  ChartTree tree;
};

std::string ChartCertificatesToString(
    const std::vector<ChartCertificate> &certificates);
// These abort if the input is malformed.
std::vector<ChartCertificate> ParseChartCertificates(
    std::string_view contents);
std::vector<ChartCertificate> ReadChartCertificates(
    const std::string &filename);

#endif
