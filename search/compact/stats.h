// Counts the leaves of a certificate.

#ifndef _COMPACT_STATS_H
#define _COMPACT_STATS_H

#include <array>
#include <cstdint>
#include <map>
#include <string>
#include <vector>

#include "certificate.h"
#include "solid.h"

struct LeafCount {
  int64_t witnesses = 0;
  int64_t open = 0;
  int64_t digits = 0;
};

struct CertificateStats {
  int64_t witnesses = 0;
  int64_t with_multipliers = 0;
  int64_t outside_views = 0;
  int64_t outside_cell = 0;
  int64_t at_identity = 0;
  int64_t handled = 0;
  int64_t open = 0;
  // Of the whole trees.
  int64_t digits = 0;
  // By the number of vertices in the witness.
  std::map<int, int64_t> supports;

  // By the size of the rotation: the leaves whose center (1, w) has
  // 2^-(i+1) <= max |w_i| < 2^-i, and for i = -1 those in other charts.
  std::map<int, LeafCount> by_rotation;

  // The first open boxes, with their view charts.
  std::vector<std::pair<int, Box>> open_boxes;

  // The solid must be the one of the view chart.
  void AddLeaf(const Solid &solid, int view_chart,
               const CertificateLeaf &leaf);
  // Adds the leaves and the digits of a tree. Returns its number of digits.
  int64_t AddTree(const Solid &solid, int view_chart, const Box &root,
                  const Bits &tree);

  std::string Report() const;
};

std::string BoxString(const Box &box);

#endif
