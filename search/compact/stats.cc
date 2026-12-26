#include "stats.h"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <format>
#include <string>
#include <vector>

#include "box.h"
#include "certificate.h"
#include "solid.h"

static constexpr size_t MAX_OPEN_BOXES = 1000;

// The i of CertificateStats::by_rotation.
static int RotationClass(const Box &box) {
  if (box.chart != 0) return -1;
  int largest = 1;
  for (int a = 2; a < NUM_AXES; a++) {
    largest = std::max(largest, std::abs(box.side[a].lo + box.side[a].hi) / 2);
  }
  int i = 0;
  while (largest << (i + 1) < UNIT) i++;
  return i;
}

void CertificateStats::AddLeaf(const Solid &solid, int view_chart,
                               const CertificateLeaf &leaf) {
  LeafCount &count = by_rotation[RotationClass(leaf.box)];
  count.digits += leaf.size;

  switch (leaf.type) {
  case CertificateLeaf::OUTSIDE:
    outside_views++;
    break;

  case CertificateLeaf::HANDLED:
    handled++;
    break;

  case CertificateLeaf::OPEN:
    open++;
    count.open++;
    if (open_boxes.size() < MAX_OPEN_BOXES) {
      open_boxes.emplace_back(view_chart, leaf.box);
    }
    break;

  case CertificateLeaf::WITNESS:
    if (leaf.witness.contacts.empty()) {
      outside_cell++;
      break;
    }
    witnesses++;
    count.witnesses++;
    if (!leaf.witness.multipliers.empty()) with_multipliers++;
    if (IdentityCorner(leaf.box) >= 0) at_identity++;
    // One more, unless the sum is 0 without it.
    supports[(int)leaf.witness.contacts.size() +
             (leaf.witness.BalanceVector() != Int3{0, 0, 0} ? 1 : 0)]++;
    break;
  }
}

int64_t CertificateStats::AddTree(const Solid &solid, int view_chart,
                                  const Box &root, const Bits &tree) {
  BitReader reader(tree);
  ReadTree(solid, root, &reader, [&](const CertificateLeaf &leaf) {
    AddLeaf(solid, view_chart, leaf);
  });
  digits += reader.Position();
  return reader.Position();
}

std::string CertificateStats::Report() const {
  std::string report = std::format(
      "{} leaves ({} with multipliers, {} at the identity), {} outside of "
      "the cell, {} without views, {} handled elsewhere, {} OPEN; {} bits\n",
      witnesses, with_multipliers, at_identity, outside_cell, outside_views,
      handled, open, digits);
  report += "vertices in a witness:";
  for (const auto &[size, num] : supports) {
    report += std::format("  {}: {}", size, num);
  }
  report += "\nby rotation, max |w_i| at the center:\n";
  for (const auto &[i, count] : by_rotation) {
    report += std::format("  {:>8} {:9} leaves {:7} open {:11} bits\n",
                          i < 0 ? "> 1" : std::format("< 1/{}", 1 << i),
                          count.witnesses, count.open, count.digits);
  }
  return report;
}

std::string BoxString(const Box &box) {
  std::string result = std::format("chart {}:", box.chart);
  for (const Interval &side : box.side) {
    result += std::format(" [{:.6g}, {:.6g}]", side.lo / (double)UNIT,
                          side.hi / (double)UNIT);
  }
  return result;
}
