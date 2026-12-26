// Packs the trees of charts into digits, and writes them for Lean. The format
// is defined by its decoder, LocalPack.lean:
//
//   split     0, axis (3 digits), lower half, upper half
//   outside   0, 5 (3), inequality (2), variable (3)
//   leaf      1, size b of the numbers (5), then
//             0, or 1, width w (5) and the two multipliers (w each); then for
//             each power of s the number of contacts (4), and for each contact
//             inner and outer vertex and three numbers x + 2^b (b + 1 each).
//             The last contact of a power has no numbers: the sum is 0.
//
// The digits for a vertex are enough for the largest number of a vertex.

#ifndef _COMPACT_CHART_PACK_H
#define _COMPACT_CHART_PACK_H

#include <string>
#include <vector>

#include "certificate.h"
#include "chart-certificate.h"
#include "chart-spec.h"
#include "chart.h"
#include "solid.h"

// The number b of a leaf: no integer in it is larger than 2^b, and those that
// are stored fit in b + 1 digits.
int LeafBits(const ChartWitness &witness);

// The chart is needed for the boxes outside of the chamber. Aborts if the tree
// has open boxes or if something doesn't fit the format.
void PackChartTree(const Chart &chart, const ChartTree &tree, Bits *out);

// The theorems of Lean: one for each family, region and view face, with all of
// its rotation faces. The definitions of the families (`Spec`) are included,
// for comparison.
std::string ChartsForLean(const Solid &solid,
                          const std::vector<ChartFamily> &families,
                          const std::vector<ChartCertificate> &certificates);

#endif
