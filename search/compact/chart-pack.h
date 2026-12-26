// Packs the trees of charts into digits, and writes them for Lean. The format
// is defined by its decoder, LocalPack.lean:
//
//   split     0, axis (3 digits), lower half, upper half
//   outside   0, 5 (3), inequality (2), variable (3)
//   leaf      1, size b of the numbers (5), then
//             0, or 1, width w (5) and the two multipliers (w each), divided
//             by the solid's unit; then for each power of s the number of contacts (4), and for each contact
//             inner and outer vertex and three numbers x + 2^b (b + 1 each).
//             The last contact of a power has no numbers: the sum is 0.
//
// The digits for a vertex are enough for the largest number of a vertex.

#ifndef _COMPACT_CHART_PACK_H
#define _COMPACT_CHART_PACK_H

#include <cstdint>
#include <string>
#include <vector>

#include "certificate.h"
#include "chart-certificate.h"
#include "chart-spec.h"
#include "chart.h"
#include "solid.h"

// The number b of a leaf: no integer in it is larger than 2^b, and those that
// are stored fit in b + 1 digits. The multipliers count for the unit.
int LeafBits(const ChartWitness &witness, int64_t unit);

// The chart is needed for the boxes outside of the chamber. Aborts if the tree
// has open boxes or if something doesn't fit the format.
void PackChartTree(const Chart &chart, const ChartTree &tree, Bits *out);

// The file for Lean: a theorem for each structure of tests (`lean` in
// chart-spec.h), with a field for each family, region and view face, which has
// all of its rotation faces. The module has the solid; it is something like
// CompactSeptopert.Septopert, and its first part is the namespace.
std::string ChartsForLean(const std::string &module_name,
                          const std::string &solid_name, const Solid &solid,
                          const std::vector<ChartFamily> &families,
                          const std::vector<ChartCertificate> &certificates);

#endif
