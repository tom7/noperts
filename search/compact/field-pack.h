// Writes charts over a number field for Lean: the trees as digits, and the
// polynomials as arguments of a function in Lean that defines the charts. The
// format of the digits is defined by its decoder, FieldTree.lean:
//
//   split     axis (3 digits), lower half, upper half
//   skip      5 (3), region (3)
//   leaf      6 (3), size w of the numbers (5); the numbers of digits for the
//             sum and for the supports, divided by 8 (8 each); size v (5) and
//             three numbers x + 2^(v-1) (v each), a vector g for the condition
//             that a direction isn't 0; with a mirror, two multipliers (16
//             each); and then for each power of x0 the number of contacts (4),
//             and for each contact inner and outer vertex and three numbers
//             x + 2^(w-1) (w each). The last contact of a power has no numbers:
//             the sum is 0.

#ifndef _COMPACT_FIELD_PACK_H
#define _COMPACT_FIELD_PACK_H

#include <string>

#include "certificate.h"
#include "field-chart.h"

// Aborts if the tree has open boxes or if something doesn't fit the format.
Bits PackFieldTree(const FieldCharts &charts, const FieldChart &chart);

// The file for Lean, with a theorem for each chart. The module defines the
// function: its arguments are v0 and r0 (see FieldLeanForm), the parameters
// times these numbers, the sizes (`Dims`), and the regions. If a region needs
// theta, the function has to know its inequalities, and the last argument is
// `true`. The module's name without the last part is the namespace. If the
// charts are for several solids, the module also has to define `others`, the
// vertices of all solids except the first one; the function has those of the
// first one, and a bound for the coordinates of all of them.
std::string FieldChartsForLean(const std::string &module_name,
                               const std::string &function,
                               const FieldCharts &charts);

#endif
