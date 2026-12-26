// An exact check of the local charts in cert/*.txt.
//
// It is independent of the programs that make and convert them: it has its own
// reader and shares nothing with chart.h, local.cc or local-cert.h. (All use
// the rationals and polynomials of cc-lib or GMP.)

#ifndef _COMPACT_SEPTOPERT_EXACT_CHECK_H
#define _COMPACT_SEPTOPERT_EXACT_CHECK_H

#include <array>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

using SolidVertices = std::array<std::array<int64_t, 3>, 7>;

struct CheckResult {
  int charts = 0;
  int leaves = 0;
  // Boxes that aren't in the chamber n0 >= n1 >= n2 >= -n0 of the views.
  int outside = 0;
  // Descriptions of everything that is wrong.
  std::vector<std::string> errors;
};

// If there are no errors: for every chart in the file and every pose x in the
// interior of a box of its tree, where the view n(x) is in the interior of the
// chamber and the polynomials MULT aren't negative, the solid with the rotation
// w(x) (the vector part of a quaternion with scalar part 1) does not fit
// strictly inside its own shadow along n(x), with any translation.
//
// Not checked: that the root boxes cover the neighbourhoods of the special
// views (cover.cc tests this), and that n, w and MULT are the intended
// polynomials (mklocal.cc compares them with those of the Lean proof).
CheckResult CheckLocalCharts(const SolidVertices &vertices,
                             std::string_view contents);

#endif
