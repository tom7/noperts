// The text file for charts over a number field: the definitions and the trees,
// so it can be checked on its own. One item per line, and everything after a #
// is a comment. Numbers are integers or fractions. With D the degree of the
// field, an element is D numbers, the coefficients of 1, theta, theta^2, ...; a
// polynomial is the number of its terms, and then for each term an element and
// the exponents of x0 .. x4.
//
//   field D R             theta^D is the element R
//   theta X               about this decimal number
//   corner W0 W1 ...      D lines (see field-poly.h)
//   vertex X Y Z          elements
//   solid                 optional: begins the vertices of another solid, in
//                         the same order (more_vertices in field-chart.h)
//   basis X Y Z           three lines
//   factors V Q S         only for Lean: FieldLeanForm in field-chart.h, with
//                         0 or 1 for S
//
//   chart NAME            begins a chart (see field-chart.h)
//   view I P              polynomials, for I = 0, 1, 2
//   quaternion I P        for I = 0 (the scalar part), 1, 2, 3
//   mirror K X Y Z        optional: the vector, and the variable for l1
//   region NAME P         one inequality of a region
//   parameter G NAME P    G is `view` or `quaternion`; only for Lean
//   root LO0 HI0 LO1 ...  the root box
//
// and then the tree in preorder:
//
//   split AXIS            halve the box; the lower half is first
//   skip NAME             the box is in this region
//   leaf L0 L1            the multipliers, and then
//   contact I J E C1 C2 C3   inner and outer vertex, the power of x0, and c

#ifndef _COMPACT_FIELD_CERTIFICATE_H
#define _COMPACT_FIELD_CERTIFICATE_H

#include <string>
#include <string_view>

#include "field-chart.h"

std::string FieldCertificateToString(const FieldCharts &charts);
// These abort if the input is malformed.
FieldCharts ParseFieldCertificate(std::string_view contents);
FieldCharts ReadFieldCertificate(const std::string &filename);

#endif
