// The definitions of charts over a number field, for the search
// (charts/*.field). One item per line, and everything after a # is a comment.
// An item continues after a comma at the end of a line.
// The values are expressions, separated by commas, with rational numbers,
// theta, the variables x0 .. x4, the names of other expressions, and + - * / ^
// and parentheses. One can divide by monomials with a rational coefficient.
//
//   field D: E            theta^D = E
//   theta X               about this decimal number
//   corner E0, E1, ...    D lines, rational numbers (see field-poly.h)
//   vertex E, E, E        the vertices
//   basis E, E, E         three lines
//   view E, E, E          of all charts (see field-chart.h)
//   quaternion E, E, E, E
//   mirror K: E, E, E     optional
//   parameters N, N; N    the names that the definition in Lean gets as
//                         arguments: those for the view, and those for the
//                         quaternion
//   region NAME: E, ...   none of these are negative in the region
//   N = E                 a name for an expression
//
//   chart NAME            begins a chart. Then there can be:
//   N = E                 names for this chart
//   root LO HI, ...       the root box: five intervals
//   size E                see field-chart.h
//   region NAME: E, ...   a region of this chart
//   use NAME              the chart uses this region from above
//
// The expressions above the charts are evaluated for each chart, so they can
// have names that only the charts define.

#ifndef _COMPACT_FIELD_SPEC_H
#define _COMPACT_FIELD_SPEC_H

#include <string>
#include <string_view>

#include "field-chart.h"

// The trees are open. These abort if the input is malformed.
FieldCharts ParseFieldSpec(std::string_view contents);
FieldCharts ReadFieldSpec(const std::string &filename);

#endif
