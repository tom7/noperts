// Charts for solids whose vertices are in a number field.
//
// The local charts of chart.h prove that the identity is the only fit in a
// region. These here prove less, namely that no pose is a passage, but they
// also work near other poses where a shadow fits with contact. Such poses form
// curves for some solids, and there every inequality has to vanish exactly, so
// the coordinates have to be exact.
//
// A chart gives the view n and the quaternion q as polynomials in x0 .. x4. A
// leaf of its tree has integer vectors c for some contacts, in a given basis.
// In a contact (i, j, e) the inner vertex i touches the outer vertex j, with
// the weight x0^e. On the box of the leaf:
//
//   for each e the sum of the vectors c is 0;
//   n x c has its maximum over the outer vertices at j;
//   the sum of x0^e (n x c).(N(v_i) - |q|^2 v_j) isn't negative, where N is the
//     matrix of q (|q|^2 times a rotation);
//   for one of the contacts, n x c isn't 0 where x0 > lo0, since the
//     determinant of n, c and a basis vector is positive (or negative) there.
//
// The first three conditions are linear in the vertices, and nothing else
// depends on them. So if a leaf passes the test for several solids, then its
// contacts also work for every solid between these solids.
//
// So no pose of the box with x0 > lo0 is a passage. If the chart has a mirror
// vector m, the pose is in the cell of the solid's symmetries, where
//
//   g = |m|^2 q0^2 |n|^2 - (q0 (n.m) + u.(m x n))^2
//
// isn't negative, with q = (q0, u); then (l0 + l1 x_k) g can be subtracted from
// the sum. Boxes in a region are treated elsewhere: some polynomials aren't
// negative there.
//
// All of this is in one text file (see field-certificate.h).

#ifndef _COMPACT_FIELD_CHART_H
#define _COMPACT_FIELD_CHART_H

#include <array>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

#include "bignum/big.h"
#include "chart-poly.h"
#include "field-poly.h"
#include "vec3.h"

struct FieldContact {
  int inner = 0;
  int outer = 0;
  // The power of x0.
  int power = 0;
  // In the basis.
  Int3 c = {0, 0, 0};

  bool operator==(const FieldContact &other) const = default;
};

inline constexpr int MAX_FIELD_POWER = 1;

struct FieldWitness {
  std::vector<FieldContact> contacts;
  // l0 and l1.
  std::array<int64_t, 2> multipliers = {0, 0};

  bool operator==(const FieldWitness &other) const = default;
};

struct FieldTree {
  enum class Kind {
    SPLIT,
    // In a region.
    SKIP,
    LEAF,
    // Not closed. A certificate doesn't have these.
    OPEN,
  };
  Kind kind = Kind::OPEN;

  // For SPLIT: halve the box, and the lower and the upper half.
  int axis = 0;
  std::vector<FieldTree> halves;

  // For SKIP: the index of the region.
  int region = 0;

  // For LEAF.
  FieldWitness witness;

  int Count(Kind which) const;

  bool operator==(const FieldTree &other) const = default;
};

struct FieldRegion {
  std::string name;
  // None of these are negative.
  std::vector<FieldPoly> inequalities;
};

// What the definition of the chart in Lean gets as arguments: polynomials for
// the view, and for the quaternion. (The rest of the polynomials follow from
// them.)
struct FieldParameter {
  bool of_view = false;
  std::string name;
  FieldPoly value;
};

struct FieldChart {
  std::string name;
  FieldPolyVec view;
  FieldPoly scalar;
  FieldPolyVec rotation;
  std::optional<FieldPolyVec> mirror;
  // The variable k for the second multiplier.
  int multiplier_variable = 2;
  std::vector<FieldRegion> regions;
  std::vector<FieldParameter> parameters;
  ChartBox root;
  // For the search: about the size of the sum in the third condition.
  FieldPoly size;

  FieldTree tree;
};

// The function in Lean that defines a chart gets the parameters times their
// common denominator: v0 for those of the view, and r0 for those of the
// quaternion. It multiplies the view and the quaternion by these numbers, and
// by integers.
struct FieldLeanForm {
  // The view is multiplied by v0 times this.
  int view_factor = 1;
  // The quaternion is multiplied by r0 times this, and by v0 if its formula has
  // parameters of the view too.
  int quaternion_factor = 1;
  bool quaternion_has_view_scale = false;

  bool operator==(const FieldLeanForm &other) const = default;
};

struct FieldCharts {
  Field field;
  FieldLeanForm lean_form;
  // Constants.
  std::vector<FieldPolyVec> vertices;
  // If the solid is only known to be between several solids, then these are the
  // vertices of the others, in the same order. The leaves have to pass the test
  // for each of them. The search for the contacts only uses the first solid.
  std::vector<std::vector<FieldPolyVec>> more_vertices;
  std::array<FieldPolyVec, 3> basis;
  std::vector<FieldChart> charts;

  // c1 b1 + c2 b2 + c3 b3
  FieldPolyVec InBasis(const Int3 &c) const;
  // `vertices` and `more_vertices`.
  std::vector<std::vector<FieldPolyVec>> AllVertices() const;
};

// The common denominator of the parameters for the view (v0), or of those for
// the quaternion (r0).
BigInt ParameterScale(const std::vector<FieldParameter> &parameters,
                      bool of_view);

// |q|^2
FieldPoly NormSquared(const FieldChart &chart);
// N(v)
FieldPolyVec Turn(const FieldChart &chart, const FieldPolyVec &v);
// The inequality of the cell. The chart has to have a mirror.
FieldPoly CellInequality(const FieldChart &chart);

// For the last condition above: +-(n x c).b, for one of the basis vectors.
struct FieldDirection {
  // Of the contacts with the smallest power of x0 in the witness.
  int contact = 0;
  int basis = 0;
  int sign = 1;
};
std::optional<FieldDirection> FindDirection(const FieldCharts &charts,
                                            const FieldChart &chart,
                                            const ChartBox &box,
                                            const FieldWitness &witness);

// The first region that the box is in.
std::optional<int> FindRegion(const Field &field, const FieldChart &chart,
                              const ChartBox &box);

// The exact test of a leaf, from the definitions.
bool TestFieldLeaf(const FieldCharts &charts, const FieldChart &chart,
                   const ChartBox &box, const FieldWitness &witness);

#endif
