// The exact local charts, as local.cc writes them to cert/*.txt.

#ifndef _COMPACT_SEPTOPERT_LOCAL_CERT_H
#define _COMPACT_SEPTOPERT_LOCAL_CERT_H

#include <array>
#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "bignum/big.h"
#include "bignum/polynomial.h"

// The variables of a chart, in the order that the files use.
inline constexpr std::array<const char *, 5> CHART_VARIABLES = {
  "s", "x1", "x2", "a", "b",
};

struct Interval {
  BigRat lo, hi;
};

using ChartBox = std::array<Interval, 5>;

// The lower and the upper half.
std::pair<ChartBox, ChartBox> SplitBox(const ChartBox &box, int axis);

using PolyVec = std::array<Polynomial, 3>;

Polynomial Dot(const PolyVec &a, const PolyVec &b);

// The inner vertex must not be beyond the outer one, in a direction that is
// a multiple of s^power.
struct ForcePair {
  int inner = 0;
  int outer = 0;
  int power = 0;
};

struct Contact {
  // Index into LocalChart::pairs.
  int pair = 0;
  std::array<int64_t, 3> force = {0, 0, 0};
};

struct ChartTree {
  enum class Kind {
    // Not in the chamber.
    OUTSIDE,
    LEAF,
    SPLIT,
  };
  Kind kind = Kind::OUTSIDE;

  // For LEAF. There is one multiplier for each of LocalChart::mult.
  std::vector<Contact> contacts;
  std::vector<int64_t> multipliers;

  // For SPLIT.
  int axis = 0;
  std::unique_ptr<ChartTree> low, high;
};

struct LocalChart {
  // The family, then one digit for each of the next three fields.
  std::string name;
  // 1: the view offset is at most the rotation's size; 2: the other way.
  int region = 0;
  // The face of the square of view offsets, in region 2.
  int view_face = 0;
  // The face of the cube of rotations: twice the axis, plus 1 if negative.
  int rotation_face = 0;

  ChartBox root;
  PolyVec view;
  // The vector part of the quaternion; the scalar part is 1.
  PolyVec rotation;
  // Polynomials that aren't negative on the poses that matter.
  std::vector<Polynomial> mult;
  std::vector<ForcePair> pairs;
  ChartTree tree;
};

// These abort if the input is malformed.
std::vector<LocalChart> ParseLocalCharts(std::string_view contents);
std::vector<LocalChart> ReadLocalCharts(std::string_view filename);

#endif
