// Boxes of poses.
//
// The view is n = (1, p, q). The quaternion (t, u) is in one of four charts:
// its largest coordinate is 1, and the others are x, y, z. In chart 0 it is
// (1, x, y, z); in chart i + 1, u[i] is 1 and t takes its place: (x, 1, y, z)
// has t = x, u = (1, y, z), and so on. A box is a product of five intervals.
// All coordinates are integers over UNIT.

#ifndef _COMPACT_BOX_H
#define _COMPACT_BOX_H

#include <algorithm>
#include <array>
#include <utility>
#include <vector>

#include "bignum/big.h"
#include "solid.h"
#include "vec3.h"

inline constexpr int NUM_AXES = 5;
inline constexpr int NUM_VIEW_CORNERS = 4;
inline constexpr int NUM_ROTATION_CORNERS = 8;

struct Interval {
  int lo = 0, hi = 0;
  int Width() const { return hi - lo; }
  bool operator==(const Interval &other) const = default;
};

struct Box {
  // The chart of the quaternion, 0 to 3.
  int chart = 0;
  // For p, q, x, y, z.
  std::array<Interval, NUM_AXES> side;

  // The lower and the upper half.
  std::pair<Box, Box> Halves(int axis) const {
    std::pair<Box, Box> halves = {*this, *this};
    const int middle = (side[axis].lo + side[axis].hi) / 2;
    halves.first.side[axis].hi = middle;
    halves.second.side[axis].lo = middle;
    return halves;
  }

  int WidestAxis() const {
    int widest = 0;
    for (int a = 1; a < NUM_AXES; a++) {
      if (side[a].Width() > side[widest].Width()) widest = a;
    }
    return widest;
  }

  bool operator==(const Box &other) const = default;
};

inline Box RootBox(const Solid &solid, int chart) {
  const Interval view = {solid.view_min * UNIT, UNIT};
  const Interval all = {-UNIT, UNIT};
  return Box{.chart = chart, .side = {view, view, all, all, all}};
}

// The box has no views of the domain, except perhaps some that are also in
// another box.
inline bool OutsideViews(const Solid &solid, const Box &box) {
  for (const Int3 &a : solid.view_domain) {
    // At the best corner.
    const int64_t largest = a[0] * UNIT +
      std::max(a[1] * box.side[0].lo, a[1] * box.side[0].hi) +
      std::max(a[2] * box.side[1].lo, a[2] * box.side[1].hi);
    if (largest < 0) return true;
  }
  return solid.ordered_views && box.side[0].hi <= box.side[1].lo &&
    box.side[1].lo < UNIT;
}

// The convex hull of these (p, q) contains all views of the box that are in
// the domain. If the box meets the diagonal p = q of an ordered domain, two
// corners can move onto it.
inline std::array<std::array<int, 2>, NUM_VIEW_CORNERS>
ViewCorners(const Solid &solid, const Box &box) {
  const auto &[p0, p1] = box.side[0];
  const auto &[q0, q1] = box.side[1];
  if (solid.ordered_views) {
    if (p0 <= q0 && q1 <= p1) return {{{q0, q0}, {p1, q0}, {q1, q1}, {p1, q1}}};
    if (q0 <= p0 && p1 <= q1) return {{{p0, q0}, {p1, q0}, {p0, p0}, {p1, p1}}};
  }
  return {{{p0, q0}, {p1, q0}, {p0, q1}, {p1, q1}}};
}

// The quaternion (t, u0, u1, u2) at a corner of the box, 0 to 7.
inline std::array<int, 4> RotationCorner(const Box &box, int corner) {
  std::array<int, 4> quat = {UNIT, 0, 0, 0};
  for (int i = 0; i < 3; i++) {
    const Interval &side = box.side[2 + i];
    quat[1 + i] = (corner >> i & 1) ? side.hi : side.lo;
  }
  if (box.chart > 0) std::swap(quat[0], quat[box.chart]);
  return quat;
}

// The corner of the box that is the identity, or -1.
inline int IdentityCorner(const Box &box) {
  if (box.chart != 0) return -1;
  for (int r = 0; r < NUM_ROTATION_CORNERS; r++) {
    const std::array<int, 4> quat = RotationCorner(box, r);
    if (quat[1] == 0 && quat[2] == 0 && quat[3] == 0) return r;
  }
  return -1;
}

// The least value of A + B p + C q + D.w in the box, for a row (A, B, C, D) of
// a region, times UNIT.
inline int64_t LeastValue(const std::array<int64_t, 6> &row, const Box &box) {
  int64_t sum = row[0] * UNIT;
  for (int i = 0; i < 5; i++) {
    const int64_t a = row[1 + i];
    sum += a * (a > 0 ? box.side[i].lo : box.side[i].hi);
  }
  return sum;
}

// The box is in the region.
inline bool InRegion(const Solid &solid, const Region &region,
                     const Box &box) {
  if (box.chart != 0) return false;
  for (const auto &[p, q] : ViewCorners(solid, box)) {
    for (const Int3 &a : region.view) {
      if (a[0] * UNIT + a[1] * p + a[2] * q < 0) return false;
    }
  }

  for (int r = 0; r < NUM_ROTATION_CORNERS; r++) {
    const std::array<int, 4> quat = RotationCorner(box, r);
    for (const std::array<int64_t, 4> &a : region.rot) {
      const int64_t value =
        a[0] * quat[1] + a[1] * quat[2] + a[2] * quat[3];
      if (std::abs(value) > a[3] * UNIT) return false;
    }
  }

  for (const std::array<int64_t, 6> &row : region.rows) {
    if (LeastValue(row, box) < 0) return false;
  }

  if (region.golden.has_value()) {
    std::vector<Vec<BigRat>> views, rotations;
    for (const auto &[p, q] : ViewCorners(solid, box)) {
      views.push_back({BigRat(1), BigRat(p, UNIT), BigRat(q, UNIT)});
    }
    for (int r = 0; r < NUM_ROTATION_CORNERS; r++) {
      const std::array<int, 4> quat = RotationCorner(box, r);
      rotations.push_back({BigRat(quat[1], UNIT), BigRat(quat[2], UNIT),
                           BigRat(quat[3], UNIT)});
    }
    return region.golden->Contains(views, rotations);
  }
  return true;
}

// The index of the first region that contains the box, or -1.
inline int HandledRegion(const Solid &solid, const Box &box) {
  for (int i = 0; i < (int)solid.handled.size(); i++) {
    if (InRegion(solid, solid.handled[i], box)) return i;
  }
  return -1;
}

#endif
