// The charts, their boxes of parameters, and the inequalities for the kinds of
// views.

#ifndef _SEVEN_FACES_CHART_H
#define _SEVEN_FACES_CHART_H

#include <array>
#include <cstdint>
#include <string_view>
#include <utility>
#include <vector>

#include "formulas.h"

inline constexpr int NUM_PARAMETERS = 4;
// Three numbers for the view, and six for the motion.
inline constexpr int NUM_VIEW = 3;
inline constexpr int NUM_MOTION = 6;
inline constexpr int NUM_WITNESS = NUM_VIEW + NUM_MOTION;

using Point = std::array<double, NUM_PARAMETERS>;
// The degree in each of the parameters.
using Degree = std::array<int, NUM_PARAMETERS>;

// The product of the intervals [place, place + 1] / 2^level.
struct Box {
  std::array<int, NUM_PARAMETERS> level = {};
  std::array<int64_t, NUM_PARAMETERS> place = {};

  double Half(int i) const;
  Point Center() const;
  // The two halves along an axis.
  std::pair<Box, Box> Halves(int axis) const;
};

// Either a row or a wall. For a row, the front face f and the back face g meet
// at the vertex v. It says that v moves inward. For a wall, v is -1, and f or g
// is the face; the other one is -1. It says that f is a front face, or g a back
// face.
struct Inequality {
  int v = -1, f = -1, g = -1;

  bool IsWall() const { return v < 0; }
};

struct Kind {
  // One bit for each front face.
  int front = 0;
  std::vector<Inequality> inequalities;
};

struct Chart {
  std::string_view name;
  Family family;
  // As in the Lean file.
  std::vector<Kind> kinds;
  // At least the degree of each inequality. They are all used as polynomials of
  // this degree: the Bernstein coefficients of the larger degree are closer to
  // the values.
  Degree degree = {};
  // These boxes together are the chart.
  std::vector<Box> roots;

  // Small solids belong to another chart.
  bool IsSmall(const Box &box) const;
};

// "triangle", "small-triangle" or "hexagon".
const Chart &GetChart(std::string_view name);

// The left side of an inequality. The numbers of the witness are the view and
// the motion.
template <class R>
R LeftSide(const SevenFaces<R> &solid, const R &lambda,
           const std::array<R, NUM_WITNESS> &witness,
           const Inequality &inequality) {
  const Three<R> view = {witness[0], witness[1], witness[2]};
  if (inequality.IsWall()) {
    if (inequality.f >= 0) return Pair(solid.Normal(inequality.f), view);
    return R(0) - Pair(solid.Normal(inequality.g), view);
  }

  const std::array<R, NUM_MOTION> motion = {witness[3], witness[4], witness[5],
                                            witness[6], witness[7], witness[8]};
  const Three<R> velocity =
    Velocity(lambda, motion, solid.Vertex(inequality.v));
  const Three<R> front = solid.Normal(inequality.f);
  const Three<R> back = solid.Normal(inequality.g);
  return Pair(back, view) * Pair(front, velocity) -
    Pair(front, view) * Pair(back, velocity);
}

#endif
