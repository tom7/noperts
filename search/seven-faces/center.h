// Views and motions for one solid, in floating point. There can be several
// regions of solutions, even for one kind of view. In each of them the search
// uses the center: the maximum of the sum of the logarithms of the left sides.
// It is a smooth function of the parameters as long as the region exists.

#ifndef _SEVEN_FACES_CENTER_H
#define _SEVEN_FACES_CENTER_H

#include <array>
#include <vector>

#include "arcfour.h"
#include "chart.h"
#include "linear.h"

// The view and the motion.
using Witness = Vector<NUM_WITNESS>;

// The inequalities of a kind for one solid, in the order of the kind (first the
// rows, then the walls).
struct PointSystem {
  // sum_ij rows[r][i][j] view[i] motion[j] > 0
  std::vector<std::array<Vector<NUM_MOTION>, NUM_VIEW>> rows;
  // sum_i walls[r][i] view[i] > 0
  std::vector<Vector<NUM_VIEW>> walls;
};

PointSystem MakePointSystem(const Chart &chart, const Kind &kind,
                            const Point &point);

// The left sides of the rows and then of the walls.
std::vector<double> LeftSides(const PointSystem &system,
                              const Witness &witness);
double Smallest(const std::vector<double> &v);
// The derivatives of the left sides.
Witness RowGradient(const std::array<Vector<NUM_MOTION>, NUM_VIEW> &row,
                    const Witness &witness);
Witness WallGradient(const Vector<NUM_VIEW> &wall);

// Moves the witness to the center, with at most this number of Newton steps.
// The shift is added to the left sides. Returns false if they are not positive
// at the start.
bool MoveToCenter(const PointSystem &system, double shift, int max_steps,
                  Witness *witness);

struct Start {
  int kind = 0;
  Witness witness = {};
  // The smallest left side.
  double margin = 0.0;
};

// Different centers, those with large margins first. Some are found from the
// given ones, and some from random witnesses.
std::vector<Start> FindStarts(const Chart &chart, const Point &point,
                              const std::vector<Start> &given, int tries,
                              ArcFour *rc);

#endif
