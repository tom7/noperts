// Finds a witness with small integers for a box of a chart over a number field
// (see field-chart.h).
//
// The contacts are guessed from the shadows at some poses of the box. A linear
// program finds the witness with the largest margin; near a curve of ties many
// inequalities can only hold with equality, and exact-program.h finds these and
// rounds the rest.

#ifndef _COMPACT_FIELD_LEAF_H
#define _COMPACT_FIELD_LEAF_H

#include <array>
#include <cstdint>
#include <map>
#include <optional>
#include <utility>
#include <vector>

#include "chart-poly.h"
#include "field-chart.h"
#include "field-poly.h"
#include "max-margin.h"
#include "vec3.h"

// Boxes with a smaller margin aren't closed.
inline constexpr double MIN_FIELD_MARGIN = 1e-4;

class FieldLeafSearch {
 public:
  // The charts must outlive the object.
  FieldLeafSearch(const FieldCharts &charts, const FieldChart &chart);

  struct Result {
    // The margin of the linear program. Useful to compare boxes.
    double margin = -1e9;
    std::optional<FieldWitness> witness;
  };

  // The margin for the box, without a witness.
  double Margin(const ChartBox &box);
  // Tries to close the box.
  Result Close(const ChartBox &box);

  int64_t NumPrograms() const { return num_programs; }

 private:
  // An inner and an outer vertex.
  using Pair = std::pair<int, int>;
  // The coefficients of the three coordinates of c in some inequality.
  using Coefficients = Vec<CornerPoly>;

  struct Guess {
    // The best ones first.
    std::vector<Pair> pairs;
    // Corners of the outer shadow at some pose.
    std::vector<int> corners;
  };
  Guess GuessContacts(const ChartBox &box) const;

  // Of (n x c).(N(v_inner) - |q|^2 v_outer).
  const Coefficients &Value(const Pair &pair);
  // Of (n x c).(v_outer - v_other).
  const Coefficients &Support(int outer, int other);

  // With the first pairs of the guess.
  Result CloseWith(const ChartBox &box, const Guess &guess, int max_pairs,
                   bool want_witness);
  // Finds small integers for these contacts, whose vectors don't matter yet.
  // The norm is that of the linear program.
  std::optional<FieldWitness> Round(const ChartBox &box,
                                    const std::vector<FieldContact> &contacts,
                                    const std::vector<double> &norm);

  const FieldCharts &charts;
  const FieldChart &chart;
  // For the guesses, with a floating-point approximation of theta.
  std::vector<Vec3> vertices;
  std::array<Poly, 4> quaternion;
  Vec<Poly> view;
  Poly size;

  // Of the coefficients.
  Exponents value_degree = {}, support_degree = {};
  // -g and -x_k g.
  std::vector<CornerPoly> subtracted;
  std::map<Pair, Coefficients> values, supports;
  // The images of the vertices, times norm_squared.
  std::vector<FieldPolyVec> turned;
  FieldPoly norm_squared;

  MaxMargin solver;
  int64_t num_programs = 0;
};

#endif
