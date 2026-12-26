// Finds a witness with small integers for a box of a chart over a number field
// (see field-chart.h).
//
// The contacts are guessed from the shadows at some poses of the box. A linear
// program finds the witness with the largest margin; near a curve of ties many
// inequalities can only hold with equality, and exact-program.h finds these and
// rounds the rest.
//
// If the solid is the same after x -> -x, then each contact with the vector c
// comes with the one of the opposite vertices with -c. Both have the same
// value, and the sum of the vectors is always 0.

#ifndef _COMPACT_FIELD_LEAF_H
#define _COMPACT_FIELD_LEAF_H

#include <array>
#include <cstdint>
#include <map>
#include <optional>
#include <set>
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
  // The coefficient of a coordinate of c in some inequality.
  struct Coefficient {
    CornerPoly at_corners;
    // See Parts in field-poly.h.
    std::vector<Poly> parts;
  };
  // Of all three coordinates.
  using Coefficients = Vec<Coefficient>;

  struct Guess {
    // The best ones first.
    std::vector<Pair> pairs;
    // Corners of the outer shadow at some pose.
    std::vector<int> corners;
  };
  Guess GuessContacts(const ChartBox &box) const;

  Coefficient MakeCoefficient(const FieldPoly &p) const;
  // The equations for the sum of the vectors: it is 0 for each power.
  template<class T>
  std::vector<std::vector<T>> BalanceRows(
      const std::vector<FieldContact> &contacts, size_t width) const;
  // Of (n x c).(N(v_inner) - |q|^2 v_outer).
  const Coefficients &Value(const Pair &pair);
  // Of (n x c).(v_outer - v_other).
  const Coefficients &Support(int outer, int other);

  // A pair and a power of x0.
  using ContactId = std::pair<Pair, int>;
  // With the first pairs of the guess, but without the excluded contacts. If
  // `irrational` is null, this only finds the margin. Otherwise it gets the
  // contacts in inequalities that can only be equalities, and that are more
  // than one equation for integers (see exact-program.h). When there is no
  // witness, it can help to exclude one of them.
  Result CloseWith(const ChartBox &box, const Guess &guess, int max_pairs,
                   const std::set<ContactId> &excluded,
                   std::vector<ContactId> *irrational);
  // Tries this with different excluded contacts.
  Result CloseWithout(const ChartBox &box, const Guess &guess, int max_pairs);
  // Finds small integers for these contacts, whose vectors don't matter yet.
  // The norm is that of the linear program. For `irrational`, see CloseWith.
  std::optional<FieldWitness> Round(const ChartBox &box,
                                    const std::vector<FieldContact> &contacts,
                                    const std::vector<double> &norm,
                                    std::vector<ContactId> *irrational);

  const FieldCharts &charts;
  const FieldChart &chart;
  // For the guesses, with a floating-point approximation of theta.
  std::vector<Vec3> vertices;
  // The index of the opposite vertex. Empty if there isn't one for each vertex.
  std::vector<int> opposite;
  std::array<Poly, 4> quaternion;
  Vec<Poly> view;
  Poly size;

  // Some inequalities can only be equalities. If the corners of the field are
  // very close to theta, then these are found at the exact theta first, since
  // the corners leave them almost no room.
  bool corners_are_close = false;

  // Of the coefficients.
  Exponents value_degree = {}, support_degree = {};
  // -g and -x_k g.
  std::vector<Coefficient> subtracted;
  std::map<Pair, Coefficients> values, supports;
  // The images of the vertices, times norm_squared.
  std::vector<FieldPolyVec> turned;
  FieldPoly norm_squared;

  MaxMargin solver;
  int64_t num_programs = 0;
};

#endif
