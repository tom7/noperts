// The best witness for a box, as a linear program.
//
// The unknowns are real vectors c_s for the inner vertices and nonnegative
// multipliers. With H_v = sum_s max_j (n_v x c_s).v_j for the four corner
// views n_v, maximize the smallest value of the form at the 32 corners, with
// H_0 plus the multipliers normalized to 1, subject to the conditions for the
// squares (see exact-test.h). The dual has few rows; its columns are
//   - a corner of the box,
//   - for a view, a choice of an outer vertex j(s) for each inner vertex s,
//     which stands for H_v >= sum_s (n_v x c_s).v_j(s),
//   - a condition for a square.
// The second kind has exponentially many columns, but the most violated one
// is found at once: take the maximum for each s.
//
// If a corner of the box is the identity, the form is 0 or less there. Then
// it has to be 0: each s must itself be the outer maximum, for all four views.
// So there are other columns instead of the second kind, for
//   (n_v x c_s).(v_s - v_j) >= 0        for each view v and all s and j.
// H_v is then sum_s (n_v x c_s).v_s, without a variable, and in the form at the
// other corners, s is subtracted from its image before anything else. On tiny
// boxes this avoids differences of large numbers, which spoil the result.
//
// If the solid has several lists of vertices, this looks only at the first one.
// That is enough if the lists are close together, but not if the shadow has
// two edges that are nearly on a line: a vertex can be a corner for one list,
// and not for another. UseAllLists replaces H_v by
//   sum_s max_l max_j (n_v x c_s).(v^l_j - v^l_s + v_s)
// for the lists l. So a form is less than those of all lists, except for the
// differences of the displacements R v^l_s - v^l_s. This takes more time.

#ifndef _COMPACT_LEAF_LP_H
#define _COMPACT_LEAF_LP_H

#include <array>
#include <cstdint>
#include <optional>
#include <vector>

#include "box.h"
#include "simplex.h"
#include "solid.h"
#include "vec3.h"

struct LeafSolution {
  // The largest possible value of the smallest one at the corners. If this is
  // not positive, there is no witness. (An upper bound, if the program ended a
  // little before the optimum.)
  double margin = 0.0;
  // The smallest value for these c. It is less than `margin` if the program
  // isn't solved exactly. If it is positive, this is a witness, up to rounding.
  double true_margin = 0.0;
  // If this is false, the program couldn't be solved with all the vertices that
  // seemed useful, and the margin can be larger.
  bool optimal = true;
  // For all vertices of the solid; 0 for those that weren't used.
  std::vector<Vec3> c;
  // With signs, for the inequalities of the cell; in multiplier units.
  std::vector<double> multipliers;
};

class LeafLP {
 public:
  explicit LeafLP(const Solid &solid);

  void SetBox(const Box &box);

  // The inner vertices that can matter for the current box, as a bit mask.
  // For solids with few vertices these are all.
  VertexSet RelevantVertices() const { return relevant; }

  // Some inequality of the cell is violated somewhere in the current box.
  bool HasMultipliers() const { return num_multipliers > 0; }

  // Use all lists of vertices, until the next box.
  void UseAllLists();

  // Only allow vectors whose coordinates are at most this, until the next box.
  // (Typical ones are about 0.1.) The part of a vector that is parallel to the
  // view hardly matters, so that it can be very large by chance; then too
  // little is left of the rest when the vector is rounded.
  // At first this is LARGEST_COORDINATE: without any bound, rounding errors
  // give wrong margins in tiny boxes at the identity.
  static constexpr double LARGEST_COORDINATE = 100.0;
  void SetLargestCoordinate(double x) { largest_coordinate = x; }

  // Solves the program with the inner vertices of the mask only. Gives up as
  // soon as it is clear that the margin is at most give_up. Returns false if
  // it gave up, or if the solver failed.
  bool Solve(VertexSet support, bool with_multipliers, double give_up,
             LeafSolution *solution);

  // The same with all relevant vertices, but faster if there are many: it
  // begins with a few that are far apart, and adds those that can increase the
  // margin. Stops when the margin is good enough.
  bool SolveRelevant(bool with_multipliers, double give_up,
                     LeafSolution *solution);

  int64_t NumSolved() const { return num_solved; }
  // The programs that the simplex method couldn't solve, because of rounding
  // or because it needed too many steps. This says nothing about the box.
  int64_t NumFailed() const { return num_failed; }

 private:
  static constexpr int NUM_CORNERS = NUM_VIEW_CORNERS * NUM_ROTATION_CORNERS;
  static constexpr int NUM_SQUARES = NUM_VIEW_CORNERS * 3;
  // One for each sign of an inequality.
  static constexpr int MAX_MULTIPLIERS = 32;

  // The kinds of columns.
  enum Kind { CORNER, OUTER, SQUARE, CONTACT, NORM, SLACK, BOUND };
  struct Column {
    Kind kind = CORNER;
    // The index of a corner, view, square or multiplier. For contact it is
    // 4 k + v for the vertex number k of the support; for a bound it is
    // 6 k + 2 i + 1 (or + 0 if the coordinate is negative) for coordinate i of
    // the vertex number k of the support.
    int index = 0;
    double reduced_cost = 0.0;
  };

  enum Outcome { OPTIMAL, GAVE_UP, FAILED };

  void FindRelevant();
  // The column with the least reduced cost.
  Column FindColumn(Simplex::Phase phase);
  // Writes the column to `column`, and returns its cost.
  double MakeColumn(const Column &which);
  // So many vertices of the mask, far apart.
  VertexSet SpreadVertices(VertexSet mask, int num) const;
  // The vertices of the mask that would increase the margin most, or 0. For
  // the program that was just solved.
  VertexSet UsefulVertices(VertexSet mask, int num) const;
  void ReadPoint(Simplex::Phase phase);
  Outcome RunSimplex(double give_up);

  const int num_vertices = 0;
  // Divided by the scale.
  double scale = 1.0;
  std::vector<Vec3> vertices;
  std::vector<std::vector<Vec3>> other_vertices;
  // Signed: the inequalities of the cell.
  std::vector<Vec3> cell_axes;
  const Solid &solid;

  // ---- The box. Coefficients of c_s are given for each coordinate i.
  template<int N>
  using Coefficients = std::array<std::array<double, N>, 3>;

  std::array<Vec3, NUM_VIEW_CORNERS> views;
  // In the program, the coordinates of the vectors c are (x, y, z) with
  //   c = view_scale x view + (0, y, z),
  // where `view` is in the middle of the box. The part of c along the view
  // hardly matters if the box is small. With this scale its coefficients are
  // about as large as the others; otherwise the bases are nearly singular.
  Vec3 view = {1.0, 0.0, 0.0};
  double view_scale = 1.0;
  VertexSet relevant = 0;
  double largest_coordinate = LARGEST_COORDINATE;
  bool contact = false;
  // The corner with index r * 4 + v is for rotation r and view v.
  int num_corners = 0;
  std::array<double, NUM_CORNERS> norm = {};
  // The factor of the corner times |Q|^2.
  std::array<double, NUM_CORNERS> size = {};
  std::vector<Coefficients<NUM_CORNERS>> corner;
  struct Outer {
    // v x n for the outer vertices that are corners of the shadow.
    int num = 0;
    Coefficients<MAX_VERTICES> z;
    // What has to be added for the inner vertex s: (v_s - v^l_s) x n. Empty
    // for the first list.
    std::vector<Vec3> shift;
  };
  void SetOuter(const std::vector<int> &corners,
                const std::vector<Vec3> &list, int v, Outer *result) const;
  // For the lists in use, and each view.
  int num_lists = 1;
  std::vector<std::array<Outer, NUM_VIEW_CORNERS>> outer;
  // The coordinate of u that is constant in the chart, or -1.
  int constant_coordinate = -1;
  // The same for the vertex s itself.
  std::vector<std::array<Vec3, NUM_VIEW_CORNERS>> self;
  std::vector<Coefficients<NUM_SQUARES>> square;

  struct Multiplier {
    int inequality = 0;
    // The sign, divided by the scale of the values.
    double factor = 0.0;
    std::array<double, NUM_CORNERS> value;
  };
  int num_multipliers = 0;
  std::array<Multiplier, MAX_MULTIPLIERS> multipliers;

  // ---- The current program. The rows are: the sum of the weights of the
  // corners; three for each vertex of the support but the last one; H_1, H_2,
  // H_3; the multipliers.
  Simplex simplex;
  std::vector<int> support;
  int num_used_multipliers = 0;
  int first_h_row = 0;
  int first_multiplier_row = 0;
  std::vector<double> column;
  // The last vertex of the support has no rows. This is its vector in the
  // column.
  Vec3 last_vector = {0.0, 0.0, 0.0};
  // The columns of the basis, by row; without the artificial ones.
  struct BasisColumn {
    Column which;
    Vec3 last_vector = {0.0, 0.0, 0.0};
  };
  std::vector<std::optional<BasisColumn>> basis;

  // The prices are a point of the original program:
  double minus_margin = 0.0;
  // The true margin of this point.
  double point_margin = 0.0;
  // By coordinate, for the vertices of the support.
  Coefficients<MAX_VERTICES> point_c = {};
  std::array<double, NUM_VIEW_CORNERS> point_h = {};
  // The list and the outer vertex with the maximum, for each view and vertex
  // of the support.
  std::array<std::array<int, MAX_VERTICES>, NUM_VIEW_CORNERS> best_list;
  std::array<std::array<int64_t, MAX_VERTICES>, NUM_VIEW_CORNERS> best_outer;

  int64_t num_solved = 0;
  int64_t num_failed = 0;
};

#endif
