// Finds a witness for a box that takes few digits in the certificate.
//
// For a box that can be closed there are many witnesses. The solution of the
// linear program has the largest margin, so its vectors can be rounded to
// small integers; with fewer inner vertices the margin is smaller, but there
// are fewer vectors to store. The exact test decides.

#ifndef _COMPACT_LEAF_SEARCH_H
#define _COMPACT_LEAF_SEARCH_H

#include <cstdint>
#include <optional>

#include "box.h"
#include "certificate.h"
#include "leaf-lp.h"
#include "solid.h"

class LeafSearch {
 public:
  explicit LeafSearch(const Solid &solid);

  struct Result {
    // The margin of the linear program: negative if the box can't be closed.
    // Useful to compare boxes.
    double margin = 0.0;
    double true_margin = 0.0;
    std::optional<Witness> witness;
    // The linear program couldn't be solved, so the margin could be larger.
    bool solver_failed = false;
  };

  // Tries to close the box. If only_close is true, any witness will do, which
  // is much faster. Otherwise it looks for a small one, but still fast enough
  // to be used for all boxes that the search looks at.
  Result Close(const Box &box, bool only_close);

  // Looks for a smaller witness for the same box, among many sets of
  // vertices. The given one must be correct.
  Witness Improve(const Box &box, const Witness &witness);

  int64_t NumPrograms() const { return lp.NumSolved(); }
  int64_t NumFailedPrograms() const { return lp.NumFailed(); }
  int64_t NumTests() const { return num_tests; }

 private:
  struct Best {
    int size = 0;
    std::optional<Witness> witness;
  };

  void SetBox(const Box &box);
  Result TryClose(const Box &box, bool only_close);

  // The solution times the scale, rounded; for the vertices of the mask. The
  // sum is made 0 with the vertex `balance`. Fails if the numbers are too
  // large.
  std::optional<Witness> Round(const LeafSolution &solution, VertexSet support,
                               int balance, double scale) const;
  bool Test(const Witness &witness);
  void Consider(const Witness &witness, Best *best) const;

  // For a box that can't be split, takes the time to try more: it removes the
  // vertices one by one so that the margin stays as large as possible, and
  // tries many scales.
  std::optional<Witness> TryHard(bool with_multipliers);

  // Tries increasing scales.
  void RoundSimply(const LeafSolution &solution, Best *best);
  // Removes one vertex after the other, and looks for the least scale of each
  // solution.
  void RemoveVertices(bool with_multipliers, const LeafSolution &solution,
                      Best *best);
  // Tries all scales that could give a smaller leaf, for each vertex that
  // can take minus the sum.
  void TryScales(const LeafSolution &solution, VertexSet support, Best *best);

  // All sets of vertices, from the largest to the smallest.
  void TryAllSupports(bool with_multipliers, Best *best);
  // Only the small sets.
  void TrySmallSupports(bool with_multipliers, Best *best);

  const Solid &solid;
  LeafLP lp;

  Box box;
  int slope = 0;

  int64_t num_tests = 0;
};

#endif
