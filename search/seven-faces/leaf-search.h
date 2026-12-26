// Finds the witness of a leaf: nine linear functions of the parameters for
// which all inequalities are true in the whole box.

#ifndef _SEVEN_FACES_LEAF_SEARCH_H
#define _SEVEN_FACES_LEAF_SEARCH_H

#include <optional>
#include <vector>

#include "center.h"
#include "chart.h"
#include "exact-leaf.h"

// The result passes the exact test. It has few digits. If there is none, then
// the margin tells how close it was: it is the smallest Bernstein coefficient
// of the best try, divided by the largest one of the same inequality.
std::optional<Leaf> FindLeaf(const Chart &chart, const Box &box,
                             const std::vector<Start> &starts,
                             double *margin = nullptr);

// The axis for the split of a box without a leaf: of all the starts, take the
// one that can be continued to the largest box, and then the side of our box
// that is too long for it.
int SplitAxis(const Chart &chart, const Box &box,
              const std::vector<Start> &starts);

#endif
