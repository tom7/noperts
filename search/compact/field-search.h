// Finds the trees of charts over a number field. For each box that can't be
// closed, all axes are tried, and the one whose halves have the best margins is
// taken.

#ifndef _COMPACT_FIELD_SEARCH_H
#define _COMPACT_FIELD_SEARCH_H

#include <cstdint>
#include <vector>

#include "chart-poly.h"
#include "field-chart.h"
#include "field-leaf.h"

class FieldSearch {
 public:
  // The charts must outlive the object. Boxes at the maximal depth stay open.
  FieldSearch(const FieldCharts &charts, const FieldChart &chart,
              int max_depth);

  FieldTree MakeTree() { return MakeTree(chart.root, 0); }

  // The boxes that are open.
  const std::vector<ChartBox> &OpenBoxes() const { return open_boxes; }
  int64_t NumPrograms() const { return leaves.NumPrograms(); }

 private:
  FieldTree MakeTree(const ChartBox &box, int depth);
  // -1 if there is none. This compares the margins of the halves, or with
  // `try_halves` it tries to close them.
  int BestAxis(const ChartBox &box, bool try_halves);

  const FieldCharts &charts;
  const FieldChart &chart;
  const int max_depth;
  FieldLeafSearch leaves;
  std::vector<ChartBox> open_boxes;
};

// Finds the trees of all charts, and prints a summary. Returns the number of
// open boxes.
int SearchFieldCharts(FieldCharts *charts, int max_depth, int threads);

#endif
