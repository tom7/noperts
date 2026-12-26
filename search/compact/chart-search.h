// Finds the tree of a chart. The axes are chosen by rollout, as for the main
// cover (rollout.h): policy 0 looks one step ahead at the margins, and policy
// L + 1 tries every axis and takes the one for which policy L finds the smaller
// trees.

#ifndef _COMPACT_CHART_SEARCH_H
#define _COMPACT_CHART_SEARCH_H

#include <array>
#include <cstdint>
#include <map>
#include <vector>

#include "chart-certificate.h"
#include "chart-leaf.h"
#include "chart-poly.h"
#include "chart-spec.h"
#include "chart.h"
#include "solid.h"

struct ChartSearchOptions {
  // The policy.
  int level = 2;
  // Boxes at this depth stay open.
  int max_depth = 16;
  // Every leaf also excludes fits with contact.
  bool strict = false;
};

inline constexpr int MAX_CHART_LEVEL = 3;

class ChartSearch {
 public:
  // The chart must outlive the object.
  ChartSearch(const Chart &chart, const ChartSearchOptions &options);

  ChartTree MakeTree() { return MakeTree(chart.root, 0); }

  // The boxes of the last tree that are open.
  const std::vector<ChartBox> &OpenBoxes() const { return open_boxes; }
  int64_t NumPrograms() const { return leaves.NumPrograms(); }

 private:
  struct Info {
    bool closed = false;
    // At most a small number.
    double margin = 0.0;
    // The characters of the tree, and the first axis, for each policy. The
    // axis is -1 if this isn't known yet.
    std::array<float, MAX_CHART_LEVEL + 1> size = {};
    std::array<int, MAX_CHART_LEVEL + 1> axis = {-1, -1, -1, -1};
  };

  Info &GetInfo(const ChartBox &box);
  float TreeSize(const ChartBox &box, int level, int depth);
  int BestAxis(const ChartBox &box, int level, int depth);
  ChartTree MakeTree(const ChartBox &box, int depth);

  const Chart &chart;
  const ChartSearchOptions options;
  ChartLeafSearch leaves;
  std::map<ChartBox, Info> boxes;
  std::vector<ChartBox> open_boxes;
};

// All charts of the families. Prints the open boxes and a summary.
std::vector<ChartCertificate> SearchCharts(
    const Solid &solid, const std::vector<ChartFamily> &families,
    const ChartSearchOptions &options, int threads);

#endif
