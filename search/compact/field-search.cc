#include "field-search.h"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <format>
#include <mutex>
#include <optional>
#include <string>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "chart-poly.h"
#include "field-chart.h"
#include "field-leaf.h"
#include "threadutil.h"

// The ends of the intervals are multiples of 1 / DENOMINATOR.
static constexpr double DENOMINATOR = 1024.0;
// Only sides that are at least this part of the longest one are halved.
static constexpr double MIN_SIDE = 0.125;

FieldSearch::FieldSearch(const FieldCharts &charts, const FieldChart &chart,
                         int max_depth) :
    charts(charts), chart(chart), max_depth(max_depth),
    leaves(charts, chart) {}

int FieldSearch::BestAxis(const ChartBox &box, bool try_halves) {
  // The sides, compared to the root box. (An interval around 0 counts as half
  // of its length.)
  auto Side = [&](int i) { return box.Width(i) / chart.root.hi[i]; };
  double longest = 0.0;
  for (int i = 1; i < NUM_VARIABLES; i++) longest = std::max(longest, Side(i));

  int best_axis = -1;
  double best_score = 0.0;
  for (int i = 0; i < NUM_VARIABLES; i++) {
    const double middle = (box.lo[i] + box.hi[i]) / 2.0 * DENOMINATOR;
    if (middle != std::floor(middle) || Side(i) < MIN_SIDE * longest) continue;

    double score = 0.1 * Side(i);
    // This helps the least.
    if (i == 0) score -= 0.3;
    const auto &[low, high] = box.Halves(i);
    for (const ChartBox &half : {low, high}) {
      if (FindRegion(charts.field, chart, half).has_value()) {
        score += 1.0;
        continue;
      }
      if (try_halves && leaves.Close(half).witness.has_value()) {
        score += 1.0;
        continue;
      }
      const double margin = leaves.Margin(half);
      if (margin > MIN_FIELD_MARGIN) score += 0.8 + std::min(0.2, margin);
    }
    if (best_axis < 0 || score > best_score) {
      best_axis = i;
      best_score = score;
    }
  }
  return best_axis;
}

FieldTree FieldSearch::Split(const ChartBox &box, int axis, int depth,
                             const FieldTree &start) {
  const auto &[low, high] = box.Halves(axis);
  const bool follow = start.kind == FieldTree::Kind::SPLIT;
  FieldTree split = {.kind = FieldTree::Kind::SPLIT, .axis = axis};
  split.halves.push_back(
      MakeTree(low, depth + 1, follow ? start.halves[0] : FieldTree()));
  split.halves.push_back(
      MakeTree(high, depth + 1, follow ? start.halves[1] : FieldTree()));
  return split;
}

FieldTree FieldSearch::MakeTree(const ChartBox &box, int depth,
                                const FieldTree &start) {
  const std::optional<int> region = FindRegion(charts.field, chart, box);
  if (region.has_value()) {
    return FieldTree{.kind = FieldTree::Kind::SKIP, .region = region.value()};
  }
  if (start.kind == FieldTree::Kind::SPLIT && depth < max_depth) {
    return Split(box, start.axis, depth, start);
  }
  if (start.kind == FieldTree::Kind::LEAF &&
      TestFieldLeaf(charts, chart, box, start.witness)) {
    return FieldTree{.kind = FieldTree::Kind::LEAF, .witness = start.witness};
  }

  const auto &[margin, witness] = leaves.Close(box);
  if (witness.has_value()) {
    if (TestFieldLeaf(charts, chart, box, witness.value())) {
      return FieldTree{.kind = FieldTree::Kind::LEAF,
                       .witness = witness.value()};
    }
    // The search doesn't know the other solids.
    CHECK(!charts.more_vertices.empty()) << chart.name <<
      ": the search and the test don't agree.";
  }

  // If only the rounding failed, the margins of the halves don't show whether
  // it will succeed there.
  const bool try_halves = margin >= MIN_FIELD_MARGIN;
  const int axis = depth < max_depth ? BestAxis(box, try_halves) : -1;
  if (axis < 0) {
    open_boxes.push_back(box);
    return FieldTree{.kind = FieldTree::Kind::OPEN};
  }
  return Split(box, axis, depth, FieldTree());
}

static std::string BoxString(const ChartBox &box) {
  std::string out;
  for (int i = 0; i < NUM_VARIABLES; i++) {
    out += std::format(" [{:.6g}, {:.6g}]", box.lo[i], box.hi[i]);
  }
  return out;
}

int SearchFieldCharts(FieldCharts *charts, int max_depth, int threads) {
  std::mutex mutex;
  int64_t num_programs = 0;
  int num_leaves = 0, num_skipped = 0, num_open = 0;
  ParallelComp((int64_t)charts->charts.size(), [&](int64_t i) {
    FieldChart &chart = charts->charts[i];
    FieldSearch search(*charts, chart, max_depth);
    const FieldTree tree = search.MakeTree();
    const std::lock_guard<std::mutex> lock(mutex);
    chart.tree = tree;
    const int leaves = tree.Count(FieldTree::Kind::LEAF);
    const int skipped = tree.Count(FieldTree::Kind::SKIP);
    const int open = tree.Count(FieldTree::Kind::OPEN);
    Print("{}: {} leaves, {} in a region, {} open\n", chart.name, leaves,
          skipped, open);
    for (const ChartBox &box : search.OpenBoxes()) {
      Print(ARED("OPEN") " {}:{}\n", chart.name, BoxString(box));
    }
    num_leaves += leaves;
    num_skipped += skipped;
    num_open += open;
    num_programs += search.NumPrograms();
  }, threads);
  Print("{} charts: {} leaves, {} in a region, {} open; {} linear programs\n",
        charts->charts.size(), num_leaves, num_skipped, num_open,
        num_programs);
  return num_open;
}
