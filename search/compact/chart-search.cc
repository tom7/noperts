#include "chart-search.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <format>
#include <map>
#include <mutex>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "chart-certificate.h"
#include "chart-leaf.h"
#include "chart-poly.h"
#include "chart-spec.h"
#include "chart.h"
#include "solid.h"
#include "threadutil.h"

// The margins of closed boxes don't matter above this.
static constexpr double MAX_MARGIN = 0.01;
// How good a box outside of the chamber is for policy 0.
static constexpr double OUTSIDE_MARGIN = 0.02;
// The characters for the nodes in a term of Lean.
static constexpr float LEAF_SIZE = 20.0f;
static constexpr float OUTSIDE_SIZE = 9.0f;
static constexpr float SPLIT_SIZE = 14.0f;
// For an open box.
static constexpr float OPEN_SIZE = 5000.0f;

ChartSearch::ChartSearch(const Chart &chart, const ChartSearchOptions &options)
    : chart(chart), options(options), leaves(chart) {
  CHECK(options.level >= 0 && options.level <= MAX_CHART_LEVEL);
}

ChartSearch::Info &ChartSearch::GetInfo(const ChartBox &box) {
  auto it = boxes.find(box);
  if (it != boxes.end()) return it->second;

  Info info;
  if (Outside(chart, box).has_value()) {
    info.closed = true;
    info.margin = OUTSIDE_MARGIN;
    info.size.fill(OUTSIDE_SIZE);

  } else {
    const ChartLeafSearch::Result result = leaves.Close(box);
    info.margin = std::min(MAX_MARGIN, result.margin);
    if (result.witness.has_value()) {
      info.closed = true;
      info.size.fill(
          (float)WitnessCost(chart, result.witness.value()) + LEAF_SIZE);
    }
  }
  return boxes[box] = info;
}

int ChartSearch::BestAxis(const ChartBox &box, int level, int depth) {
  double longest = 0.0;
  for (int i = 0; i < NUM_VARIABLES; i++) {
    if (chart.CanHalve(box, i)) {
      longest = std::max(longest, chart.weight[i] * box.Width(i));
    }
  }

  int best_axis = -1;
  double best = 0.0;
  for (int i = 0; i < NUM_VARIABLES; i++) {
    const double length = chart.weight[i] * box.Width(i);
    if (!chart.CanHalve(box, i) ||
        length < longest / (level > 0 ? 9.0 : 4.5)) continue;
    const auto &[low, high] = box.Halves(i);
    const double score = level > 0 ?
      TreeSize(low, level - 1, depth + 1) +
      TreeSize(high, level - 1, depth + 1) :
      -(GetInfo(low).margin + GetInfo(high).margin);
    if (best_axis < 0 || score < best) {
      best = score;
      best_axis = i;
    }
  }
  return best_axis;
}

float ChartSearch::TreeSize(const ChartBox &box, int level, int depth) {
  {
    const Info &info = GetInfo(box);
    if (info.closed || info.axis[level] >= 0) return info.size[level];
  }
  if (depth >= options.max_depth) return OPEN_SIZE;

  const int axis = BestAxis(box, level, depth);
  if (axis < 0) return OPEN_SIZE;
  const auto &[low, high] = box.Halves(axis);
  const float size = TreeSize(low, level, depth + 1) +
    TreeSize(high, level, depth + 1) + SPLIT_SIZE;
  Info &info = GetInfo(box);
  info.size[level] = size;
  info.axis[level] = axis;
  return size;
}

ChartTree ChartSearch::MakeTree(const ChartBox &box, int depth) {
  if (depth == 0) {
    boxes.clear();
    open_boxes.clear();
  }
  if (Outside(chart, box).has_value()) {
    return ChartTree{.kind = ChartTree::Kind::OUTSIDE};
  }
  const std::optional<ChartWitness> witness = leaves.Close(box).witness;
  if (witness.has_value()) {
    ChartTree leaf = {.kind = ChartTree::Kind::LEAF};
    leaf.witness = leaves.Shorten(box, witness.value());
    CHECK(TestChartLeaf(chart, box, leaf.witness)) <<
      chart.name << ": the search and the test don't agree.";
    return leaf;
  }

  int axis = -1;
  if (depth < options.max_depth) {
    TreeSize(box, options.level, depth);
    axis = GetInfo(box).axis[options.level];
  }
  if (axis < 0) {
    open_boxes.push_back(box);
    return ChartTree{.kind = ChartTree::Kind::OPEN};
  }
  const auto &[low, high] = box.Halves(axis);
  ChartTree split = {.kind = ChartTree::Kind::SPLIT, .axis = axis};
  split.halves.push_back(MakeTree(low, depth + 1));
  split.halves.push_back(MakeTree(high, depth + 1));
  return split;
}

static std::string BoxString(const ChartBox &box) {
  std::string out;
  for (int i = 0; i < NUM_VARIABLES; i++) {
    out += std::format(" [{:.6g}, {:.6g}]", box.lo[i], box.hi[i]);
  }
  return out;
}

std::vector<ChartCertificate> SearchCharts(
    const Solid &solid, const std::vector<ChartFamily> &families,
    const ChartSearchOptions &options, int threads) {
  std::vector<ChartCertificate> certificates;
  std::vector<const ChartFamily *> family_of;
  for (const ChartFamily &family : families) {
    for (const ChartFace &face : family.Faces()) {
      certificates.push_back({.family = family.name, .face = face});
      family_of.push_back(&family);
    }
  }

  std::mutex mutex;
  int64_t num_programs = 0;
  ParallelComp((int64_t)certificates.size(), [&](int64_t i) {
    ChartSearchOptions chart_options = options;
    chart_options.max_depth =
      std::min(options.max_depth, family_of[i]->max_depth);
    const Chart chart =
      MakeChart(solid, *family_of[i], certificates[i].face);
    ChartSearch search(chart, chart_options);
    certificates[i].tree = search.MakeTree();
    const std::lock_guard<std::mutex> lock(mutex);
    num_programs += search.NumPrograms();
    for (const ChartBox &box : search.OpenBoxes()) {
      Print(ARED("OPEN") " {}:{}\n", chart.name, BoxString(box));
    }
  }, threads);

  for (const ChartFamily &family : families) {
    int num_leaves = 0, num_outside = 0, num_open = 0;
    for (const ChartCertificate &certificate : certificates) {
      if (certificate.family != family.name) continue;
      num_leaves += certificate.tree.Count(ChartTree::Kind::LEAF);
      num_outside += certificate.tree.Count(ChartTree::Kind::OUTSIDE);
      num_open += certificate.tree.Count(ChartTree::Kind::OPEN);
    }
    Print("{}: {} leaves, {} outside, {} open\n", family.name, num_leaves,
          num_outside, num_open);
  }
  Print("{} linear programs\n", num_programs);
  return certificates;
}
