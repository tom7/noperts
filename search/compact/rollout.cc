#include "rollout.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>

#include "base/logging.h"
#include "box.h"
#include "certificate.h"
#include "leaf-search.h"
#include "solid.h"

// The size that an open box counts for.
static constexpr float OPEN_SIZE = 5000.0f;
// A closed box is at most this good for policy 0.
static constexpr double CLOSED_MARGIN = 0.01;

// The ratios of the sides for policy 0 and for the others.
static constexpr double MAX_RATIO_LOOKAHEAD = 4.5;
static constexpr double MAX_RATIO_ROLLOUT = 9.0;

bool PutTrivialLeaf(const Solid &solid, const Box &box, Bits *out) {
  if (OutsideViews(solid, box)) {
    PutOutsideViews(out);
    return true;
  }
  const int region = HandledRegion(solid, box);
  if (region >= 0) {
    PutHandled(region, out);
    return true;
  }
  return false;
}

Rollout::Rollout(const Solid &solid, const RolloutOptions &options) :
  solid(solid), options(options), leaf_search(solid) {
  CHECK(options.level >= 0 && options.level <= MAX_ROLLOUT_LEVEL);
}

size_t Rollout::BoxHash::operator()(const Box &box) const {
  uint64_t hash = box.chart;
  for (const Interval &side : box.side) {
    hash ^= (uint64_t)(uint32_t)side.lo << 32 | (uint32_t)side.hi;
    hash *= 0x9E3779B97F4A7C15ULL;
    hash ^= hash >> 32;
  }
  return hash;
}

const Rollout::Info &Rollout::GetInfo(const Box &box) {
  const auto it = boxes.find(box);
  if (it != boxes.end()) return it->second;

  Info info;
  Bits leaf;
  if (PutTrivialLeaf(solid, box, &leaf)) {
    info.closed = true;
    info.margin = CLOSED_MARGIN;
    info.size.fill((float)leaf.Size());

  } else {
    // Policy 0 doesn't need the sizes.
    const LeafSearch::Result result =
      leaf_search.Close(box, options.level == 0);
    info.margin = (float)std::min(result.margin, 0.0);
    info.positive = result.true_margin > 0.0;
    info.solver_failed = result.solver_failed || result.margin > 0.0;
    if (result.witness.has_value()) {
      info.closed = true;
      info.margin = (float)std::min(result.margin, CLOSED_MARGIN);
      info.size.fill(
          (float)LeafSize(solid, result.witness.value()));
    }
  }
  return boxes.emplace(box, info).first->second;
}

bool Rollout::CanSplit(const Box &box, int axis, double max_ratio) {
  const int width = box.side[axis].Width();
  return width >= 2 && width >= box.side[box.WidestAxis()].Width() / max_ratio;
}

int Rollout::FindAxis(const Box &box, int level, int depth) {
  int best_axis = 0;
  double best = std::numeric_limits<double>::infinity();
  for (int axis = 0; axis < NUM_AXES; axis++) {
    const double max_ratio =
      level == 0 ? MAX_RATIO_LOOKAHEAD : MAX_RATIO_ROLLOUT;
    if (!CanSplit(box, axis, max_ratio)) continue;
    const auto &[low, high] = box.Halves(axis);
    const double cost = level == 0 ?
      -((double)GetInfo(low).margin + GetInfo(high).margin) :
      TreeSize(low, level - 1, depth + 1) +
      TreeSize(high, level - 1, depth + 1);
    if (cost < best) {
      best = cost;
      best_axis = axis;
    }
  }
  return best_axis;
}

double Rollout::TreeSize(const Box &box, int level, int depth) {
  {
    const Info &info = GetInfo(box);
    if (info.closed || info.axis[level] >= 0) return info.size[level];
  }
  if (depth >= options.max_depth || OutOfBudget()) return OPEN_SIZE;
  // The grid of the boxes isn't fine enough.
  if (box.side[box.WidestAxis()].Width() < 2) return OPEN_SIZE;

  const int axis = FindAxis(box, level, depth);
  const auto &[low, high] = box.Halves(axis);
  const double size = KIND_DIGITS + TreeSize(low, level, depth + 1) +
    TreeSize(high, level, depth + 1);

  // The table may have changed in the meantime.
  Info &info = boxes[box];
  info.size[level] = (float)size;
  info.axis[level] = (int8_t)axis;
  return size;
}

void Rollout::WriteTree(const Box &box, int depth, Bits *out) {
  if (PutTrivialLeaf(solid, box, out)) return;

  if (GetInfo(box).closed) {
    const std::optional<Witness> witness = leaf_search.Close(box, false).witness;
    CHECK(witness.has_value()) << "The search isn't deterministic.";
    PutLeaf(solid, leaf_search.Improve(box, witness.value()),
            out);
    return;
  }

  // Near the end of the budget only a simpler policy may have a tree. If
  // there is none, the box stays open.
  TreeSize(box, options.level, depth);
  int axis = -1;
  for (int level = options.level; level >= 0 && axis < 0; level--) {
    axis = boxes[box].axis[level];
  }
  if (axis < 0) {
    const Info &info = GetInfo(box);
    if (info.positive) {
      open.not_rounded++;
    } else if (info.solver_failed) {
      open.solver_failed++;
    } else {
      open.no_witness++;
    }
    PutHandled(OPEN_BOX, out);
    return;
  }
  const auto &[low, high] = box.Halves(axis);
  out->Put(axis, KIND_DIGITS);
  WriteTree(low, depth + 1, out);
  WriteTree(high, depth + 1, out);
}

Bits Rollout::MakeTree(const Box &box, int depth) {
  boxes.clear();
  open = OpenBoxes{};
  Bits tree;
  WriteTree(box, depth, &tree);
  return tree;
}
