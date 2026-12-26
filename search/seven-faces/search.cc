// Finds the certificate of a chart. See README.md.

#include <cstdint>
#include <format>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "ansi.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "center.h"
#include "certificate.h"
#include "chart.h"
#include "exact-leaf.h"
#include "leaf-search.h"
#include "threadutil.h"
#include "util.h"

static constexpr const char *USAGE =
  "Usage: ./search.exe CHART CERTIFICATE [THREADS]\n"
  "CHART is triangle, small-triangle or hexagon.";

namespace {

// A box that is not finished.
struct Open {
  Box box;
  // Those of the parent.
  std::vector<Start> starts;
  // To be set.
  Tree *tree = nullptr;
};

// Independent of the order in which the boxes are done.
ArcFour RandomStream(const Box &box) {
  std::string seed;
  for (int i = 0; i < NUM_PARAMETERS; i++) {
    seed += std::format("{}/{} ", box.place[i], box.level[i]);
  }
  return ArcFour(seed);
}

std::vector<Start> StartsOf(const Chart &chart, const Box &box,
                            const std::vector<Start> &given) {
  static constexpr int TRIES = 60, MORE_TRIES = 600;
  // If the best margin is less than this, then try more.
  static constexpr double SMALL_MARGIN = 0.004;
  // Not needed for small solids.
  if (chart.IsSmall(box)) return {};
  ArcFour rc = RandomStream(box);
  const Point center = box.Center();
  std::vector<Start> starts = FindStarts(chart, center, given, TRIES, &rc);
  if (starts.empty() || starts[0].margin < SMALL_MARGIN) {
    starts = FindStarts(chart, center, starts, MORE_TRIES, &rc);
  }
  return starts;
}

void SetSplit(int axis, Tree *tree) {
  tree->type = Tree::Type::SPLIT;
  tree->axis = axis;
  tree->low = std::make_unique<Tree>();
  tree->high = std::make_unique<Tree>();
}

// Finishes the box without a split. If this is not possible, then the result is
// false, and the margin is the one of FindLeaf.
bool Finish(const Chart &chart, const Box &box,
            const std::vector<Start> &starts, Tree *tree,
            double *margin = nullptr) {
  if (chart.IsSmall(box)) {
    tree->type = Tree::Type::SMALL;
    return true;
  }
  const std::optional<Leaf> leaf = FindLeaf(chart, box, starts, margin);
  if (!leaf.has_value()) return false;
  tree->type = Tree::Type::LEAF;
  tree->leaf = leaf.value();
  return true;
}

// Sets the tree, and returns the two halves if they are not finished.
std::vector<Open> Process(const Chart &chart, const Open &open) {
  Tree *tree = open.tree;
  const std::vector<Start> starts = StartsOf(chart, open.box, open.starts);
  double margin = 0.0;
  if (Finish(chart, open.box, starts, tree, &margin)) return {};

  // If it was close, then there can be an axis for which both halves are
  // leaves.
  static constexpr double CLOSE = -0.5;
  if (margin > CLOSE) {
    for (int axis = 0; axis < NUM_PARAMETERS; axis++) {
      SetSplit(axis, tree);
      const auto &[low, high] = open.box.Halves(axis);
      if (Finish(chart, low, StartsOf(chart, low, starts), tree->low.get()) &&
          Finish(chart, high, StartsOf(chart, high, starts),
                 tree->high.get())) {
        return {};
      }
    }
  }

  SetSplit(SplitAxis(chart, open.box, starts), tree);
  const auto &[low, high] = open.box.Halves(tree->axis);
  return {{.box = low, .starts = starts, .tree = tree->low.get()},
          {.box = high, .starts = starts, .tree = tree->high.get()}};
}

}  // namespace

int main(int argc, char **argv) {
  ANSI::Init();
  CHECK(argc == 3 || argc == 4) << USAGE;
  // The reader of the Lean file has a limit too.
  static constexpr int MAX_DEPTH = 60;
  const Chart &chart = GetChart(argv[1]);
  const int threads = argc == 4 ? (int)Util::ParseInt64(argv[3], 8) : 8;

  Certificate certificate{.chart = std::string(chart.name)};
  std::vector<Open> open;
  for (const Box &root : chart.roots) {
    certificate.trees.push_back(std::make_unique<Tree>());
    open.push_back({.box = root, .tree = certificate.trees.back().get()});
  }

  for (int depth = 0; !open.empty(); depth++) {
    CHECK(depth < MAX_DEPTH) << "The boxes don't end.";
    std::vector<std::vector<Open>> halves(open.size());
    ParallelComp((int64_t)open.size(), [&](int64_t i) {
      halves[i] = Process(chart, open[i]);
    }, threads);

    std::vector<Open> next;
    for (std::vector<Open> &h : halves) {
      for (Open &half : h) next.push_back(std::move(half));
    }
    Print("Depth " AWHITE("{}") ": {} boxes, {} to split\n", depth,
          open.size(), next.size() / 2);
    open = std::move(next);
  }

  int leaves = 0;
  int64_t digits = 0;
  for (const auto &tree : certificate.trees) {
    leaves += tree->NumLeaves();
    digits += PackTree(*tree).size;
  }
  Print(AGREEN("Done") ": {} leaves, {} binary digits\n", leaves, digits);
  CHECK(Util::WriteFile(argv[2], CertificateToString(certificate)));
  return 0;
}
