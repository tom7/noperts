#include "tree-search.h"

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <format>
#include <memory>
#include <mutex>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "box.h"
#include "certificate.h"
#include "leaf-search.h"
#include "periodically.h"
#include "randutil.h"
#include "rollout.h"
#include "solid.h"
#include "stats.h"
#include "threadutil.h"
#include "timer.h"
#include "util.h"

namespace {

// A node of the upper part of a tree.
struct Node {
  Box box;
  // The view chart, the chart of the quaternion, and then the axis and the
  // half for each step.
  std::string path;
  int view_chart = 0;
  int depth = 0;
  // Two of them, or none for a leaf or task.
  int axis = 0;
  std::vector<Node> halves;
  // For a leaf or task.
  Bits tree;
};

class Journal {
 public:
  explicit Journal(const std::string &filename) {
    if (filename.empty()) return;
    for (const std::string &line : Util::ReadFileToLines(filename)) {
      const std::vector<std::string> fields = Util::Tokenize(line, ' ');
      // The last line can be incomplete.
      if (fields.size() == 4 && fields[3] == "end") {
        trees[fields[0]] = {Util::ParseInt64(fields[1], 0), fields[2]};
      }
    }
    file = fopen(filename.c_str(), "ab");
    CHECK(file != nullptr) << "Can't write " << filename;
    // In case that the last line is incomplete.
    Print(file, "\n");
  }

  ~Journal() {
    if (file != nullptr) fclose(file);
  }

  // Returns false if the task isn't in the journal.
  bool Find(Node *node) const {
    const auto it = trees.find(node->path);
    if (it == trees.end()) return false;
    const auto &[size, hex] = it->second;
    const Bits digits = Bits::FromHex(hex);
    BitReader reader(digits);
    for (int64_t i = 0; i < size; i++) node->tree.Put(reader.Get(1), 1);
    return true;
  }

  // Not thread-safe.
  void Add(const Node &node) {
    if (file == nullptr) return;
    Print(file, "{} {} {} end\n", node.path, node.tree.Size(),
          node.tree.Hex());
    fflush(file);
  }

 private:
  // The number of digits, and the tree.
  std::unordered_map<std::string, std::pair<int64_t, std::string>> trees;
  FILE *file = nullptr;
};

// Splits the box down to the depth of the tasks.
class TopTree {
 public:
  TopTree(const Solid &solid, int task_depth, std::vector<Node *> *tasks) :
    solid(solid), task_depth(task_depth), leaf_search(solid), tasks(tasks) {}

  void Expand(Node *node) {
    if (PutTrivialLeaf(solid, node->box, &node->tree)) return;
    if (node->depth >= task_depth) {
      tasks->push_back(node);
      return;
    }

    const LeafSearch::Result result = leaf_search.Close(node->box, false);
    if (result.witness.has_value()) {
      PutLeaf(solid,
              leaf_search.Improve(node->box, result.witness.value()),
              &node->tree);
      return;
    }

    node->axis = node->box.WidestAxis();
    const auto &[low, high] = node->box.Halves(node->axis);
    for (const Box &half : {low, high}) {
      node->halves.push_back(Node{
        .box = half,
        .path = std::format("{}{}{}", node->path, "pqxyz"[node->axis],
                            node->halves.size()),
        .view_chart = node->view_chart,
        .depth = node->depth + 1});
    }
    for (Node &half : node->halves) Expand(&half);
  }

 private:
  const Solid &solid;
  const int task_depth;
  LeafSearch leaf_search;
  std::vector<Node *> *tasks;
};

}  // namespace

static void WriteNode(const Node &node, Bits *out) {
  if (node.halves.empty()) {
    out->Append(node.tree);
    return;
  }
  out->Put(node.axis, KIND_DIGITS);
  for (const Node &half : node.halves) WriteNode(half, out);
}

SearchResult Search(const Solid &solid, const SearchOptions &options) {
  Timer timer;
  std::vector<Solid> charts;
  for (int c = 0; c < solid.num_view_charts; c++) {
    charts.push_back(ViewChart(solid, c));
  }

  std::vector<std::unique_ptr<Node>> roots;
  std::vector<Node *> tasks;
  for (int v = 0; v < solid.num_view_charts; v++) {
    if (options.only_view_chart >= 0 && v != options.only_view_chart) continue;
    TopTree top(charts[v], options.task_depth, &tasks);
    for (int r = 0; r < solid.num_rotation_charts; r++) {
      if (options.only_rotation_chart >= 0 &&
          r != options.only_rotation_chart) {
        continue;
      }
      roots.push_back(std::make_unique<Node>(Node{
        .box = RootBox(solid, r),
        .path = std::format("{}{}", v, r),
        .view_chart = v}));
      top.Expand(roots.back().get());
    }
  }

  SearchResult result;
  result.num_tasks = (int64_t)tasks.size();
  if (options.sample > 0) {
    ArcFour rc(std::format("sample{}", options.seed));
    Shuffle(&rc, &tasks);
    if ((int)tasks.size() > options.sample) tasks.resize(options.sample);
  }

  Journal journal(options.journal);
  std::vector<Node *> remaining;
  for (Node *task : tasks) {
    if (!journal.Find(task)) remaining.push_back(task);
  }
  Print("{} tasks; {} to do\n", result.num_tasks, remaining.size());

  std::mutex mutex;
  int64_t boxes = 0, programs = 0, failed = 0, tests = 0, digits = 0, done = 0;
  Periodically status(60.0, false);
  ParallelComp(remaining.size(), [&](int64_t i) {
    Node *task = remaining[i];
    Rollout rollout(charts[task->view_chart], options.rollout);
    task->tree = rollout.MakeTree(task->box, task->depth);

    std::unique_lock<std::mutex> lock(mutex);
    journal.Add(*task);
    if (rollout.OutOfBudget()) result.out_of_budget++;
    boxes += rollout.NumBoxes();
    programs += rollout.Leaves().NumPrograms();
    failed += rollout.Leaves().NumFailedPrograms();
    tests += rollout.Leaves().NumTests();
    result.open.Add(rollout.Open());
    digits += task->tree.Size();
    done++;
    if (status.ShouldRun()) {
      Print("{}/{} tasks, {} bits, {} boxes, {:.0f} s\n", done,
            remaining.size(), digits, boxes, timer.Seconds());
      fflush(stdout);
    }
  }, options.threads);
  Print("{} boxes, {} linear programs ({} failed), {} exact tests, {:.1f} s\n",
        boxes, programs, failed, tests, timer.Seconds());

  result.num_done = (int64_t)tasks.size();
  for (const Node *task : tasks) {
    result.task_digits.push_back(task->tree.Size());
  }
  if (options.sample > 0) {
    for (const Node *task : tasks) {
      result.stats.AddTree(charts[task->view_chart], task->view_chart,
                           task->box, task->tree);
    }
    return result;
  }

  for (const std::unique_ptr<Node> &root : roots) {
    RootTree tree{.view_chart = root->view_chart,
                  .rotation_chart = root->box.chart};
    WriteNode(*root, &tree.tree);
    const int64_t size = result.stats.AddTree(
        charts[root->view_chart], root->view_chart, root->box, tree.tree);
    CHECK(size == tree.tree.Size()) << "The certificate can't be read back.";
    result.roots.push_back(std::move(tree));
  }
  return result;
}
