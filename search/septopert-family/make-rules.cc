// Finds passages for all members of the Septopert family with height below 7,
// and writes them for Lean. See README.md.

#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <format>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "ansi.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "passages.h"
#include "threadutil.h"
#include "util.h"

using namespace passages;

static constexpr const char *USAGE =
  R"(Usage: ./make-rules.exe OUT [THREADS]

  OUT      the file to write: ../../proof/SeptopertFamily/Rules.lean
  THREADS  default 8
)";

// The shapes that need a passage.
static std::vector<Member> Shapes() {
  std::set<Member> shapes;
  for (const auto &for_a : AllRows())
    for (const auto &for_b : for_a)
      for (const Row &row : for_b)
        for (int i = 0; i < row.num; i++) {
          const Member m = {row.a, row.b, row.c, row.d0 + i};
          if (!InHull(m)) shapes.insert(Primitive(m));
        }
  return std::vector<Member>(shapes.begin(), shapes.end());
}

static ViewsD RandomViews(ArcFour *rc) {
  auto Number = [rc]() { return (double)rc->Byte() - 127.5; };
  ViewsD out;
  for (double &x : out.outer) x = Number();
  for (double &x : out.inner) x = Number();
  return out;
}

// The best of several searches, rounded.
static std::optional<ViewsI> FindViews(const std::string &seed,
                                       const Member &m,
                                       const std::vector<ViewsD> &starts) {
  ArcFour rc(seed);
  std::optional<ViewsD> best;
  double best_room = 0.0;
  for (const ViewsD &start : starts) {
    const ViewsD views = Improve(&rc, m, start, 1500);
    const double room = Room(views, m);
    if (room > best_room) {
      best = views;
      best_room = room;
    }
  }
  if (!best.has_value()) return std::nullopt;
  return Round(Improve(&rc, m, best.value(), 3000), m, 0.5);
}

// Views for each shape. Where the search from random views fails, it starts
// from the best views of the other shapes.
static std::vector<ViewsI> AllViews(const std::vector<Member> &shapes,
                                    int threads) {
  std::vector<std::optional<ViewsI>> found(shapes.size());
  ParallelComp(shapes.size(), [&](int64_t i) {
      ArcFour rc(std::format("starts {}", i));
      std::vector<ViewsD> starts;
      for (int k = 0; k < 24; k++) starts.push_back(RandomViews(&rc));
      found[i] = FindViews(std::format("random {}", i), shapes[i], starts);
    }, threads);

  for (int round = 0; round < 10; round++) {
    std::vector<int> open;
    std::vector<ViewsI> views;
    for (int i = 0; i < (int)shapes.size(); i++) {
      if (found[i].has_value()) views.push_back(found[i].value());
      else open.push_back(i);
    }
    Print("Views for {} shapes; {} open\n", views.size(), open.size());
    if (open.empty()) return views;
    const std::vector<std::optional<ViewsI>> more =
      ParallelMap(open, [&](int i) {
          std::vector<std::pair<double, int>> order;
          for (int k = 0; k < (int)views.size(); k++)
            order.emplace_back(-Room(ToDouble(views[k]), shapes[i]), k);
          std::sort(order.begin(), order.end());
          std::vector<ViewsD> starts;
          for (int k = 0; k < 100 && k < (int)order.size(); k++)
            starts.push_back(ToDouble(views[order[k].second]));
          return FindViews(std::format("near {} {}", round, i), shapes[i],
                           starts);
        }, threads);
    for (size_t k = 0; k < open.size(); k++) found[open[k]] = more[k];
  }
  LOG(FATAL) << "Some shapes stay open.";
}

using Bits = std::vector<uint64_t>;

static int CountCommon(const Bits &a, const Bits &b) {
  int out = 0;
  for (size_t w = 0; w < a.size(); w++) out += std::popcount(a[w] & b[w]);
  return out;
}

// Rules that work for all shapes together. Each one is the best of some tries
// for the shapes that are left.
static std::vector<Rule> Cover(const std::vector<Member> &shapes,
                               const std::vector<ViewsI> &views,
                               int threads) {
  const size_t words = (shapes.size() + 63) / 64;
  // For each pair of views, the shapes for which they have room.
  const std::vector<Bits> fits =
    ParallelMap(views, [&](const ViewsI &v) {
        Bits bits(words, 0);
        const ViewsD vd = ToDouble(v);
        for (size_t i = 0; i < shapes.size(); i++)
          if (Room(vd, shapes[i]) > 0.0)
            bits[i / 64] |= uint64_t{1} << (i % 64);
        return bits;
      }, threads);

  Bits open(words, 0);
  for (size_t i = 0; i < shapes.size(); i++)
    open[i / 64] |= uint64_t{1} << (i % 64);
  int left = (int)shapes.size();

  std::vector<Rule> rules;
  while (left > 0) {
    std::vector<std::pair<int, int>> order(views.size());
    ParallelComp(views.size(), [&](int64_t v) {
        order[v] = {-CountCommon(fits[v], open), (int)v};
      }, threads);
    std::sort(order.begin(), order.end());
    static constexpr int TRIES = 400;
    order.resize(std::min<size_t>(order.size(), TRIES));
    const std::vector<std::pair<int, Rule>> tries =
      ParallelMap(order, [&](const std::pair<int, int> &o) {
          std::pair<int, Rule> best = {0, Rule{}};
          if (o.first == 0) return best;
          const ViewsI &v = views[o.second];
          std::vector<Member> members;
          std::map<std::vector<int>, int> outlines;
          for (size_t i = 0; i < shapes.size(); i++) {
            const uint64_t both = fits[o.second][i / 64] & open[i / 64];
            if ((both >> (i % 64)) & 1) {
              members.push_back(shapes[i]);
              outlines[Outline(ToDouble(v), shapes[i])]--;
            }
          }
          // The most frequent outlines.
          std::vector<std::pair<int, std::vector<int>>> frequent;
          for (const auto &[outline, minus] : outlines)
            frequent.emplace_back(minus, outline);
          std::sort(frequent.begin(), frequent.end());
          for (size_t k = 0; k < frequent.size() && k < 4; k++) {
            auto rule = BestRule(v, frequent[k].second, members);
            if (rule.first > best.first) best = std::move(rule);
          }
          return best;
        }, threads);
    const auto best = std::max_element(
        tries.begin(), tries.end(), [](const auto &a, const auto &b) {
          return a.first < b.first;
        });
    CHECK(best->first > 0) << left << " shapes left";
    const Rule &rule = best->second;
    for (size_t i = 0; i < shapes.size(); i++) {
      const uint64_t bit = uint64_t{1} << (i % 64);
      if ((open[i / 64] & bit) && Works(rule, shapes[i])) {
        open[i / 64] &= ~bit;
        left--;
      }
    }
    rules.push_back(rule);
    if (rules.size() % 25 == 0 || left == 0)
      Print("{} rules; {} shapes left\n", rules.size(), left);
  }
  return rules;
}

int main(int argc, char **argv) {
  ANSI::Init();
  if (argc != 2 && argc != 3) {
    Print(stderr, "{}", USAGE);
    return 1;
  }
  const int threads = argc == 3 ? atoi(argv[2]) : 8;
  CHECK(threads > 0) << argv[2];

  const std::vector<Member> shapes = Shapes();
  Print("{} shapes need a passage.\n", shapes.size());
  const std::vector<ViewsI> views = AllViews(shapes, threads);
  const std::vector<Rule> rules = Cover(shapes, views, threads);
  CHECK(Util::WriteFile(argv[1], LeanText(rules))) << argv[1];
  Print("Wrote " AGREEN("{}") "\n", argv[1]);
  return 0;
}
