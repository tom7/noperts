#include "local-cert.h"

#include <array>
#include <cstdint>
#include <string_view>
#include <utility>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "bignum/polynomial.h"

static constexpr std::string_view CHART = R"(CHART Q214
BOX 0 1/8 -1/2 1 0 1 -1 1 -1 1
N
1 0 0 0 0 0 1
2 1 0 0 0 0 -1 0 1 2 0 0 3/4
0
W
1 1 0 1 1 0 1/2
1 1 0 1 0 1 1/2
1 1 0 1 0 0 -1/2
MULT 1
1 0 0 1 0 0 5
PAIRS 2
0 2 0
6 1 1
TREE
3
X
1
L 2 0 1 -2 3 1 -4 5 -6 7
L 0 0
END
)";

static void TestParse() {
  const std::vector<LocalChart> charts = ParseLocalCharts(CHART);
  CHECK(charts.size() == 1);
  const LocalChart &chart = charts[0];
  CHECK(chart.name == "Q214");
  CHECK(chart.region == 2);
  CHECK(chart.view_face == 1);
  CHECK(chart.rotation_face == 4);

  CHECK(chart.root[0].lo == 0 && chart.root[0].hi == BigRat(1, 8));
  CHECK(chart.root[1].lo == BigRat(-1, 2));

  const Polynomial s("s"), x1("x1"), x2("x2"), a("a");
  CHECK(chart.view[0] == Polynomial(1));
  CHECK(chart.view[1] == x1 * x2 * x2 * BigRat(3, 4) - s);
  CHECK(chart.view[2] == Polynomial(0));
  CHECK(chart.rotation[0] == s * x2 * a * BigRat(1, 2));
  CHECK(chart.mult.size() == 1);
  CHECK(chart.mult[0] == 5 * x2);

  CHECK(chart.pairs.size() == 2);
  CHECK(chart.pairs[1].inner == 6);
  CHECK(chart.pairs[1].outer == 1);
  CHECK(chart.pairs[1].power == 1);
}

static void TestParseTree() {
  const std::vector<LocalChart> charts = ParseLocalCharts(CHART);
  const ChartTree &tree = charts.at(0).tree;
  CHECK(tree.kind == ChartTree::Kind::SPLIT);
  CHECK(tree.axis == 3);
  CHECK(tree.low->kind == ChartTree::Kind::OUTSIDE);

  const ChartTree &high = *tree.high;
  CHECK(high.kind == ChartTree::Kind::SPLIT);
  CHECK(high.axis == 1);

  const ChartTree &leaf = *high.low;
  CHECK(leaf.kind == ChartTree::Kind::LEAF);
  CHECK(leaf.contacts.size() == 2);
  CHECK(leaf.contacts[0].pair == 0);
  CHECK((leaf.contacts[0].force == std::array<int64_t, 3>{1, -2, 3}));
  CHECK(leaf.contacts[1].pair == 1);
  CHECK((leaf.contacts[1].force == std::array<int64_t, 3>{-4, 5, -6}));
  CHECK(leaf.multipliers == std::vector<int64_t>{7});

  CHECK(high.high->kind == ChartTree::Kind::LEAF);
  CHECK(high.high->contacts.empty());
}

static void TestSplitBox() {
  const std::vector<LocalChart> charts = ParseLocalCharts(CHART);
  const ChartBox &root = charts.at(0).root;
  const auto &[low, high] = SplitBox(root, 1);
  CHECK(low[1].lo == BigRat(-1, 2) && low[1].hi == BigRat(1, 4));
  CHECK(high[1].lo == BigRat(1, 4) && high[1].hi == 1);
  for (int i : {0, 2, 3, 4}) {
    CHECK(low[i].lo == root[i].lo && low[i].hi == root[i].hi);
    CHECK(high[i].lo == root[i].lo && high[i].hi == root[i].hi);
  }
}

static void TestDot() {
  const Polynomial s("s"), a("a");
  const PolyVec v = {s, Polynomial(2), a};
  const PolyVec w = {a, s, Polynomial(-1)};
  CHECK(Dot(v, w) == s * a + 2 * s - a);
  CHECK(Dot(w, v) == Dot(v, w));
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestParse();
  TestParseTree();
  TestSplitBox();
  TestDot();

  Print("OK\n");
  return 0;
}
