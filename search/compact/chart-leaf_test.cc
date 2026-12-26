#include "chart-leaf.h"

#include <cstdint>
#include <optional>
#include <string>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "chart-certificate.h"
#include "chart-poly.h"
#include "chart-spec.h"
#include "chart.h"
#include "solid.h"

static void TestCost() {
  ChartWitness witness;
  witness.contacts = {{{0, 0, 0}, {1, -2, 30}}, {{1, 1, 0}, {-1, 2, -30}}};
  witness.multipliers = {12, 0};
  Chart chart;
  // 32 + (1 + 2 + 2) + (2 + 1 + 3).
  CHECK(WitnessCost(chart, witness) == 43);
  chart.multipliers.resize(1);
  CHECK(WitnessCost(chart, witness) == 45);
  chart.multipliers.resize(2);
  CHECK(WitnessCost(chart, witness) == 46);
}

// Checks the leaves of a tree, and that changed ones are wrong.
static int CheckLeaves(const Chart &chart, const ChartTree &tree,
                       const ChartBox &box) {
  if (tree.kind == ChartTree::Kind::SPLIT) {
    const auto &[low, high] = box.Halves(tree.axis);
    return CheckLeaves(chart, tree.halves[0], low) +
      CheckLeaves(chart, tree.halves[1], high);
  }
  if (tree.kind != ChartTree::Kind::LEAF) return 0;
  CHECK(TestChartLeaf(chart, box, tree.witness, false)) << chart.name;

  // The sum isn't 0.
  ChartWitness wrong = tree.witness;
  wrong.contacts[0].c[0]++;
  CHECK(!TestChartLeaf(chart, box, wrong, false));
  // The opposite directions.
  wrong = tree.witness;
  for (ChartContact &contact : wrong.contacts) {
    for (int64_t &x : contact.c) x = -x;
  }
  CHECK(!TestChartLeaf(chart, box, wrong, false));
  wrong = tree.witness;
  wrong.multipliers[0] = -1;
  CHECK(!TestChartLeaf(chart, box, wrong, false));
  CHECK(!TestChartLeaf(chart, box, ChartWitness(), false));
  return 1;
}

static void TestKnownLeaves() {
  const Solid solid = ReadSolid("solids/tetoct.txt");
  const std::vector<ChartFamily> families =
    ReadChartFamilies("charts/tetoct.txt");
  int leaves = 0;
  for (const ChartCertificate &certificate :
       ReadChartCertificates("charts/tetoct.cert")) {
    const Chart chart = MakeChart(
        solid, GetChartFamily(families, certificate.family), certificate.face);
    leaves += CheckLeaves(chart, certificate.tree, chart.root);
  }
  CHECK(leaves == 55) << leaves;
}

static void TestClose(bool strict) {
  const Solid solid = ReadSolid("solids/septopert.txt");
  const ChartFamily family =
    GetChartFamily(ReadChartFamilies("charts/septopert.txt"), "A1");
  int closed = 0;
  for (int face = 0; face < 6; face++) {
    const Chart chart =
      MakeChart(solid, family, {.region = 1, .rotation_face = face});
    ChartLeafSearch search(chart, strict);
    const ChartLeafSearch::Result result = search.Close(chart.root);
    if (!result.witness.has_value()) continue;
    closed++;
    CHECK(result.margin > 0.0);
    const ChartWitness &witness = result.witness.value();
    CHECK(TestChartLeaf(chart, chart.root, witness, strict));
    const ChartWitness smaller = search.Shorten(chart.root, witness);
    CHECK(TestChartLeaf(chart, chart.root, smaller, strict));
    CHECK(WitnessCost(chart, smaller) <= WitnessCost(chart, witness));
    CHECK(search.NumPrograms() > 0);
  }
  CHECK(closed > 0);
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestCost();
  TestKnownLeaves();
  TestClose(false);
  TestClose(true);

  Print("OK\n");
  return 0;
}
