#include "chart-search.h"

#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "chart-certificate.h"
#include "chart-spec.h"
#include "solid.h"

// A wedge at the axis of the Septopert. This is fast with a simple policy.
static void TestWedge() {
  const Solid solid = ReadSolid("solids/septopert.txt");
  const ChartFamily family =
    GetChartFamily(ReadChartFamilies("charts/septopert.txt"), "A1");
  const ChartSearchOptions options = {.level = 0, .max_depth = 10};
  const std::vector<ChartCertificate> certificates =
    SearchCharts(solid, {family}, options, 4);
  CHECK(certificates.size() == family.Faces().size());
  int leaves = 0;
  for (const ChartCertificate &certificate : certificates) {
    CHECK(certificate.family == "A1");
    CHECK(certificate.tree.Count(ChartTree::Kind::OPEN) == 0);
    leaves += certificate.tree.Count(ChartTree::Kind::LEAF);
  }
  CHECK(leaves >= 18 && leaves < 60) << leaves;
}

// With depth 0, boxes that need splits stay open.
static void TestDepth() {
  const Solid solid = ReadSolid("solids/septopert.txt");
  const ChartFamily family =
    GetChartFamily(ReadChartFamilies("charts/septopert.txt"), "A1");
  const ChartSearchOptions options = {.level = 1, .max_depth = 0};
  int open = 0;
  for (const ChartCertificate &certificate :
       SearchCharts(solid, {family}, options, 4)) {
    CHECK(certificate.tree.Count(ChartTree::Kind::SPLIT) == 0);
    open += certificate.tree.Count(ChartTree::Kind::OPEN);
  }
  CHECK(open > 0);
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestWedge();
  TestDepth();

  Print("OK\n");
  return 0;
}
