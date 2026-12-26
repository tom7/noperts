#include "field-search.h"

#include <array>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "chart-poly.h"
#include "field-certificate.h"
#include "field-chart.h"
#include "field-spec.h"

static const FieldChart &Find(const FieldCharts &charts,
                              std::string_view name) {
  for (const FieldChart &chart : charts.charts) {
    if (chart.name == name) return chart;
  }
  LOG(FATAL) << "No chart " << name;
}

// Whether the leaves are correct and no box is open.
static bool Correct(const FieldCharts &charts, const FieldChart &chart,
                    const FieldTree &tree, const ChartBox &box) {
  switch (tree.kind) {
  case FieldTree::Kind::SPLIT: {
    const auto &[low, high] = box.Halves(tree.axis);
    return Correct(charts, chart, tree.halves[0], low) &&
      Correct(charts, chart, tree.halves[1], high);
  }
  case FieldTree::Kind::SKIP:
    return FindRegion(charts.field, chart, box).has_value();
  case FieldTree::Kind::LEAF:
    return TestFieldLeaf(charts, chart, box, tree.witness);
  case FieldTree::Kind::OPEN:
    break;
  }
  return false;
}

static void TestSnubCube() {
  const FieldCharts charts = ReadFieldSpec("charts/snub-cube.field");
  // The curve of the ties is in the first one.
  for (const std::string_view name : {"tie_xp", "one_xp", "corner_t"}) {
    const FieldChart &chart = Find(charts, name);
    FieldSearch search(charts, chart, 10);
    const FieldTree tree = search.MakeTree();
    CHECK(search.OpenBoxes().empty()) << name;
    CHECK(search.NumPrograms() > 0);
    CHECK(Correct(charts, chart, tree, chart.root)) << name;
    CHECK(tree.Count(FieldTree::Kind::LEAF) > 0) << name;
  }
}

// These need equalities at the exact golden ratio, and the second one a mirror.
static void TestGolden() {
  for (const auto &[file, name] :
       std::vector<std::pair<std::string, std::string>>{
           {"tube", "tube_m1"}, {"m", "m_far_A_m2"}, {"cap", "cap_far_A_p3"}}) {
    const FieldCharts charts =
      ReadFieldSpec("charts/deltoidal-hexecontahedron-" + file + ".field");
    const FieldChart &chart = Find(charts, name);
    FieldSearch search(charts, chart, 10);
    const FieldTree tree = search.MakeTree();
    CHECK(search.OpenBoxes().empty()) << name;
    CHECK(Correct(charts, chart, tree, chart.root)) << name;
  }
}

// The trees for the snub cube are also correct for the solids near it, so no
// linear program is needed.
static void TestStart() {
  FieldCharts charts = ReadFieldSpec("charts/snub-cube-curve.field");
  CHECK(charts.more_vertices.size() == 6);
  const FieldCharts start = ReadFieldCertificate("charts/snub-cube-curve.cert");
  for (const std::string_view name : {"tie_xp", "one_xp", "corner_t"}) {
    FieldChart chart = Find(charts, name);
    chart.tree = Find(start, name).tree;
    FieldSearch search(charts, chart, 10);
    const FieldTree tree = search.MakeTree();
    CHECK(tree == chart.tree) << name;
    CHECK(search.NumPrograms() == 0) << name;
    CHECK(Correct(charts, chart, tree, chart.root)) << name;
  }

  // A leaf that isn't correct is replaced.
  charts = ReadFieldSpec("charts/snub-cube.field");
  FieldChart chart = Find(charts, "one_xp");
  chart.tree = {.kind = FieldTree::Kind::LEAF};
  FieldSearch search(charts, chart, 10);
  const FieldTree tree = search.MakeTree();
  CHECK(search.NumPrograms() > 0);
  CHECK(Correct(charts, chart, tree, chart.root));
}

// With rational coefficients a corner has only one coordinate. The search once
// read a second one, outside of the array.
static void TestRational() {
  FieldCharts charts = ReadFieldSpec("charts/snub-cube-curve.field");
  CHECK(charts.field.Degree() == 1);
  CHECK(charts.field.corners.size() == 1);
  CHECK(charts.field.corners[0].size() == 1);
  // One solid is enough here.
  charts.more_vertices.clear();
  const FieldChart &chart = Find(charts, "two_mp_yp");
  FieldSearch search(charts, chart, 10);
  const FieldTree tree = search.MakeTree();
  CHECK(search.OpenBoxes().empty());
  CHECK(search.NumPrograms() > 0);
  CHECK(Correct(charts, chart, tree, chart.root));
}

static void TestLimit() {
  // This one can't be closed at once.
  const FieldCharts charts = ReadFieldSpec("charts/snub-cube.field");
  const FieldChart &chart = Find(charts, "tie_xp");
  FieldSearch search(charts, chart, 0);
  CHECK(search.MakeTree().kind == FieldTree::Kind::OPEN);
  CHECK(search.OpenBoxes().size() == 1);
  CHECK(search.OpenBoxes()[0].lo == chart.root.lo);
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestSnubCube();
  TestGolden();
  TestStart();
  TestRational();
  TestLimit();

  Print("OK\n");
  return 0;
}
