#include <cmath>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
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
#include "formulas.h"
#include "leaf-search.h"
#include "linear.h"
#include "randutil.h"

// As in Check.lean.
static void TestDegrees() {
  CHECK(GetChart("triangle").degree == (Degree{3, 5, 7, 3}));
  CHECK(GetChart("small-triangle").degree == (Degree{5, 5, 7, 3}));
  CHECK(GetChart("hexagon").degree == (Degree{3, 4, 5, 3}));
}

// The three faces of a vertex meet there, and it is inside the other ones.
static void TestVertices() {
  ArcFour rc("vertices");
  for (const char *name : {"triangle", "small-triangle", "hexagon"}) {
    const Chart &chart = GetChart(name);
    for (int i = 0; i < 100; i++) {
      Point x;
      for (double &c : x) c = 0.05 + 0.9 * RandDouble(&rc);
      if (chart.family == Family::SMALL_TRIANGLE) x[0] *= 0.375;
      const SevenFaces<double> solid(chart.family, x);
      for (int f = 0; f < NUM_FACES; f++) {
        std::vector<double> on, off;
        for (int v = 0; v < NUM_VERTICES; v++) {
          const auto &[a, b, z, w] = solid.Vertex(v);
          const Three<double> point = {a / w, b / w, z / w};
          bool is_on = false;
          for (int g : VertexFaces(chart.family)[v]) is_on = is_on || g == f;
          (is_on ? on : off).push_back(Pair(solid.Normal(f), point));
        }
        CHECK(on.size() >= 3);
        for (double value : on) {
          CHECK(std::abs(value - on[0]) < 1e-9) << name << " " << f;
        }
        for (double value : off) CHECK(value < on[0]) << name << " " << f;
      }
    }
  }
}

static void TestLinear() {
  SymmetricMatrix<2> a = {{{4.0, 0.0}, {2.0, 3.0}}};
  Vector<2> b = {10.0, 8.0};
  CHECK(SolveInPlace<2>(&a, &b));
  CHECK(std::abs(b[0] - 1.75) < 1e-12 && std::abs(b[1] - 1.5) < 1e-12);
  SymmetricMatrix<2> bad = {{{1.0, 0.0}, {2.0, 1.0}}};
  CHECK(!SolveInPlace<2>(&bad, &b));
}

static void TestLeaf() {
  ArcFour rc("leaf");
  for (const char *name : {"triangle", "small-triangle", "hexagon"}) {
    const Chart &chart = GetChart(name);
    const Box box{.level = {6, 5, 5, 5}, .place = {20, 11, 9, 17}};
    const std::vector<Start> starts =
      FindStarts(chart, box.Center(), {}, 60, &rc);
    CHECK(!starts.empty());
    const std::optional<Leaf> leaf = FindLeaf(chart, box, starts);
    CHECK(leaf.has_value()) << name;
    CHECK(LeafIsCorrect(chart, box, leaf.value()));

    // The inequalities are also true at points of the box.
    for (int i = 0; i < 100; i++) {
      Point t, x = box.Center();
      for (int j = 0; j < NUM_PARAMETERS; j++) {
        t[j] = 2.0 * RandDouble(&rc) - 1.0;
        x[j] += box.Half(j) * t[j];
      }
      Witness witness;
      for (int j = 0; j < NUM_WITNESS; j++) {
        const auto &a = leaf->a[j];
        witness[j] = a[0];
        for (int k = 0; k < NUM_PARAMETERS; k++) witness[j] += a[k + 1] * t[k];
      }
      const PointSystem system =
        MakePointSystem(chart, chart.kinds[leaf->kind], x);
      CHECK(Smallest(LeftSides(system, witness)) > 0.0);
    }

    // The opposite view is wrong.
    Leaf wrong = leaf.value();
    for (int j = 0; j < NUM_VIEW; j++) {
      for (int64_t &a : wrong.a[j]) a = -a;
    }
    SetDigits(&wrong);
    CHECK(!LeafIsCorrect(chart, box, wrong));
  }
}

static void TestCertificate() {
  Certificate certificate{.chart = "hexagon"};
  auto tree = std::make_unique<Tree>();
  tree->type = Tree::Type::SPLIT;
  tree->axis = 2;
  tree->low = std::make_unique<Tree>();
  tree->high = std::make_unique<Tree>();
  Tree &leaf = *tree->high;
  leaf.type = Tree::Type::LEAF;
  leaf.leaf.kind = 7;
  leaf.leaf.a[3] = {-100, 7, -8, 0, 3};
  SetDigits(&leaf.leaf);
  CHECK(leaf.leaf.constant_digits == 8);
  CHECK(leaf.leaf.slope_digits == 4);
  CHECK(tree->NumLeaves() == 2 && tree->Depth() == 1);
  CHECK(PackTree(*tree).size == 3 + 3 + 17 + 9 * 8 + 36 * 4);

  certificate.trees.push_back(std::move(tree));
  const std::string text = CertificateToString(certificate);
  CHECK(CertificateToString(ParseCertificate(text)) == text);
}

int main(int argc, char **argv) {
  ANSI::Init();
  TestDegrees();
  TestVertices();
  TestLinear();
  TestLeaf();
  TestCertificate();
  Print("OK\n");
  return 0;
}
