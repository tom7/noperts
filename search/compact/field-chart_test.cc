#include "field-chart.h"

#include <array>
#include <optional>
#include <string>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "chart-poly.h"
#include "field-poly.h"
#include "field-spec.h"
#include "vec3.h"

// A cube, seen along the z axis: the inner one is rotated about this axis, so
// it doesn't fit. (The number theta isn't used.)
static const char *const CUBE = R"(
field 2: theta + 1
theta 1.6180339887498949
corner 1, 8/5
corner 1, 13/8
vertex 1, 1, 1
vertex -1, 1, 1
vertex -1, -1, 1
vertex 1, -1, 1
vertex 1, 1, -1
vertex -1, 1, -1
vertex -1, -1, -1
vertex 1, -1, -1
basis 1, 0, 0
basis 0, 1, 0
basis 0, 0, 1
view 0, 0, 1
quaternion 1, 0, 0, d
mirror 1: 1, 0, 0
parameters ; d
chart turn
d = x0
root 0 1/4, 0 1, 0 1, 0 1, 0 1
size x0
region small: 1 - 8*x0
region none: x1 - 1/2, x2 - 1/2
)";

static FieldCharts Cube() {
  std::string text = CUBE;
  // An empty list of names isn't allowed.
  const size_t line = text.find("parameters ; d");
  text.replace(line, 14, "zero = 0\nparameters zero; d");
  return ParseFieldSpec(text);
}

static FieldPoly X(int i) { return FieldPoly::Variable(i); }

// Four corners of the inner square, one on each side of the outer one.
static FieldWitness Turned() {
  // With n = (0, 0, 1), the direction n x c is (-c_y, c_x, 0).
  FieldWitness witness;
  witness.contacts = {
    FieldContact{.inner = 0, .outer = 0, .c = {1, 0, 0}},
    FieldContact{.inner = 1, .outer = 1, .c = {0, 1, 0}},
    FieldContact{.inner = 2, .outer = 2, .c = {-1, 0, 0}},
    FieldContact{.inner = 3, .outer = 3, .c = {0, -1, 0}},
  };
  return witness;
}

static void TestTurn() {
  const FieldCharts charts = Cube();
  const FieldChart &chart = charts.charts[0];
  const FieldPoly one(1), two(2), d = X(0);
  CHECK(NormSquared(chart) == one + d * d);
  // (1 + d^2) times the image of (1, 1, 1).
  CHECK(Turn(chart, charts.vertices[0]) ==
        (FieldPolyVec{one - d * d - two * d, one - d * d + two * d,
                      one + d * d}));
  // The mirror x = 0 contains the view and the axis, so this is
  // |m|^2 q^2 |n|^2.
  CHECK(CellInequality(chart) == one);
}

static void TestLeaf() {
  const FieldCharts charts = Cube();
  const FieldChart &chart = charts.charts[0];
  auto Test = [&](const FieldWitness &witness) {
    return TestFieldLeaf(charts, chart, chart.root, witness);
  };

  CHECK(Test(Turned()));

  {
    // The sum isn't 0.
    FieldWitness witness = Turned();
    witness.contacts.pop_back();
    CHECK(!Test(witness));
  }
  {
    // The outer vertices aren't extreme.
    FieldWitness witness = Turned();
    for (FieldContact &contact : witness.contacts) {
      contact.outer = (contact.outer + 2) % 4;
    }
    CHECK(!Test(witness));
  }
  {
    // The wrong corners of the inner square are inside.
    FieldWitness witness = Turned();
    for (FieldContact &contact : witness.contacts) {
      contact.inner = (contact.inner + 1) % 4;
    }
    CHECK(!Test(witness));
  }
  {
    // No direction.
    CHECK(!Test(FieldWitness{}));
    FieldWitness witness = Turned();
    for (FieldContact &contact : witness.contacts) contact.c = {0, 0, 0};
    CHECK(!Test(witness));
  }
  {
    // Vectors along the view, so the directions are 0.
    FieldWitness witness = Turned();
    witness.contacts.resize(2);
    witness.contacts[0].c = {0, 0, 1};
    witness.contacts[1].c = {0, 0, -1};
    CHECK(!Test(witness));
  }
  {
    // Each power of x0 has its own sum.
    FieldWitness witness = Turned();
    for (FieldContact &contact : witness.contacts) contact.power = 1;
    CHECK(Test(witness));
    witness.contacts[0].power = 0;
    CHECK(!Test(witness));
  }
}

// The leaf has to be correct for each solid.
static void TestSeveralSolids() {
  FieldCharts charts = Cube();
  const FieldChart &chart = charts.charts[0];
  // Twice the cube.
  std::vector<FieldPolyVec> twice;
  for (const FieldPolyVec &v : charts.vertices) {
    twice.push_back(Scale(v, FieldPoly(2)));
  }
  charts.more_vertices = {twice};
  CHECK(TestFieldLeaf(charts, chart, chart.root, Turned()));
  // Now the outer vertex of a contact isn't extreme.
  twice[2][1] = FieldPoly(-1);
  charts.more_vertices.push_back(twice);
  CHECK(!TestFieldLeaf(charts, chart, chart.root, Turned()));
}

static void TestMultipliers() {
  const FieldCharts charts = Cube();
  const FieldChart &chart = charts.charts[0];
  ChartBox box = chart.root;
  box.lo[0] = 0.125;
  // With these contacts, the sum is 32 (d - d^2) >= 7/2, and g is 1.
  for (int l0 : {0, 1, -1}) {
    for (int l1 : {0, 1, -1}) {
      FieldWitness witness = Turned();
      for (FieldContact &contact : witness.contacts) {
        for (auto &x : contact.c) x *= 4;
      }
      witness.multipliers = {l0, l1};
      CHECK(TestFieldLeaf(charts, chart, box, witness) ==
            (l0 >= 0 && l1 >= 0)) << l0 << " " << l1;
    }
  }
  {
    FieldWitness witness = Turned();
    witness.multipliers = {100, 0};
    CHECK(!TestFieldLeaf(charts, chart, box, witness));
  }
  {
    // The variable of the multiplier can be negative.
    ChartBox wide = box;
    wide.lo[1] = -1.0;
    FieldWitness witness = Turned();
    CHECK(TestFieldLeaf(charts, chart, wide, witness));
    witness.multipliers = {1, 1};
    CHECK(!TestFieldLeaf(charts, chart, wide, witness));
  }
}

static void TestDirection() {
  const FieldCharts charts = Cube();
  const FieldChart &chart = charts.charts[0];
  FieldWitness witness = Turned();
  const std::optional<FieldDirection> first =
    FindDirection(charts, chart, chart.root, witness);
  CHECK(first.has_value());
  CHECK(first.value().contact == 0);
  // n x (1, 0, 0) = (0, 1, 0)
  CHECK(first.value().basis == 1 && first.value().sign == 1);

  // Only the contacts with the smallest power count.
  witness.contacts[0].power = 1;
  witness.contacts[2].power = 1;
  const std::optional<FieldDirection> second =
    FindDirection(charts, chart, chart.root, witness);
  CHECK(second.has_value());
  CHECK(second.value().contact == 1);
  CHECK(second.value().basis == 0 && second.value().sign == -1);
}

static void TestRegion() {
  const FieldCharts charts = Cube();
  const FieldChart &chart = charts.charts[0];
  CHECK(!FindRegion(charts.field, chart, chart.root).has_value());
  ChartBox box = chart.root;
  box.lo[1] = 0.5;
  CHECK(!FindRegion(charts.field, chart, box).has_value());
  box.lo[2] = 0.5;
  CHECK(FindRegion(charts.field, chart, box) == 1);
  box.hi[0] = 0.125;
  CHECK(FindRegion(charts.field, chart, box) == 0);
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestTurn();
  TestLeaf();
  TestSeveralSolids();
  TestMultipliers();
  TestDirection();
  TestRegion();

  Print("OK\n");
  return 0;
}
