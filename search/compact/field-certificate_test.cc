#include "field-certificate.h"

#include <array>
#include <cstdint>
#include <string>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "chart-poly.h"
#include "field-chart.h"
#include "field-poly.h"
#include "field-spec.h"
#include "vec3.h"

static const char *const SPEC = R"(
field 2: theta + 1
theta 1.6180339887498949
corner 1, 8/5
corner 1, 13/8
vertex theta, 0, -1
vertex 1/2, theta^2, -2
vertex 0, 0, theta/3
basis 1, theta, 0
basis 0, 1, 0
basis 0, 0, 1
view 1, p, q
quaternion 1, a, 0, theta
mirror 3: 1, -theta, 0
view_factor 3
quaternion_factor 5 view
parameters p, q; a
chart first
p = x0*x1
q = x0^2/7
a = x2*theta
root 0 3/4, -1 1, 0 1/8, -1/2 1/2, 0 1
size x0^2
region near: x1, 1 - x3
region far: x4
chart second
p = 0
q = 0
a = x2 - 3*theta*x1
root 1/2 1, -1 1, 0 1, -1 1, -1 1
size 1
)";

static FieldTree Leaf(int64_t l0) {
  FieldTree tree = {.kind = FieldTree::Kind::LEAF};
  tree.witness.multipliers = {l0, 5};
  tree.witness.contacts = {
    FieldContact{.inner = 0, .outer = 2, .power = 0, .c = {1, -2, 1000000}},
    FieldContact{.inner = 1, .outer = 0, .power = 1, .c = {0, 0, -7}}};
  return tree;
}

static void TestRoundTrip() {
  FieldCharts charts = ParseFieldSpec(SPEC);
  FieldTree split = {.kind = FieldTree::Kind::SPLIT, .axis = 4};
  split.halves = {FieldTree{.kind = FieldTree::Kind::SKIP, .region = 1},
                  Leaf(0)};
  charts.charts[0].tree = {.kind = FieldTree::Kind::SPLIT, .axis = 1};
  charts.charts[0].tree.halves = {split, Leaf(3)};
  charts.charts[1].tree = Leaf(12);
  charts.more_vertices = {charts.vertices, charts.vertices};
  charts.more_vertices[1][2][0] = FieldPoly(5);

  const std::string text = FieldCertificateToString(charts);
  const FieldCharts copy = ParseFieldCertificate(text);
  CHECK(FieldCertificateToString(copy) == text);

  const Field &field = charts.field;
  CHECK(copy.field.rule == field.rule);
  CHECK(copy.field.corners == field.corners);
  CHECK(copy.vertices.size() == 3);
  CHECK(copy.vertices[1][1] == Reduce(field, charts.vertices[1][1]));
  CHECK(copy.more_vertices.size() == 2);
  CHECK(copy.more_vertices[0] == copy.vertices);
  CHECK(copy.more_vertices[1][1] == copy.vertices[1]);
  CHECK(copy.more_vertices[1][2][0] == FieldPoly(5));
  CHECK(copy.basis == charts.basis);
  CHECK(copy.lean_form.view_factor == 3);
  CHECK(copy.lean_form == charts.lean_form);
  CHECK(copy.charts.size() == 2);
  for (int i = 0; i < 2; i++) {
    const FieldChart &a = charts.charts[i], &b = copy.charts[i];
    CHECK(a.name == b.name);
    CHECK(a.view == b.view);
    CHECK(a.scalar == b.scalar);
    CHECK(a.rotation == b.rotation);
    CHECK(a.mirror == b.mirror);
    CHECK(a.multiplier_variable == b.multiplier_variable);
    CHECK(a.root.lo == b.root.lo && a.root.hi == b.root.hi);
    CHECK(a.regions.size() == b.regions.size());
    for (size_t r = 0; r < a.regions.size(); r++) {
      CHECK(a.regions[r].name == b.regions[r].name);
      CHECK(a.regions[r].inequalities == b.regions[r].inequalities);
    }
    CHECK(a.parameters.size() == b.parameters.size());
    for (size_t p = 0; p < a.parameters.size(); p++) {
      CHECK(a.parameters[p].of_view == b.parameters[p].of_view);
      CHECK(a.parameters[p].name == b.parameters[p].name);
      CHECK(a.parameters[p].value == b.parameters[p].value);
    }
    CHECK(a.tree == b.tree);
  }
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestRoundTrip();

  Print("OK\n");
  return 0;
}
