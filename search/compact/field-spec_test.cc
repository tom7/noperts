#include "field-spec.h"

#include <array>
#include <string>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "chart-poly.h"
#include "field-chart.h"
#include "field-poly.h"

static const char *const SPEC = R"(
# A comment.
field 2: theta + 1
theta 1.6180339887498949
corner 1, 8/5
corner 1, 13/8
vertex theta, 0, -1   # another one
vertex 1/2, theta^2, -(theta - 1)*2
basis 1, 0, 0
basis 0, 1, 0
basis 0, 0, 1
view 1, p, q
quaternion 1, a, b,
  a + b
mirror 3: 1, -theta, 0
parameters p, q; a, b
half = x0/2
quaternion_factor 7
region scaled: v0*p, r0*theta*b
region near: p/x0, 1 - x3,
  1 + x3

chart first
p = half*x1
q = half^2
a = x2*theta
b = -a
root 0 3/4, -1 1, 0 1/8, -1/2 1/2, 0 1
size x0^2
use near

chart second
p = x0*x1
q = 0
a = 0
b = x4/3
root 1/2 1, -1 1, 0 1, -1 1, -1 1
size 1
region far: x1
use scaled
region further: x2, x3
)";

static FieldPoly X(int i) { return FieldPoly::Variable(i); }

static void TestHeader() {
  const FieldCharts charts = ParseFieldSpec(SPEC);
  const FieldPoly theta = FieldPoly::Theta(), one(1);
  CHECK(charts.field.Degree() == 2);
  CHECK(charts.field.corners.size() == 2);
  CHECK(charts.vertices.size() == 2);
  CHECK(charts.vertices[0] == (FieldPolyVec{theta, FieldPoly(),
                                            FieldPoly(-1)}));
  CHECK(charts.vertices[1][1] == theta * theta);
  CHECK(charts.vertices[1][2] == FieldPoly(2) - FieldPoly(2) * theta);
  CHECK(charts.lean_form.view_factor == 1);
  CHECK(charts.lean_form.quaternion_factor == 7);
  CHECK(!charts.lean_form.quaternion_has_view_scale);
  CHECK(charts.basis[2] == (FieldPolyVec{FieldPoly(), FieldPoly(), one}));
}

static void TestCharts() {
  const FieldCharts charts = ParseFieldSpec(SPEC);
  CHECK(charts.charts.size() == 2);
  const FieldPoly theta = FieldPoly::Theta(), one(1);

  const FieldChart &first = charts.charts[0];
  CHECK(first.name == "first");
  CHECK(FieldPoly(2) * first.view[1] == X(0) * X(1));
  CHECK(FieldPoly(4) * first.view[2] == X(0) * X(0));
  CHECK(first.scalar == one);
  CHECK(first.rotation[1] == FieldPoly() - X(2) * theta);
  CHECK(first.rotation[2].IsZero());
  CHECK(first.multiplier_variable == 3);
  CHECK(first.mirror.has_value());
  CHECK(first.root.lo == (std::array<double, 5>{0.0, -1.0, 0.0, -0.5, 0.0}));
  CHECK(first.root.hi == (std::array<double, 5>{0.75, 1.0, 0.125, 0.5, 1.0}));
  CHECK(first.size == X(0) * X(0));
  CHECK(first.regions.size() == 1);
  CHECK(first.regions[0].name == "near");
  CHECK(first.regions[0].inequalities.size() == 3);
  // The names have the values of this chart.
  CHECK(FieldPoly(2) * first.regions[0].inequalities[0] == X(1));

  const FieldChart &second = charts.charts[1];
  CHECK(second.view[2].IsZero());
  CHECK(second.regions.size() == 3);
  CHECK(second.regions[2].name == "further");
  CHECK(second.regions[1].inequalities[1] == theta * X(4));
  CHECK(second.parameters.size() == 4);
  CHECK(second.parameters[1].of_view && second.parameters[1].name == "q");
  CHECK(!second.parameters[3].of_view && second.parameters[3].name == "b");
  CHECK(FieldPoly(3) * second.parameters[3].value == X(4));
}

// Several solids, which differ in two numbers.
static void TestValues() {
  std::string text = SPEC;
  const size_t begin = text.find("vertex theta, 0, -1");
  CHECK(begin != std::string::npos);
  text.insert(begin, "vertex a + 2*b, -b, theta\n"
              "numbers a, b\nvalues 1, 5\nvalues 2/3, 5\nvalues 1, 6\n");
  const FieldCharts charts = ParseFieldSpec(text);
  CHECK(charts.vertices.size() == 3);
  CHECK(charts.vertices[0] == (FieldPolyVec{FieldPoly(11), FieldPoly(-5),
                                            FieldPoly::Theta()}));
  CHECK(charts.more_vertices.size() == 2);
  CHECK(FieldPoly(3) * charts.more_vertices[0][0][0] == FieldPoly(32));
  CHECK(charts.more_vertices[1][0][1] == FieldPoly(-6));
  // The others don't have the numbers.
  CHECK(charts.more_vertices[1][1] == charts.vertices[1]);
  CHECK(charts.AllVertices().size() == 3);
  CHECK(charts.AllVertices()[2] == charts.more_vertices[1]);
  CHECK(ParseFieldSpec(SPEC).more_vertices.empty());
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestHeader();
  TestValues();
  TestCharts();

  Print("OK\n");
  return 0;
}
