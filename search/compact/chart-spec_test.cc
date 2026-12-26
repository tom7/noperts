#include "chart-spec.h"

#include <set>
#include <string>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"

static void TestParse() {
  const std::vector<ChartFamily> families = ParseChartFamilies(R"(
# A comment.
chart X
region here
kind point
e 1 2 3
b1 0 1 0   # Another one.
b2 0 0 -1
size 1/8
wedge
w0 1 0 0
w1 0 1 0
w2 0 0 1
scalar 2
mirror 0 1 1 0
loose 0 1

chart Y
region there
kind curve
e 1 0 0
b1 0 1 0
b2 0 0 1
size 1/4
curve_range -1/2 1/4
curve_denominator 8
w0 1 0 0
w1 0 1 0
w2 0 0 1
chamber 1 -1
skip 2 1 5
unused 3 4
depth 7
lean Name Some.Type c
)");
  CHECK(families.size() == 2);

  const ChartFamily &x = GetChartFamily(families, "X");
  CHECK(x.region == "here");
  CHECK(!x.curve && x.wedge);
  CHECK(x.e == (Int3{1, 2, 3}));
  CHECK(x.b2 == (Int3{0, 0, -1}));
  CHECK(x.size == BigRat(1, 8));
  CHECK(x.spin_power == 0 && x.spin_factor == 1 && x.scalar == 2);
  CHECK(x.mirror.has_value() && x.mirror.value()[2] == 1);
  CHECK(x.loose.size() == 1 && x.unused.empty());

  const ChartFamily &y = GetChartFamily(families, "Y");
  CHECK(y.curve && !y.wedge);
  CHECK(y.curve_low == BigRat(-1, 2) && y.curve_high == BigRat(1, 4));
  CHECK(y.chamber.size() == 1 && y.chamber[0][1] == -1);
  CHECK(y.unused == (std::vector<int>{3, 4}));
  CHECK(y.max_depth == 7);
  CHECK(y.curve_denominator == 8);
  CHECK(y.lean_name == "Name" && y.lean_type == "Some.Type" &&
        y.lean_prefix == "c");
  CHECK(!y.mirror.has_value());
}

// The number of charts for each family, as in proof/Compact/SpecialCharts.lean.
static void TestFaces() {
  std::vector<ChartFamily> families = ReadChartFamilies("charts/septopert.txt");
  // A view where nothing is special.
  families.push_back(GetChartFamily(
      ReadChartFamilies("charts/septopert-classic.txt"), "G"));
  auto NumFaces = [&](const std::string &name) {
    const std::vector<ChartFace> faces =
      GetChartFamily(families, name).Faces();
    CHECK(std::set<ChartFace>(faces.begin(), faces.end()).size() ==
          faces.size());
    return (int)faces.size();
  };
  CHECK(NumFaces("M") == 24);
  // Only two faces of a wedge.
  CHECK(NumFaces("A1") == 18);
  CHECK(NumFaces("A2") == 18);
  CHECK(NumFaces("P") == 18);
  CHECK(NumFaces("R") == 18);
  CHECK(NumFaces("R0") == 3);
  CHECK(NumFaces("U") == 17);
  CHECK(NumFaces("G") == 30);
}

// The charts for regions that the solid doesn't have are ignored.
static void TestFamiliesOfSolid() {
  const std::vector<ChartFamily> families =
    ReadChartFamilies("charts/septopert.txt");
  auto Num = [&](const std::string &solid) {
    return FamiliesOfSolid(families, ReadSolid("solids/" + solid + ".txt"))
      .size();
  };
  CHECK(Num("septopert") == 7);
  CHECK(Num("septopert-m18") == 4);
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestParse();
  TestFaces();
  TestFamiliesOfSolid();

  Print("OK\n");
  return 0;
}
