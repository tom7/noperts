// Writes the exact local charts of a solid (from local.cc) as LocalCert.lean, on
// standard output. A summary goes to standard error.
//
// The polynomials and root boxes of the charts are compared with those of the
// Lean proof. FAMILIES has the data of proof/Compact/SpecialCharts.lean and of
// proof/CompactSeptopertClassic/SeptopertClassic.lean, and ExpectedPose makes
// the charts as LocalSpec.lean does.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <format>
#include <map>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "base/print.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "bignum/polynomial.h"
#include "chart-pack.h"
#include "local-cert.h"
#include "solid.h"
#include "util.h"

using IntVec = std::array<int, 3>;

static constexpr std::array<IntVec, 3> UNIT_VECTORS = {{
  {1, 0, 0}, {0, 1, 0}, {0, 0, 1},
}};

// 2^20: the vertices of Septopert Classic are integers over this.
static constexpr int E20 = 1048576;

// The charts at a special view or curve; one file.
struct Family {
  std::string_view name;
  // The special view, and the directions of the view offset.
  IntVec e, b1, b2;
  // The directions of the rotation. The third one has the factor l s^k.
  std::array<IntVec, 3> w = UNIT_VECTORS;
  int k = 0;
  int l = 1;
  // The scalar part of the quaternion.
  int q = 1;
  // The view here is this multiple of the one in the file.
  int view_scale = 1;
  // The largest s is 1 / k.
  int inverse_size = 1;
  // Only offsets that aren't negative.
  bool wedge = false;
  // The special views are a curve, not a point: e + t b2, with t in units of
  // 1 / curve_den.
  bool curve = false;
  int curve_low = 0, curve_high = 0, curve_den = 1;
  // The view is on the mirror, and there are multipliers.
  bool mirror = false;
  // In region 2, only these view faces meet the chamber.
  std::vector<int> view_faces;
  // The proof doesn't need the other rotation faces.
  std::vector<int> rotation_faces = {0, 1, 2, 3, 4, 5};
};

static const std::vector<Family> FAMILIES = {
  // The mirror.
  {.name = "M",
   .e = {1, 0, -1}, .b1 = {0, 1, 0}, .b2 = {0, 0, 1},
   .w = {{{0, 1, 0}, {1, 0, 1}, {1, 0, -1}}}, .k = 1, .l = 4, .q = 2,
   .inverse_size = 4, .mirror = true, .view_faces = {0, 1, 2}},
  // The axis, two wedges.
  {.name = "A1",
   .e = {1, 1, 1}, .b1 = {1, 1, -2}, .b2 = {2, 0, -2},
   .w = {{{1, -1, 0}, {1, 1, -2}, {1, 1, 1}}},
   .inverse_size = 16, .wedge = true, .view_faces = {0, 2}},
  {.name = "A2",
   .e = {4, 4, 4}, .b1 = {8, 0, -8}, .b2 = {6, -3, -3},
   .w = {{{1, -1, 0}, {1, 1, -2}, {1, 1, 1}}}, .view_scale = 4,
   .inverse_size = 16, .wedge = true, .view_faces = {0, 2}},
  // The view (1, 0, 0).
  {.name = "U",
   .e = {1, 0, 0}, .b1 = {0, 1, 0}, .b2 = {0, 0, 1},
   .w = {{{0, 1, 0}, {0, 0, 1}, {1, 0, 0}}}, .k = 1, .l = 8, .q = 2,
   .inverse_size = 8, .view_faces = {0, 3}},
  // The arc from there.
  {.name = "R",
   .e = {1, 0, 0}, .b1 = {0, 1, 0}, .b2 = {0, 0, -1}, .q = 2,
   .inverse_size = 8, .curve = true,
   .curve_low = 1, .curve_high = 3, .curve_den = 8, .view_faces = {0, 1}},
  // Its beginning; for the rotation face that U lacks.
  {.name = "R0",
   .e = {1, 0, 0}, .b1 = {0, 1, 0}, .b2 = {0, 0, -1}, .q = 2,
   .inverse_size = 8, .curve = true,
   .curve_low = 0, .curve_high = 1, .curve_den = 8, .view_faces = {0, 1},
   .rotation_faces = {5}},
  // The strip.
  {.name = "P",
   .e = {2, 1, 0}, .b1 = {1, -2, 1}, .b2 = {-1, 2, 5},
   .inverse_size = 16, .curve = true,
   .curve_low = -8, .curve_high = 32, .curve_den = 256, .view_faces = {0, 1}},
  // Septopert Classic: the view along the edge 2-6.
  {.name = "E",
   .e = {841858, 841858, -426431}, .b1 = {E20, 0, -E20}, .b2 = {0, -E20, E20},
   .q = 2, .view_scale = E20,
   .inverse_size = 16, .view_faces = {0, 1, 2, 3}},
  // The view along the edge 0-4.
  {.name = "G",
   .e = {988426, 376317, -279863}, .b1 = {0, 0, E20}, .b2 = {0, E20, 0},
   .q = 2, .view_scale = E20,
   .inverse_size = 8, .view_faces = {0, 1, 2, 3}},
  // The face 026 is edge-on.
  {.name = "W0",
   .e = {841858, 841858, -426431}, .b1 = {0, 0, -E20}, .b2 = {E20, 0, -E20},
   .q = 2, .view_scale = E20, .inverse_size = 16, .curve = true,
   .curve_low = 4, .curve_high = 48, .curve_den = 64, .view_faces = {0, 1}},
  // The face 126 is edge-on.
  {.name = "W1",
   .e = {841858, 841858, -426431}, .b1 = {0, 0, -E20}, .b2 = {0, -E20, E20},
   .q = 2, .view_scale = E20, .inverse_size = 8, .curve = true,
   .curve_low = 28, .curve_high = 40, .curve_den = 64, .view_faces = {0, 1}},
};

// The charts of a file give fields of a structure in Lean: the prefix, then the
// region, then the view face in region 2.
struct CertFile {
  std::string_view family;
  std::string_view prefix;
};

// The tests for a region; one theorem.
struct RegionTests {
  std::string_view name;
  std::string_view statement;
  std::vector<CertFile> files;
};

static const RegionTests TESTS_M = {"M", "TestsM", {{"M", "c"}}};
static const RegionTests TESTS_A = {"A", "TestsA", {{"A1", "a"}, {"A2", "b"}}};
static const RegionTests TESTS_U =
  {"U", "TestsU", {{"R", "arc"}, {"R0", "corner"}, {"U", "c"}}};
static const RegionTests TESTS_P = {"P", "curveP.Tests", {{"P", "c"}}};

static const std::map<std::string_view, std::vector<RegionTests>> SOLIDS = {
  {"Septopert", {TESTS_M, TESTS_A, TESTS_U, TESTS_P}},
  {"SeptopertM12", {TESTS_M, TESTS_A, TESTS_U, TESTS_P}},
  {"SeptopertM18", {TESTS_M, TESTS_U}},
  {"SeptopertClassic", {TESTS_M,
    {"E", "pointE.Tests", {{"E", "c"}}},
    {"G", "pointG.Tests", {{"G", "c"}}},
    {"W0", "curveW0.Tests", {{"W0", "c"}}},
    {"W1", "curveW1.Tests", {{"W1", "c"}}}}},
};

// SOLID is the name of the solid.
static constexpr std::string_view HEADER = R"(module

public import CompactSOLID.SOLID

@[expose] public section

/-!
# The certificates of the local charts

This file is generated by `search/compact-septopert`. `Compact/SpecialCharts.lean` has the statements, and `Compact/LocalPack.lean` the format of the numbers.
-/

namespace CompactSOLID

open Compact.Local

set_option maxRecDepth 100000

)";

// The solid in Lean: `septopert` for Septopert.
static std::string LeanName(std::string name) {
  name[0] = 's';
  return name;
}

static const Family &GetFamily(std::string_view name) {
  for (const Family &family : FAMILIES) {
    if (family.name == name) return family;
  }
  LOG(FATAL) << "No family " << name;
}
static PolyVec operator+(const PolyVec &a, const PolyVec &b) {
  return {a[0] + b[0], a[1] + b[1], a[2] + b[2]};
}

static PolyVec operator*(const Polynomial &p, const IntVec &v) {
  return {p * v[0], p * v[1], p * v[2]};
}

static Polynomial Sign(int face) { return Polynomial(face % 2 == 0 ? 1 : -1); }

// The view and the rotation of a chart, as in LocalSpec.lean.
static std::pair<PolyVec, PolyVec> ExpectedPose(const Family &family,
                                                const LocalChart &chart) {
  const Polynomial one(1);
  const Polynomial s("s"), x1("x1"), x2("x2");
  const bool first = chart.region == 1;

  // The view is a multiple of e + c1 b1 + c2 b2.
  Polynomial c1, c2;
  if (family.curve) {
    c1 = s * (first ? x2 : Sign(chart.view_face));
    c2 = x1;

  } else if (first) {
    c1 = s * x1;
    c2 = s * x2;

  } else if (chart.view_face < 2) {
    c1 = s * Sign(chart.view_face);
    c2 = s * x1;

  } else {
    c1 = s * x1;
    c2 = s * Sign(chart.view_face);
  }
  PolyVec view = one * family.e + c1 * family.b1 + c2 * family.b2;
  for (Polynomial &p : view) p = p * BigRat(1, family.view_scale);

  // One component is 1 or -1, and the others are a and b.
  std::array<Polynomial, 3> u;
  const int face_axis = chart.rotation_face / 2;
  u[face_axis] = Sign(chart.rotation_face);
  u[face_axis == 0 ? 1 : 0] = Polynomial("a");
  u[face_axis == 2 ? 1 : 2] = Polynomial("b");
  u[2] = u[2] * Polynomial("s", family.k) * family.l;

  const Polynomial size = (first ? s : s * x2) * BigRat(1, family.q);
  PolyVec rotation;
  for (int i = 0; i < 3; i++) {
    rotation = rotation + (size * u[i]) * family.w[i];
  }
  return {view, rotation};
}

// The first multiplier of a mirror chart, from the view and the rotation.
static Polynomial MirrorPolynomial(const PolyVec &view,
                                   const PolyVec &rotation) {
  // The cross product and the dot product of (1, 0, -1) with the view.
  const PolyVec y = {view[1], -(view[0] + view[2]), view[1]};
  const Polynomial along = view[0] - view[2];
  const Polynomial wy = Dot(rotation, y);
  return Dot(y, y) - 2 * (along * wy) - wy * wy;
}

static void CheckPolynomials(const Family &family, int64_t unit,
                             const LocalChart &chart) {
  const auto &[view, rotation] = ExpectedPose(family, chart);
  CHECK(view == chart.view) << chart.name << " has another view.";
  CHECK(rotation == chart.rotation) << chart.name << " has another rotation.";

  std::vector<Polynomial> mult;
  if (family.mirror) {
    mult.push_back(MirrorPolynomial(view, rotation) * BigRat(unit));
    if (chart.region == 2) mult.push_back(mult[0] * Polynomial("x2"));
  }
  CHECK(mult == chart.mult) << chart.name << " has other multipliers.";
}

// The root box of a chart, as in SpecialCharts.lean.
static ChartBox ExpectedRoot(const Family &family, const LocalChart &chart) {
  const BigRat zero(0), one(1), minus_one(-1);
  const Interval all = {minus_one, one}, half = {zero, one};
  const Interval offset = family.wedge ? half : all;
  ChartBox root = {{
    {zero, BigRat(1, family.inverse_size)},
    offset, chart.region == 2 ? half : offset, all, all,
  }};
  if (family.curve) {
    root[1] = {BigRat(family.curve_low, family.curve_den),
               BigRat(family.curve_high, family.curve_den)};
  }
  return root;
}

static void CheckRoot(const Family &family, const LocalChart &chart) {
  const ChartBox expected = ExpectedRoot(family, chart);
  for (int i = 0; i < 5; i++) {
    CHECK(chart.root[i].lo == expected[i].lo &&
          chart.root[i].hi == expected[i].hi) <<
      chart.name << " has another root box.";
  }
}

struct Stats {
  int leaves = 0;
  int max_bits = 0;
  // The number of splits of each coordinate.
  std::array<int, 5> max_depth = {0, 0, 0, 0, 0};
};

// The variable that shows that the box isn't in the chamber.
static int OutsideVariable(const Family &family, const LocalChart &chart,
                           const ChartBox &box) {
  if (family.name == "M") {
    const int variable = chart.region == 1 ? 2 : 1;
    CHECK(box[variable].hi <= 0 && chart.root[variable].hi > 0) << chart.name;
    return variable;
  }

  CHECK(family.name == "U") << chart.name << " is inside the chamber.";
  CHECK(box[1].hi < chart.root[1].hi) << chart.name;
  return 1;
}

static LeanTree ConvertLeaf(const LocalChart &chart, const ChartTree &leaf) {
  LeanTree out{.kind = LeanTree::Kind::LEAF};
  for (const auto &[pair_index, force] : leaf.contacts) {
    if (force == std::array<int64_t, 3>{0, 0, 0}) continue;
    const ForcePair &pair = chart.pairs[pair_index];
    CHECK(pair.power <= MAX_POWER) << chart.name;
    out.contacts[pair.power].push_back(
        {.inner = pair.inner, .outer = pair.outer, .force = force});
  }

  CHECK(leaf.multipliers.size() <= out.multipliers.size()) << chart.name;
  std::copy(leaf.multipliers.begin(), leaf.multipliers.end(),
            out.multipliers.begin());
  return out;
}

// The part of the chart's tree for the box. The depth is the number of splits
// of each coordinate.
// In Lean, the corners of the boxes are integers over the denominators `den` of
// the Spec.
static void CheckGrid(const Family &family, const ChartBox &box, int axis) {
  const int den = axis == 0 ? family.inverse_size :
    axis == 1 && family.curve ? family.curve_den : 16;
  CHECK((box[axis].hi * BigRat(den)).Denominator() == BigInt(1)) <<
    family.name << " has a box that is too small for Lean.";
}

static LeanTree ConvertTree(const Family &family, const LocalChart &chart,
                            const ChartTree &tree, const ChartBox &box,
                            const std::array<int, 5> &depth, Stats *stats) {
  for (int i = 0; i < 5; i++) {
    stats->max_depth[i] = std::max(stats->max_depth[i], depth[i]);
  }

  switch (tree.kind) {
  case ChartTree::Kind::OUTSIDE:
    return LeanTree{.kind = LeanTree::Kind::OUTSIDE,
                    .variable = OutsideVariable(family, chart, box)};

  case ChartTree::Kind::LEAF: {
    LeanTree leaf = ConvertLeaf(chart, tree);
    stats->leaves++;
    stats->max_bits = std::max(stats->max_bits, LeafBits(leaf));
    return leaf;
  }

  case ChartTree::Kind::SPLIT: {
    const auto &[low, high] = SplitBox(box, tree.axis);
    CheckGrid(family, low, tree.axis);
    std::array<int, 5> half_depth = depth;
    half_depth[tree.axis]++;
    LeanTree split{.kind = LeanTree::Kind::SPLIT, .axis = tree.axis};
    split.halves.push_back(
        ConvertTree(family, chart, *tree.low, low, half_depth, stats));
    split.halves.push_back(
        ConvertTree(family, chart, *tree.high, high, half_depth, stats));
    return split;
  }
  }
  LOG(FATAL) << "Bad tree";
}

// The trees of the charts that differ only in the rotation face.
struct Group {
  std::vector<int> rotation_faces;
  BitPacker trees;
};

// Prints the fields for the charts of one file. A multiplier counts for `unit`.
static void PrintFile(std::string_view dir, int64_t unit,
                      const CertFile &file) {
  const Family &family = GetFamily(file.family);

  // By region, view face and rotation face.
  std::map<std::array<int, 3>, LocalChart> charts;
  for (LocalChart &chart :
         ReadLocalCharts(std::format("{}/{}.txt", dir, file.family))) {
    CheckPolynomials(family, unit, chart);
    CheckRoot(family, chart);
    if (chart.region == 2 &&
        std::find(family.view_faces.begin(), family.view_faces.end(),
                  chart.view_face) == family.view_faces.end()) continue;
    const std::array<int, 3> key = {
      chart.region, chart.view_face, chart.rotation_face};
    CHECK(!charts.contains(key)) << chart.name << " appears twice.";
    charts[key] = std::move(chart);
  }

  Stats stats;
  std::map<std::pair<int, int>, Group> groups;
  for (const auto &[key, chart] : charts) {
    const auto &[region, view_face, rotation_face] = key;
    Group &group = groups[std::make_pair(region, view_face)];
    group.rotation_faces.push_back(rotation_face);
    PackTree(ConvertTree(family, chart, chart.tree, chart.root,
                         {0, 0, 0, 0, 0}, &stats), &group.trees);
  }

  CHECK(groups.size() == 1 + family.view_faces.size()) << file.family <<
    " doesn't have all of the view faces.";
  int bits = 0;
  for (const auto &[key, group] : groups) {
    const auto &[region, view_face] = key;
    const std::string field = region == 1 ?
      std::format("{}1", file.prefix) :
      std::format("{}2{}", file.prefix, view_face);

    std::vector<int> needed = family.rotation_faces;
    // `TestsU.corner` has the proof for this one.
    if (family.name == "U" && region == 2 && view_face == 3) std::erase(needed, 3);
    CHECK(group.rotation_faces == needed) << file.family << " " << field <<
      " doesn't have the rotation faces that the proof needs.";

    Print("  {} := oks_of_tests\n"
          "    {}\n"
          "    (by decide +kernel)\n", field, group.trees.ToHex());
    bits += group.trees.size;
  }

  Print(stderr, "{}: {} charts, {} leaves, {} bits, max depth per coordinate "
        "[{}, {}, {}, {}, {}], numbers up to 2^{}\n",
        file.family, charts.size(), stats.leaves, bits,
        stats.max_depth[0], stats.max_depth[1], stats.max_depth[2],
        stats.max_depth[3], stats.max_depth[4], stats.max_bits);
}

int main(int argc, char **argv) {
  CHECK(argc == 4) << "Usage: ./mklocal.exe NAME SOLID.txt DIR > LocalCert.lean";
  const std::string solid = argv[1];
  const auto it = SOLIDS.find(solid);
  CHECK(it != SOLIDS.end()) << "Unknown solid " << solid;
  const int64_t unit = ReadSolid(argv[2]).multiplier_unit;

  Print("{}", Util::Replace(HEADER, "SOLID", solid));
  for (const RegionTests &tests : it->second) {
    Print("theorem tests{} : {} {} where\n", tests.name, tests.statement,
          LeanName(solid));
    for (const CertFile &file : tests.files) PrintFile(argv[3], unit, file);
    Print("\n");
  }
  Print("end Compact{}\n\nend\n", solid);
  return 0;
}
