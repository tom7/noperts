// Writes the exact local charts, cert/*.txt (from local.cc), as
// proof/CompactSeptopert/LocalCert.lean, on standard output. A summary goes to
// standard error.
//
// The polynomials of each chart are compared with the charts of the Lean
// proof. FAMILIES has the data of
// proof/Compact/SpecialCharts.lean, and ExpectedPose makes the
// charts as LocalSpec.lean does.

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
#include "util.h"

using IntVec = std::array<int, 3>;

// One of the definitions `specM`, ... in SpecialCharts.lean, with its names.
struct Family {
  std::string_view name;
  // The charts in Lean.
  std::string_view spec;
  // The special view, and the directions of the view offset.
  IntVec e, b1, b2;
  // The directions of the rotation. The third one has the factor l s^k.
  std::array<IntVec, 3> w;
  int k = 0;
  int l = 1;
  // The scalar part of the quaternion.
  int q = 1;
  // The view here is this multiple of the one in the file.
  int view_scale = 1;
  // The denominators of the variables.
  std::array<int, 5> den = {16, 16, 16, 16, 16};
  // The special views are a curve, not a point.
  bool curve = false;
  // The view is on the mirror, and there are multipliers.
  bool mirror = false;
  // In region 2, only these view faces meet the chamber.
  std::vector<int> view_faces;
};

static const std::vector<Family> FAMILIES = {
  {.name = "M", .spec = "(specM septopert)",
   .e = {1, 0, -1}, .b1 = {0, 1, 0}, .b2 = {0, 0, 1},
   .w = {{{0, 1, 0}, {1, 0, 1}, {1, 0, -1}}}, .k = 1, .l = 4, .q = 2,
   .den = {4, 16, 16, 16, 16}, .mirror = true, .view_faces = {0, 1, 2}},
  {.name = "A1", .spec = "(specA1 septopert)",
   .e = {1, 1, 1}, .b1 = {1, 1, -2}, .b2 = {2, 0, -2},
   .w = {{{1, -1, 0}, {1, 1, -2}, {1, 1, 1}}}, .view_faces = {0, 2}},
  {.name = "A2", .spec = "(specA2 septopert)",
   .e = {4, 4, 4}, .b1 = {8, 0, -8}, .b2 = {6, -3, -3},
   .w = {{{1, -1, 0}, {1, 1, -2}, {1, 1, 1}}}, .view_scale = 4,
   .view_faces = {0, 2}},
  {.name = "U", .spec = "(specU septopert)",
   .e = {1, 0, 0}, .b1 = {0, 1, 0}, .b2 = {0, 0, 1},
   .w = {{{0, 1, 0}, {0, 0, 1}, {1, 0, 0}}}, .k = 1, .l = 8, .q = 2,
   .den = {8, 16, 16, 16, 16}, .view_faces = {0, 3}},
  {.name = "R", .spec = "(specR septopert)",
   .e = {1, 0, 0}, .b1 = {0, 1, 0}, .b2 = {0, 0, -1},
   .w = {{{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}}, .q = 2,
   .den = {8, 8, 16, 16, 16}, .curve = true, .view_faces = {0, 1}},
  {.name = "P", .spec = "(specP septopert)",
   .e = {2, 1, 0}, .b1 = {1, -2, 1}, .b2 = {-1, 2, 5},
   .w = {{{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}},
   .den = {64, 256, 16, 16, 16}, .curve = true, .view_faces = {0, 1}},
  {.name = "G", .spec = "specG",
   .e = {11, 4, -3}, .b1 = {0, 11, 0}, .b2 = {0, 0, 11},
   .w = {{{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}}, .q = 2,
   .view_faces = {0, 1, 2, 3}},
};

// A file of cert/, in the order of LocalCert.lean.
struct CertFile {
  std::string_view name;
  std::string_view family;
};

static constexpr std::array<CertFile, 8> CERT_FILES = {{
  // The view along the edge 0-4.
  {"G", "G"},
  // The arc, 1/8 <= t <= 3/8.
  {"R", "R"},
  // The arc at (1, 0, 0), 0 <= t <= 1/8; for the rotation face that U lacks.
  {"R0", "R"},
  // The view (1, 0, 0).
  {"U", "U"},
  // The strip.
  {"P", "P"},
  // The mirror.
  {"M", "M"},
  // The axis, two wedges.
  {"A1", "A1"},
  {"A2", "A2"},
}};

static constexpr std::string_view HEADER = R"(module

public import CompactSeptopert.Septopert

@[expose] public section

/-!
# The certificates of the local charts

Made by `search/compact-septopert/local.cc` and `mklocal.cc`; this file is generated. The names have the region of the charts and the faces of the view; each theorem
is for all rotation faces in its list. `Compact/LocalPack.lean` has the format of the numbers.
-/

namespace CompactSeptopert

open Compact.Local

set_option maxRecDepth 100000

)";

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

static void CheckPolynomials(const Family &family, const LocalChart &chart) {
  const auto &[view, rotation] = ExpectedPose(family, chart);
  CHECK(view == chart.view) << chart.name << " has another view.";
  CHECK(rotation == chart.rotation) << chart.name << " has another rotation.";

  std::vector<Polynomial> mult;
  if (family.mirror) {
    mult.push_back(MirrorPolynomial(view, rotation));
    if (chart.region == 2) mult.push_back(mult[0] * Polynomial("x2"));
  }
  CHECK(mult == chart.mult) << chart.name << " has other multipliers.";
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

// The lower or upper corner of the root box, as numerators.
static std::string Corner(const Family &family, const LocalChart &chart,
                          bool upper) {
  std::vector<std::string> numerators;
  for (int i = 0; i < 5; i++) {
    const Interval &side = chart.root[i];
    const BigRat x = (upper ? side.hi : side.lo) * family.den[i];
    CHECK(x.Denominator() == 1) << chart.name;
    numerators.push_back(x.ToString());
  }
  return std::format("⟨{}⟩", Util::Join(numerators, ", "));
}

// The charts that differ only in the rotation face; one theorem.
struct Group {
  std::string lower, upper;
  std::vector<int> rotation_faces;
  BitPacker trees;
};

// The rotation faces that the proof needs.
static std::vector<int> NeededFaces(std::string_view file, int region,
                                    int view_face) {
  if (file == "R0") return {5};
  if (file == "U" && region == 2 && view_face == 3) return {0, 1, 2, 4, 5};
  return {0, 1, 2, 3, 4, 5};
}

static void PrintGroup(const CertFile &file, const Family &family,
                       int region, int view_face, const Group &group) {
  const std::string face =
    region == 1 ? "" : std::format("{}", view_face);
  const std::string name = std::format("c{}_{}{}", file.name, region, face);
  CHECK(group.rotation_faces == NeededFaces(file.name, region, view_face)) <<
    name << " doesn't have the rotation faces that the proof needs.";

  std::string faces = "faces";
  if (group.rotation_faces.size() < 6) {
    std::vector<std::string> list;
    for (int f : group.rotation_faces) list.push_back(std::format("{}", f));
    faces = std::format("[{}]", Util::Join(list, ", "));
  }

  Print("theorem {} : Oks ({}.{}{}{}{}) {} {} {} := oks_of_tests\n"
        "  {}\n"
        "  (by decide +kernel)\n\n",
        name, family.spec, family.curve ? "cv" : "pt", region,
        region == 1 ? "" : " ", face, group.lower, group.upper, faces,
        group.trees.ToHex());
}

static void PrintFile(std::string_view dir, const CertFile &file) {
  const Family &family = GetFamily(file.family);

  // By region, view face and rotation face.
  std::map<std::array<int, 3>, LocalChart> charts;
  for (LocalChart &chart :
         ReadLocalCharts(std::format("{}/{}.txt", dir, file.name))) {
    CheckPolynomials(family, chart);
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
    const std::string lower = Corner(family, chart, false);
    const std::string upper = Corner(family, chart, true);

    Group &group = groups[std::make_pair(region, view_face)];
    if (group.rotation_faces.empty()) {
      group.lower = lower;
      group.upper = upper;
    }
    CHECK(group.lower == lower && group.upper == upper) << chart.name <<
      " has another root box than the other rotation faces.";
    group.rotation_faces.push_back(rotation_face);
    PackTree(ConvertTree(family, chart, chart.tree, chart.root,
                         {0, 0, 0, 0, 0}, &stats), &group.trees);
  }

  Print(stderr, "-- {} charts {} leaves {} max depth per coordinate "
        "[{}, {}, {}, {}, {}] max cb {}\n",
        file.name, charts.size(), stats.leaves,
        stats.max_depth[0], stats.max_depth[1], stats.max_depth[2],
        stats.max_depth[3], stats.max_depth[4], stats.max_bits);

  CHECK(groups.size() == 1 + family.view_faces.size()) << file.name <<
    " doesn't have all of the view faces.";
  for (const auto &[key, group] : groups) {
    PrintGroup(file, family, key.first, key.second, group);
  }
}

int main(int argc, char **argv) {
  CHECK(argc == 2) << "Usage: ./mklocal.exe cert > LocalCert.lean";
  Print("{}", HEADER);
  for (const CertFile &file : CERT_FILES) PrintFile(argv[1], file);
  Print("end CompactSeptopert\n\nend\n");
  return 0;
}
