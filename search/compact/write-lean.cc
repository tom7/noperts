// Writes a certificate as Lean files, for proof/Compact. See README.md.
//
// The directory gets these files:
//
//   Solid.lean    the solid and its regions (not with -import)
//   Cert1.lean    theorems that check parts of the trees; Cert2.lean, ...
//   Cert.lean     the theorem `covered`, which joins them
//
// The output depends only on the options and the contents of the two files.

#include <algorithm>
#include <array>
#include <cstdint>
#include <format>
#include <functional>
#include <map>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "box.h"
#include "certificate.h"
#include "solid.h"
#include "tree-parts.h"
#include "util.h"
#include "vec3.h"

static constexpr const char *USAGE =
  R"(Usage: ./write-lean.exe [options] solids/NAME.txt CERTIFICATE

  -name NAME      the Lean namespace, and the directory of the files in the
                  Lean project (required)
  -o DIR          write the files here (../../proof/NAME)
  -solid NAME     the name of the solid in Lean (solid)
  -import MODULE  this module defines the solid and `regions`; otherwise
                  Solid.lean is written
  -part N         cut the trees into parts with at most N binary digits (65536)
  -file N         put at most N binary digits into a file (196608)
  -remove         delete the files of a larger certificate that are still
                  there; otherwise the program names them, and stops
)";

// In each file. The program deletes only files with this line.
static constexpr const char *WRITTEN_BY =
  "Written by `search/compact/write-lean.cc`.\n";

struct Options {
  std::string name;
  std::string dir;
  std::string solid = "solid";
  std::string import;
  int64_t part_digits = 65536;
  int64_t file_digits = 196608;
  bool remove = false;
};

// The checker wants a number that is larger than the depth of the tree.
static constexpr int FUEL = 76;

// The default of `Solid.top` in Lean.
static constexpr int DEFAULT_TOP = 111;

// A box as a Lean term. There, 0 is the lower end of a chart, not the middle.
static std::string BoxText(const Box &box) {
  std::vector<std::string> ends;
  for (const Interval &side : box.side) {
    ends.push_back(std::format("{}", side.lo + UNIT));
    ends.push_back(std::format("{}", side.hi + UNIT));
  }
  return std::format("⟨{}⟩", Util::Join(ends, ", "));
}

static std::string Join(const std::vector<std::string> &items) {
  return Util::Join(items, ", ");
}

static std::string ModuleText(const std::vector<std::string> &imports,
                              std::string_view doc, std::string_view name,
                              std::string_view body) {
  std::string text = "module\n\n";
  for (const std::string &import : imports) {
    text += std::format("public import {}\n", import);
  }
  text += std::format("\n@[expose] public section\n\n/-!\n{}-/\n\n"
                      "namespace {}\n\nopen Compact\n\n{}\nend {}\n\nend\n",
                      doc, name, body, name);
  return text;
}

static std::string RegionText(const Region &region) {
  CHECK(!region.golden.has_value());
  if (region.view.empty() && region.rows.empty() && region.rot.size() == 3) {
    // The order of the rows doesn't matter; after a shift they are permuted.
    std::vector<std::array<int64_t, 4>> rows = region.rot;
    std::sort(rows.begin(), rows.end(), std::greater<>());
    const int64_t a = rows[0][0], b = rows[1][1], c = rows[2][2];
    if (rows == CubeRegion(1, a).rot) return std::format("cube {}", a);
    if (rows == std::vector<std::array<int64_t, 4>>{
          {a, 0, 0, 1}, {0, b, 0, 1}, {0, 0, c, 1}} &&
        a > 0 && b > 0 && c > 0) {
      return std::format("cuboid {} {} {}", a, b, c);
    }
  }

  std::vector<std::string> view, rot, mixed;
  for (const auto &[a, b, c] : region.view) {
    view.push_back(std::format("({}, {}, {})", a, b, c));
  }
  for (const auto &[a, b, c, d] : region.rot) {
    rot.push_back(std::format("({}, {}, {}, {})", a, b, c, d));
  }
  for (const auto &[a, b, c, d0, d1, d2] : region.rows) {
    mixed.push_back(std::format("(({}, {}, {}), ({}, {}, {}))",
                                a, b, c, d0, d1, d2));
  }
  return std::format("⟨[{}], [{}], [{}]⟩", Join(view), Join(rot), Join(mixed));
}

// The regions in the coordinates of a view chart, as a Lean list.
static std::string RegionList(const Solid &solid, int view_chart) {
  std::vector<std::string> regions;
  for (const Region &region : ViewChart(solid, view_chart).handled) {
    regions.push_back(RegionText(region));
  }
  return std::format("[{}]", Join(regions));
}

// Whether the regions are the same in all charts of the view.
static bool SameRegions(const Solid &solid) {
  for (int c = 1; c < solid.num_view_charts; c++) {
    if (RegionList(solid, c) != RegionList(solid, 0)) return false;
  }
  return true;
}

// A box in a cap or a tube. In Lean, each of these boxes is a region.
struct Tile {
  // The number of the frame: regions with the same frame have the same.
  int image = 0;
  bool tube = false;
  Box box;
};

static bool HasTiles(const Solid &solid) {
  for (const Region &region : solid.handled) {
    if (region.golden.has_value()) return true;
  }
  return false;
}

// Changes the numbers of the regions in the tree so that each box in a cap or a
// tube has one of its own, after those of the other regions.
static RootTree NumberTiles(const Solid &solid, const RootTree &root,
                            std::vector<Tile> *tiles) {
  CHECK(solid.num_view_charts == 1);
  std::vector<int> number, image;
  int num_other = 0, num_frames = 0;
  for (int i = 0; i < (int)solid.handled.size(); i++) {
    const std::optional<GoldenRegion> &golden = solid.handled[i].golden;
    number.push_back(golden.has_value() ? -1 : num_other++);
    image.push_back(-1);
    if (!golden.has_value()) continue;
    for (int j = 0; j < i; j++) {
      const std::optional<GoldenRegion> &other = solid.handled[j].golden;
      if (other.has_value() && other->frame == golden->frame) {
        image[i] = image[j];
      }
    }
    if (image[i] < 0) image[i] = num_frames++;
  }

  RootTree result = {.view_chart = root.view_chart,
                     .rotation_chart = root.rotation_chart};
  int64_t copied = 0;
  auto CopyUntil = [&](int64_t end) {
    for (; copied < end; copied++) result.tree.Put(root.tree[copied] ? 1 : 0, 1);
  };
  BitReader reader(root.tree);
  ReadTree(solid, RootBox(solid, root.rotation_chart), &reader,
           [&](const CertificateLeaf &leaf) {
    if (leaf.type != CertificateLeaf::HANDLED) return;
    int region = number[leaf.region];
    if (region < 0) {
      region = num_other + (int)tiles->size();
      CHECK(region < OPEN_BOX) << "Too many boxes in regions.";
      tiles->push_back({
          .image = image[leaf.region],
          .tube = solid.handled[leaf.region].golden->kind == GoldenRegion::TUBE,
          .box = leaf.box});
    }
    CopyUntil(reader.Position() - REGION_DIGITS);
    result.tree.Put(region, REGION_DIGITS);
    copied += REGION_DIGITS;
  });
  CopyUntil(root.tree.Size());
  return result;
}

static std::string TilesText(const Solid &solid,
                             const std::vector<Tile> &tiles) {
  std::vector<std::string> others, texts;
  for (const Region &region : solid.handled) {
    if (!region.golden.has_value()) others.push_back(RegionText(region));
  }
  for (const Tile &tile : tiles) {
    std::vector<std::string> fields = {
      std::format("{}", tile.image), tile.tube ? "true" : "false"};
    for (const Interval &side : tile.box.side) {
      fields.push_back(std::format("{}", side.lo));
      fields.push_back(std::format("{}", side.hi));
    }
    texts.push_back(std::format("⟨{}⟩", Join(fields)));
  }
  return std::format(
      "/-- The boxes that are left to the charts, except those around the first view. -/\n"
      "def tiles : List Tile :=\n  [{}]\n\n"
      "/-- The poses that are left to another proof. -/\n"
      "def regions : List Region := {} :: tiles.map Tile.region\n",
      Util::Join(texts, ",\n   "), Join(others));
}

static std::string RegionsText(const Solid &solid) {
  if (SameRegions(solid)) {
    return std::format(
        "/-- The poses that are left to another proof. -/\n"
        "def regions : List Region := {}\n", RegionList(solid, 0));
  }
  return std::format(
      "/-- The poses that are left to another proof, in the coordinates of each view chart. -/\n"
      "def regions : ℕ → List Region\n"
      "  | 0 => {}\n"
      "  | 1 => {}\n"
      "  | _ => {}\n",
      RegionList(solid, 0), RegionList(solid, 1), RegionList(solid, 2));
}

static BigInt MultiplierUnit(const Solid &solid) {
  return solid.exact_lists.empty() ? BigInt(solid.multiplier_unit) :
    solid.exact_multiplier_unit;
}

// The size of the numbers in Lean, `Solid.top`: see `Solid.hm`.
static int Top(const Solid &solid, const BigInt &size) {
  const BigInt bound =
    BigInt::Pow(BigInt(2), 90) * (size + MultiplierUnit(solid));
  return std::max(DEFAULT_TOP, (int)BigInt::NumBits(bound));
}

static std::vector<BigInt3> ExactVertices(const std::vector<Int3> &vertices) {
  std::vector<BigInt3> exact;
  for (const auto &[x, y, z] : vertices) {
    exact.push_back({BigInt(x), BigInt(y), BigInt(z)});
  }
  return exact;
}

// A list of vertices in Lean. `size` becomes at least the largest coordinate.
static std::string PointsText(const std::vector<BigInt3> &vertices,
                              BigInt *size) {
  std::vector<std::string> points;
  for (const auto &[x, y, z] : vertices) {
    points.push_back(std::format("({}, {}, {})",
                                 x.ToString(), y.ToString(), z.ToString()));
    for (const BigInt &c : {x, y, z}) {
      if (BigInt::Abs(c) > *size) *size = BigInt::Abs(c);
    }
  }
  return std::format("[{}]", Join(points));
}

// Four vertices that aren't in a plane.
static std::array<int, 4> NotInPlane(const std::vector<BigInt3> &vertices) {
  const int num = (int)vertices.size();
  auto Difference = [&](int i, int j) -> BigInt3 {
    const BigInt3 &v = vertices[i];
    const BigInt3 &w = vertices[j];
    return {v[0] - w[0], v[1] - w[1], v[2] - w[2]};
  };
  for (int b = 1; b < num; b++) {
    for (int c = b + 1; c < num; c++) {
      for (int d = c + 1; d < num; d++) {
        const BigInt3 u = Difference(b, 0);
        const BigInt3 v = Difference(c, 0);
        const BigInt3 w = Difference(d, 0);
        const BigInt det = u[0] * (v[1] * w[2] - v[2] * w[1]) -
          u[1] * (v[0] * w[2] - v[2] * w[0]) +
          u[2] * (v[0] * w[1] - v[1] * w[0]);
        if (det != BigInt(0)) return {0, b, c, d};
      }
    }
  }
  LOG(FATAL) << "The vertices are in a plane.";
}

// The module in Lean with the theorems about the checker: `covered_chart` is
// for lists of vertices with several view charts.
static std::string SoundnessModule(const Solid &solid) {
  return solid.num_view_charts > 1 && !solid.other_lists.empty() ?
    "Compact.Cyclic" : "Compact.Sound";
}

static std::string SolidText(const Options &options, const Solid &solid,
                             const std::vector<Tile> &tiles) {
  BigInt size(0);
  const std::vector<BigInt3> vertices =
    solid.exact_lists.empty() ? ExactVertices(solid.vertices) :
    solid.exact_lists[0];
  std::string points = PointsText(vertices, &size);
  // With several lists, each one is a definition; Lean is too slow otherwise.
  std::string body;
  std::vector<std::string> more;
  if (!solid.other_lists.empty()) {
    auto AddList = [&](int number, std::string_view text) {
      body += std::format("/-- List {} of the vertices. -/\n"
                          "def list{} : List (ℤ × ℤ × ℤ) :=\n  {}\n\n",
                          number, number, text);
      return std::format("list{}", number);
    };
    points = AddList(0, points);
    for (size_t k = 1; k <= solid.other_lists.size(); k++) {
      more.push_back(AddList((int)k, PointsText(
          solid.exact_lists.empty() ? ExactVertices(solid.other_lists[k - 1]) :
          solid.exact_lists[k], &size)));
    }
  }

  // Lean's `decide` needs the kernel for large numbers and long lists.
  const int top = Top(solid, size);
  const std::string_view decide =
    top > DEFAULT_TOP || !more.empty() ? "by decide +kernel" : "by decide";

  body += std::format(
      "/-- {}, with {} vertices. -/\n"
      "def {} : Solid where\n"
      "  pts := {}\n"
      "  m := {}\n",
      more.empty() ? "The solid" : "The lists for the solid",
      solid.NumVertices(), options.solid, points, size.ToString());
  if (top > DEFAULT_TOP) body += std::format("  top := {}\n", top);
  if (MultiplierUnit(solid) != 1) {
    body += std::format("  unit := {}\n", MultiplierUnit(solid).ToString());
  }
  if (solid.support_as_list) body += "  listed := true\n";
  if (!more.empty()) {
    body += std::format("  more := [{}]\n"
                        "  hmore := {}\n", Join(more), decide);
  }
  std::string not_in_plane(decide);
  if (!more.empty()) {
    // Lean's search for the four vertices is too slow for large numbers.
    const auto &[a, b, c, d] = NotInPlane(vertices);
    not_in_plane = std::format("exists_det_ne {} {} {} {} ({})",
                               a, b, c, d, decide);
  }
  body += std::format(
      "  size := {}\n"
      "  hm := {}\n"
      "  solid := {}\n\n{}",
      decide, decide, not_in_plane,
      HasTiles(solid) ? TilesText(solid, tiles) : RegionsText(solid));
  std::vector<std::string> imports = {SoundnessModule(solid)};
  if (HasTiles(solid)) imports.push_back(options.name + ".Tile");
  return ModuleText(
      imports,
      std::format("# The solid\n\n{}", WRITTEN_BY),
      options.name, body);
}

// The rotations of the icosahedron: `Symmetry.icosa` in Lean. (There, the root
// box has the first two rows of the domain.)
static bool HasIcosahedralRotations(const Solid &solid) {
  return solid.cell_axes == std::vector<Int3>{
      {0, 55, 89}, {0, 55, -89}, {89, 0, 55},
      {-89, 0, 55}, {55, 89, 0}, {55, -89, 0}} &&
    solid.cell_bounds == std::vector<int64_t>(6, 34) &&
    solid.view_domain == std::vector<Int3>{
      {0, 1, 0}, {0, 0, 1}, {34, -89, -55}};
}

// Together with the above, all its symmetries: `Symmetry.icosaFull`.
static bool HasIcosahedralFlips(const Solid &solid) {
  return solid.flip_root == 1 &&
    solid.cell_reflections == std::vector<std::array<int64_t, 4>>{
      {0, 34, 0, 0}, {0, 55, 34, 21}, {21, -55, 0, -34}, {21, 55, 0, 34},
      {0, 55, 34, -21}, {34, -55, -21, 0}, {34, 55, 21, 0}, {0, 55, -34, 21},
      {0, 34, 21, 55}, {0, 34, -21, 55}} &&
    solid.reflection_bounds == std::vector<int64_t>{
      34, 69, 69, 69, 69, 69, 69, 69, 69, 69};
}

// The rotations of the cube: `Symmetry.cube`.
static bool HasCubeRotations(const Solid &solid) {
  return solid.cell_axes == std::vector<Int3>{
      {1, 1, 1}, {-1, 1, 1}, {1, -1, 1}, {1, 1, -1},
      {70, 0, 0}, {0, 70, 0}, {0, 0, 70}} &&
    solid.cell_bounds == std::vector<int64_t>{1, 1, 1, 1, 29, 29, 29} &&
    solid.cell_reflections.empty() &&
    solid.view_domain == std::vector<Int3>{{0, 0, 1}, {0, 1, -1}};
}

// The rotations around the z axis by multiples of 72 degrees: `Symmetry.c5`.
static bool IsFivefold(const Solid &solid) {
  return solid.cell_axes == std::vector<Int3>{{0, 0, 40}} &&
    solid.cell_bounds == std::vector<int64_t>{13} &&
    solid.cell_reflections.empty() &&
    solid.view_domain == std::vector<Int3>{{0, 0, 1}, {8, -11, 0}, {8, 11, 0}};
}

// The `Symmetry` in Lean. A different one would be wrong, so this aborts if
// there is none with the same inequalities.
static std::string SymmetryName(const Solid &solid,
                                std::string_view view_chart) {
  static constexpr const char *UNDEFINED =
    "This symmetry isn't defined in Lean.";
  if (solid.num_view_charts == 3) {
    if (solid.NumMultipliers() == 0 && solid.view_domain.empty()) {
      return ".none";
    }
    CHECK(IsFivefold(solid)) << UNDEFINED;
    return std::format("(.c5 {})", view_chart);
  }
  if (!solid.view_domain.empty()) {
    if (HasCubeRotations(solid)) return ".cube";
    CHECK(HasIcosahedralRotations(solid)) << UNDEFINED;
    if (solid.cell_reflections.empty()) return ".icosa";
    CHECK(HasIcosahedralFlips(solid)) << UNDEFINED;
    return ".icosaFull";
  }
  // `symmetry S3` or `tetrahedral`, without more inequalities.
  const bool tetrahedral = solid.num_rotation_charts == 1;
  CHECK(solid.ordered_views && solid.flip_root == 2 &&
        solid.NumMultipliers() == (tetrahedral ? 16 : 4)) << UNDEFINED;
  return tetrahedral ? ".td" : ".s3";
}

// Collects the theorems about the parts, and puts them into files.
struct Writer {
  const Options &options;
  const Solid &solid;
  std::vector<std::string> files;
  // The number of digits in the last file.
  int64_t digits = 0;
  int num_parts = 0;

  Writer(const Options &options, const Solid &solid) :
    options(options), solid(solid) {}

  // If there are several lists of vertices, the theorems are about all solids
  // `V` between them.
  bool HasLists() const { return !solid.other_lists.empty(); }
  std::string Hypothesis() const {
    if (!HasLists()) return "";
    return std::format(" {{V : Fin {}.pts.length → Fin 3 → ℝ}}"
                       " (hV : {}.Between V)", options.solid, options.solid);
  }

  // The numbers of the charts of a root box: "0_3", or only "3" if there is
  // one chart of the views.
  std::string ChartName(const RootTree &root) const {
    return solid.num_view_charts == 1 ?
      std::format("{}", root.rotation_chart) :
      std::format("{}_{}", root.view_chart, root.rotation_chart);
  }

  // The root box in Lean.
  std::string Root() const {
    if (solid.num_rotation_charts > 1) return "root";
    return std::format("Symmetry{}.root", SymmetryName(solid, "0"));
  }

  // The statement that a box is covered.
  std::string Covered(std::string_view view_chart,
                      std::string_view rotation_chart,
                      std::string_view box) const {
    if (solid.num_view_charts == 1) {
      return std::format("Covered {} {} regions {} {}",
                         HasLists() ? "V" : options.solid + ".vert",
                         SymmetryName(solid, "0"), rotation_chart, box);
    }
    const std::string regions = SameRegions(solid) ? "regions" :
      std::format("(regions {})", view_chart);
    const std::string vertices = HasLists() ?
      std::format("(fun j => V j ∘ shift {})", view_chart) :
      std::format("({}.chart {}).vert", options.solid, view_chart);
    return std::format("Covered {} {} {} {} {}",
                       vertices, SymmetryName(solid, view_chart), regions,
                       rotation_chart, box);
  }

  // The theorem in Lean that proves such a statement with the checker.
  std::string Soundness(int view_chart) const {
    if (!HasLists()) return "check_sound";
    if (solid.num_view_charts == 1) return "check_sound_between hV";
    return std::format("covered_chart hV {}", view_chart);
  }

  void AddPart(const std::string &theorem, const std::string &statement,
               const std::string &soundness, const Bits &tree) {
    if (files.empty() || digits + tree.Size() > options.file_digits) {
      files.emplace_back();
      digits = 0;
    }
    std::string &file = files.back();
    if (!file.empty()) file += "\n";
    file += std::format("theorem {}{} : {} :=\n"
                        "  {} (fuel := {}) (D :=\n"
                        "    {})\n"
                        "    (by decide +kernel)\n",
                        theorem, Hypothesis(), statement,
                        soundness,
                        FUEL, tree.Hex());
    digits += tree.Size();
    num_parts++;
  }

  // Adds the parts, and returns the proof for the whole tree.
  std::string AddTree(const RootTree &root) {
    const std::vector<PartNode> nodes =
      CutTree(solid, root, options.part_digits);
    int number = 0;
    auto Rec = [&](auto &&Rec, int index, const Box &box,
                   int indent) -> std::string {
      const PartNode &node = nodes[index];
      const std::string spaces(indent, ' ');
      if (node.IsPart()) {
        number++;
        const std::string theorem =
          std::format("part_{}_{}", ChartName(root), number);
        AddPart(theorem,
                Covered(std::format("{}", root.view_chart),
                        std::format("{}", root.rotation_chart),
                        BoxText(box)),
                Soundness(root.view_chart), node.tree);
        return spaces + (HasLists() ? "(" + theorem + " hV)" : theorem);
      }

      const auto &[low_box, high_box] = box.Halves(node.axis);
      const std::string low = Rec(Rec, node.low, low_box, indent + 2);
      const std::string high = Rec(Rec, node.high, high_box, indent + 2);
      return std::format("{}(.split {}\n{}\n{})",
                         spaces, node.axis, low, high);
    };
    return Rec(Rec, 0, RootBox(solid, root.rotation_chart), 2);
  }
};

static std::string CertText(const Options &options, const Solid &solid,
                            const std::vector<RootTree> &roots,
                            Writer *writer) {
  std::string body;
  std::vector<std::string> covers;
  for (const RootTree &root : roots) {
    const std::string proof = writer->AddTree(root);
    const std::string theorem = "cover_" + writer->ChartName(root);
    covers.push_back(theorem + (writer->HasLists() ? " hV" : ""));
    body += std::format(
        "theorem {}{} : {} :=\n{}\n\n", theorem, writer->Hypothesis(),
        writer->Covered(std::format("{}", root.view_chart),
                        std::format("{}", root.rotation_chart), writer->Root()),
        proof);
  }

  body += "/-- **All root boxes are covered.** -/\n";
  if (roots.size() == 1) {
    body += std::format("theorem covered{} : {} :=\n  {}\n",
                        writer->Hypothesis(),
                        writer->Covered("0", "0", writer->Root()), covers[0]);
  } else if (solid.num_view_charts == 1) {
    body += std::format("theorem covered{} : ∀ c < 4, {} := by\n"
                        "  intro c hc\n"
                        "  interval_cases c\n",
                        writer->Hypothesis(),
                        writer->Covered("", "c", "root"));
  } else if (writer->HasLists()) {
    body += std::format("theorem covered{} : ∀ i : Fin 3, ∀ c < 4, {} := by\n"
                        "  intro i c hc\n"
                        "  fin_cases i <;> interval_cases c\n",
                        writer->Hypothesis(),
                        writer->Covered("i", "c", "root"));
  } else {
    body += std::format("theorem covered : ∀ i < 3, ∀ c < 4, {} := by\n"
                        "  intro i hi c hc\n"
                        "  interval_cases i <;> interval_cases c\n",
                        writer->Covered("i", "c", "root"));
  }
  if (roots.size() > 1) {
    body += std::format("  exacts [{}]\n", Join(covers));
  }

  std::vector<std::string> imports;
  for (int i = 0; i < (int)writer->files.size(); i++) {
    imports.push_back(std::format("{}.Cert{}", options.name, i + 1));
  }
  imports.push_back("Mathlib.Tactic.IntervalCases");
  return ModuleText(
      imports,
      std::format(
          "# The certificate\n\n"
          "Each fit is the identity or in one of the `regions`. The files `Cert1.lean`, … have the trees of boxes, cut into parts; here the parts are joined.\n\n"
          "{}", WRITTEN_BY),
      options.name, body);
}

static std::string CertFile(int number) {
  return std::format("Cert{}.lean", number);
}

// The files that are left of a certificate with more than `num_files` files:
// those with the next numbers. This aborts if one isn't by this program.
static std::vector<std::string> SurplusFiles(const Options &options,
                                             int num_files) {
  std::vector<std::string> surplus;
  for (int number = num_files + 1; true; number++) {
    const std::string path = Util::DirPlus(options.dir, CertFile(number));
    if (!Util::ExistsFile(path)) return surplus;
    CHECK(Util::ReadFile(path).find(WRITTEN_BY) != std::string::npos)
      << path << " is in the way, and isn't by this program.";
    surplus.push_back(path);
  }
}

static void Write(const Options &options, std::string_view file,
                  std::string_view text) {
  const std::string path = Util::DirPlus(options.dir, file);
  CHECK(Util::WriteFile(path, text)) << "Can't write " << path;
}

static void WriteLean(const Options &options, const Solid &solid,
                      const std::vector<RootTree> &roots,
                      const std::vector<Tile> &tiles) {
  Writer writer(options, solid);
  const std::string cert = CertText(options, solid, roots, &writer);
  const int num_files = (int)writer.files.size();
  const std::vector<std::string> surplus = SurplusFiles(options, num_files);
  CHECK(options.remove || surplus.empty())
    << "Nothing was written: these files of a larger certificate are still "
    "there. Please delete them, or use -remove.\n" <<
    Util::Join(surplus, "\n");

  std::string solid_module = options.import;
  if (solid_module.empty()) {
    Write(options, "Solid.lean", SolidText(options, solid, tiles));
    solid_module = options.name + ".Solid";
  }

  std::vector<std::string> imports = {solid_module};
  if (!options.import.empty()) imports.push_back(SoundnessModule(solid));
  for (int i = 0; i < num_files; i++) {
    Write(options, CertFile(i + 1),
          ModuleText(imports,
                     std::format(
                         "# The certificate, file {} of {}\n\n{}",
                         i + 1, num_files, WRITTEN_BY),
                     options.name,
                     "set_option maxRecDepth 100000\n\n" + writer.files[i]));
  }
  Write(options, "Cert.lean", cert);
  for (const std::string &path : surplus) {
    CHECK(Util::RemoveFile(path)) << "Can't delete " << path;
    Print("Deleted {}, which was left of a larger certificate.\n", path);
  }
  Print("{}: {} parts in {} files\n", options.dir, writer.num_parts,
        num_files);
}

int main(int argc, char **argv) {
  ANSI::Init();

  Options options;
  std::vector<std::string> files;
  for (int i = 1; i < argc; i++) {
    const std::string_view arg = argv[i];
    if (!arg.starts_with("-")) {
      files.emplace_back(arg);
      continue;
    }

    if (arg == "-remove") {
      options.remove = true;
      continue;
    }

    CHECK(i + 1 < argc) << USAGE;
    const std::string value = argv[++i];
    if (arg == "-name") {
      options.name = value;
    } else if (arg == "-o") {
      options.dir = value;
    } else if (arg == "-solid") {
      options.solid = value;
    } else if (arg == "-import") {
      options.import = value;
    } else if (arg == "-part") {
      options.part_digits = Util::ParseInt64(value, -1);
    } else if (arg == "-file") {
      options.file_digits = Util::ParseInt64(value, -1);
    } else {
      LOG(FATAL) << "Unknown option " << arg << "\n" << USAGE;
    }
  }
  CHECK(files.size() == 2 && !options.name.empty()) << USAGE;
  CHECK(options.part_digits > 0 && options.file_digits > 0) << USAGE;
  if (options.dir.empty()) options.dir = "../../proof/" + options.name;

  const Solid solid = ReadSolid(files[0]);

  // In the order of Lean's theorem.
  std::map<std::pair<int, int>, RootTree> by_chart;
  for (RootTree &root : ReadCertificate(files[1])) {
    const std::pair<int, int> chart = {root.view_chart, root.rotation_chart};
    CHECK(chart.first >= 0 && chart.first < solid.num_view_charts &&
          chart.second >= 0 && chart.second < solid.num_rotation_charts &&
          !by_chart.contains(chart))
      << "Unexpected root box: " << chart.first << " " << chart.second;
    by_chart[chart] = std::move(root);
  }
  CHECK((int)by_chart.size() ==
        solid.num_view_charts * solid.num_rotation_charts)
    << "Root boxes are missing.";

  std::vector<RootTree> roots;
  std::vector<Tile> tiles;
  for (const auto &[chart, root] : by_chart) {
    roots.push_back(HasTiles(solid) ? NumberTiles(solid, root, &tiles) : root);
  }
  WriteLean(options, solid, roots, tiles);
  return 0;
}
