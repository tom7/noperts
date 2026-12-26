// Writes a certificate as Lean files, for proof/Compact. See README.md.
//
// The directory gets these files:
//
//   Solid.lean    the solid and its regions (not with -import)
//   Cert1.lean    theorems that check parts of the trees; Cert2.lean, ...
//   Cert.lean     the theorem `covered`, which joins them
//
// The output depends only on the options and the contents of the two files.

#include <array>
#include <cstdint>
#include <format>
#include <map>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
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
)";

struct Options {
  std::string name;
  std::string dir;
  std::string solid = "solid";
  std::string import;
  int64_t part_digits = 65536;
  int64_t file_digits = 196608;
};

// The checker wants a number that is larger than the depth of the tree.
static constexpr int FUEL = 76;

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
  const int64_t k = region.rot.empty() ? 0 : region.rot[0][0];
  if (region.view.empty() && region.rot == CubeRegion(1, k).rot) {
    return std::format("cube {}", k);
  }

  std::vector<std::string> view, rot;
  for (const auto &[a, b, c] : region.view) {
    view.push_back(std::format("({}, {}, {})", a, b, c));
  }
  for (const auto &[a, b, c, d] : region.rot) {
    rot.push_back(std::format("({}, {}, {}, {})", a, b, c, d));
  }
  return std::format("⟨[{}], [{}]⟩", Join(view), Join(rot));
}

static std::string SolidText(const Options &options, const Solid &solid) {
  int64_t size = 0;
  std::vector<std::string> points, regions;
  for (const auto &[x, y, z] : solid.vertices) {
    points.push_back(std::format("({}, {}, {})", x, y, z));
    for (int64_t c : {x, y, z}) size = std::max(size, std::abs(c));
  }
  for (const Region &region : solid.handled) {
    regions.push_back(RegionText(region));
  }

  std::string body = std::format(
      "/-- The solid, with {} vertices. -/\n"
      "def {} : Solid where\n"
      "  pts := [{}]\n"
      "  m := {}\n"
      "  size := by decide\n"
      "  hm := by decide\n",
      solid.NumVertices(), options.solid, Join(points), size);
  if (solid.multiplier_unit != 1) {
    body += std::format("  unit := {}\n", solid.multiplier_unit);
  }
  body += std::format(
      "  solid := by decide\n\n"
      "/-- The poses that are left to another proof. -/\n"
      "def regions : List Region := [{}]\n", Join(regions));
  return ModuleText(
      {"Compact.Sound"},
      "# The solid\n\n"
      "Written by `search/compact/write-lean.cc`.\n",
      options.name, body);
}

// The `Symmetry` in Lean.
static std::string SymmetryName(const Solid &solid) {
  if (solid.num_view_charts == 3) return ".none";
  return solid.num_rotation_charts == 1 ? ".td" : ".s3";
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

  // The numbers of the charts of a root box: "0_3", or only "3" if there is
  // one chart of the views.
  std::string ChartName(const RootTree &root) const {
    return solid.num_view_charts == 1 ?
      std::format("{}", root.rotation_chart) :
      std::format("{}_{}", root.view_chart, root.rotation_chart);
  }

  // The root box in Lean.
  std::string Root() const {
    return solid.num_rotation_charts == 1 ? "Symmetry.td.root" : "root";
  }

  // The statement that a box is covered.
  std::string Covered(std::string_view view_chart,
                      std::string_view rotation_chart,
                      std::string_view box) const {
    return solid.num_view_charts == 1 ?
      std::format("Covered {}.vert {} regions {} {}",
                  options.solid, SymmetryName(solid), rotation_chart, box) :
      std::format("Covered ({}.chart {}).vert {} regions {} {}",
                  options.solid, view_chart, SymmetryName(solid),
                  rotation_chart, box);
  }

  void AddPart(const std::string &theorem, const std::string &statement,
               const Bits &tree) {
    if (files.empty() || digits + tree.Size() > options.file_digits) {
      files.emplace_back();
      digits = 0;
    }
    std::string &file = files.back();
    if (!file.empty()) file += "\n";
    file += std::format("theorem {} : {} :=\n"
                        "  check_sound (fuel := {}) (D :=\n"
                        "    {})\n"
                        "    (by decide +kernel)\n",
                        theorem, statement, FUEL, tree.Hex());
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
                node.tree);
        return spaces + theorem;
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
    covers.push_back("cover_" + writer->ChartName(root));
    body += std::format(
        "theorem {} : {} :=\n{}\n\n", covers.back(),
        writer->Covered(std::format("{}", root.view_chart),
                        std::format("{}", root.rotation_chart), writer->Root()),
        proof);
  }

  body += "/-- **All root boxes are covered.** -/\n";
  if (roots.size() == 1) {
    body += std::format("theorem covered : {} :=\n  {}\n",
                        writer->Covered("0", "0", writer->Root()), covers[0]);
  } else if (solid.num_view_charts == 1) {
    body += std::format("theorem covered : ∀ c < 4, {} := by\n"
                        "  intro c hc\n"
                        "  interval_cases c\n",
                        writer->Covered("", "c", "root"));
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
      "# The certificate\n\n"
      "Each fit is the identity or in one of the `regions`. The files `Cert1.lean`, … have the trees of boxes, cut into parts; here the parts are joined.\n\n"
      "Written by `search/compact/write-lean.cc`.\n",
      options.name, body);
}

static void Write(const Options &options, std::string_view file,
                  std::string_view text) {
  const std::string path = Util::DirPlus(options.dir, file);
  CHECK(Util::WriteFile(path, text)) << "Can't write " << path;
}

static void WriteLean(const Options &options, const Solid &solid,
                      const std::vector<RootTree> &roots) {
  Writer writer(options, solid);
  const std::string cert = CertText(options, solid, roots, &writer);
  const int num_files = (int)writer.files.size();
  const std::string extra =
    Util::DirPlus(options.dir, std::format("Cert{}.lean", num_files + 1));
  CHECK(!Util::ExistsFile(extra)) << "Files of a larger certificate are "
    "still there. Please delete them, from " << extra;

  std::string solid_module = options.import;
  if (solid_module.empty()) {
    Write(options, "Solid.lean", SolidText(options, solid));
    solid_module = options.name + ".Solid";
  }

  std::vector<std::string> imports = {solid_module};
  if (!options.import.empty()) imports.push_back("Compact.Sound");
  for (int i = 0; i < num_files; i++) {
    Write(options, std::format("Cert{}.lean", i + 1),
          ModuleText(imports,
                     std::format(
                         "# The certificate, file {} of {}\n\n"
                         "Written by `search/compact/write-lean.cc`.\n",
                         i + 1, num_files),
                     options.name,
                     "set_option maxRecDepth 100000\n\n" + writer.files[i]));
  }
  Write(options, "Cert.lean", cert);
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
  CHECK(solid.exact_vertices.empty())
      << "The coordinates are too large for proof/Compact.";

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
  for (const auto &[chart, root] : by_chart) roots.push_back(root);
  WriteLean(options, solid, roots);
  return 0;
}
