#include "kernel-modules.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

#include "base/logging.h"
#include "util.h"

// Ends each part of a file from write-kernel-data.
static constexpr std::string_view SEPARATOR = "\n%\n";

static constexpr std::string_view THEOREM_DOC = R"(
/-!
# Near a symmetric Nopert with the faces of the Septopert, only symmetric solids can be Noperts

The trees of the 49 cubes are tested by the kernel, so this theorem needs no hypothesis and no compiled program.
-/

@[expose] public section

namespace NearSept.Kernel
open NearSept.Cube
set_option maxRecDepth 100000

)";

static constexpr std::string_view THEOREM_START = R"(
end NearSept.Kernel

namespace MinimalityExtra
open NearSept NearSept.Cube

theorem septopertFamilyCubes_have_trees : ∀ c ∈ centres, ∀ i < 32, ∃ T : Kernel.KTree, T.full = true ∧ Kernel.Part (member c) (1 + 2 * i) T := by
  unfold centres
  simp only [List.forall_mem_cons]
  exact ⟨)";

static constexpr std::string_view THEOREM_END = R"(,
    fun _ h => absurd h List.not_mem_nil⟩

theorem septopertFamilyIsLocallyUnique : SeptopertFamilyIsLocallyUnique :=
  septopertFamilyIsLocallyUnique_of_served fun c hc _ ht => Kernel.oddServed_of_parts (septopertFamilyCubes_have_trees c hc) ht

/-- **All symmetric Noperts with the faces of the Septopert.** -/
theorem symmetricNopertsAreLocallyUnique : SymmetricNopertsAreLocallyUnique :=
  symmetricNopertsAreLocallyUnique_of_parts septopertFamilyCubes_have_trees

end MinimalityExtra
)";

static bool IsSpace(char c) {
  return c == ' ' || c == '\n' || c == '\t' || c == '\r';
}

static void SkipSpace(std::string_view *text) {
  while (!text->empty() && IsSpace(text->front())) text->remove_prefix(1);
}

static bool Consume(std::string_view *text, std::string_view token) {
  SkipSpace(text);
  return Util::TryStripPrefix(token, text);
}

// A decimal or hexadecimal number.
static std::string ConsumeNumber(std::string_view *text) {
  SkipSpace(text);
  size_t size = 0;
  while (size < text->size() && !IsSpace((*text)[size]) &&
         (*text)[size] != '(' && (*text)[size] != ')') size++;
  const std::string number(text->substr(0, size));
  text->remove_prefix(size);

  std::string_view digits = number;
  const bool hex = Util::TryStripPrefix("0x", &digits);
  CHECK(!digits.empty()) << "Expected a number.";
  for (char c : digits) {
    CHECK((c >= '0' && c <= '9') || (hex && c >= 'a' && c <= 'f')) << number;
  }
  return number;
}

static void ConsumeTree(std::string_view *text, KernelTree *tree) {
  if (Consume(text, "(")) {
    ConsumeTree(text, tree);
    CHECK(Consume(text, ")")) << "Expected a closing parenthesis.";

  } else if (Consume(text, ".l")) {
    tree->nodes.push_back({.leaf = true, .data = ConsumeNumber(text)});

  } else {
    CHECK(Consume(text, ".c")) << "Expected a tree.";
    tree->nodes.push_back({.leaf = false, .data = ConsumeNumber(text)});
    ConsumeTree(text, tree);
    ConsumeTree(text, tree);
  }
}

KernelTree ParseKernelTree(std::string_view text) {
  KernelTree tree;
  ConsumeTree(&text, &tree);
  SkipSpace(&text);
  CHECK(text.empty()) << "There is text after the tree.";
  return tree;
}

CubeData ParseCubeData(std::string_view text) {
  std::vector<std::string_view> parts;
  while (parts.size() < NUM_ORTHANTS + 1) {
    const size_t end = text.find(SEPARATOR);
    CHECK(end != std::string_view::npos) << "Expected 32 trees.";
    parts.push_back(text.substr(0, end));
    text.remove_prefix(end + SEPARATOR.size());
  }
  CHECK(text.empty()) << "There is text after the trees.";

  CubeData data;
  data.holds = std::string(parts[0]);
  for (int i = 0; i < NUM_ORTHANTS; i++) {
    data.trees.push_back(ParseKernelTree(parts[i + 1]));
  }
  return data;
}

// Parses "-80, -16, -48".
static std::optional<CubeCentre> ParseTriple(std::string_view text) {
  const std::vector<std::string> items = Util::Split(text, ',');
  CubeCentre centre = {0, 0, 0};
  if (items.size() != centre.size()) return std::nullopt;
  for (size_t i = 0; i < centre.size(); i++) {
    const std::optional<int64_t> value =
      Util::ParseInt64Opt(Util::NormalizeWhitespace(items[i]));
    if (!value.has_value()) return std::nullopt;
    centre[i] = (int)value.value();
  }
  return {centre};
}

std::vector<CubeCentre> ParseCentres(std::string_view lean) {
  static constexpr std::string_view OPEN = "⟨", CLOSE = "⟩";
  const size_t start = lean.find("def centres");
  CHECK(start != std::string_view::npos) << "There is no list of centres.";
  lean.remove_prefix(start);

  std::vector<CubeCentre> centres;
  for (;;) {
    const size_t open = lean.find(OPEN);
    if (open == std::string_view::npos) return centres;
    lean.remove_prefix(open + OPEN.size());
    const std::optional<CubeCentre> centre =
      ParseTriple(lean.substr(0, lean.find(CLOSE)));
    if (centre.has_value()) centres.push_back(centre.value());
  }
}

static std::string CentreText(const CubeCentre &centre) {
  return std::format("{}, {}, {}", centre[0], centre[1], centre[2]);
}

// Writes a tree with only the leaves of one part.
struct TreeWriter {
  // The part of each leaf, for all trees of the cube.
  std::span<const int> part_of_leaf;
  int part = 0;
  // The number of leaves so far.
  size_t num_leaves = 0;
  std::string out;

  void Write(const KernelTree &tree) {
    std::span<const KernelTree::Node> nodes = tree.nodes;
    WriteNode(&nodes, false);
    CHECK(nodes.empty());
  }

 private:
  // Consumes the nodes of a subtree. Returns false if none of its leaves
  // is in the part.
  bool WriteNode(std::span<const KernelTree::Node> *nodes, bool parens) {
    CHECK(!nodes->empty());
    const KernelTree::Node &node = nodes->front();
    *nodes = nodes->subspan(1);

    const size_t start = out.size();
    if (parens) out += "(";
    bool used = false;
    if (node.leaf) {
      out += std::format(".l {}", node.data);
      CHECK(num_leaves < part_of_leaf.size());
      used = part_of_leaf[num_leaves] == part;
      num_leaves++;
    } else {
      out += std::format(".c {} ", node.data);
      const bool left = WriteNode(nodes, true);
      out += " ";
      const bool right = WriteNode(nodes, true);
      used = left || right;
    }
    if (parens) out += ")";

    if (!used) {
      out.resize(start);
      out += ".skip";
    }
    return used;
  }
};

static std::string CubeText(std::string_view name, const CubeCentre &centre,
                            std::string_view note, const CubeData &data,
                            std::span<const int> part_of_leaf, int part) {
  const std::string at = CentreText(centre);
  std::string text = std::format(
      "module\n\n"
      "public import SeptopertFamilyKernel.Check\n\n"
      "/-!\n"
      "# The cube with the centre `({})`{}\n\n"
      "Written by `search/septopert-family/kernel-modules.cc`.\n"
      "-/\n\n"
      "@[expose] public section\n\n"
      "namespace NearSept.Kernel.{}\n"
      "set_option maxRecDepth 100000\n\n"
      "def H : List (List KHold) := [\n"
      "{}]\n\n"
      "def trees : List KTree := [\n",
      at, note, name, data.holds);

  TreeWriter writer{.part_of_leaf = part_of_leaf, .part = part};
  for (size_t i = 0; i < data.trees.size(); i++) {
    writer.out += i == 0 ? "  " : ",\n  ";
    writer.Write(data.trees[i]);
  }
  text += writer.out;

  text += std::format(
      "]\n\n"
      "theorem ok : cubeOK (Cube.member ⟨{}⟩) H 1 trees = true := "
      "by decide +kernel\n\n"
      "end NearSept.Kernel.{}\n",
      at, name);
  return text;
}

CubeModules MakeCubeModules(int number, const CubeCentre &centre,
                            const CubeData &data, int64_t limit) {
  std::vector<int64_t> leaf_sizes;
  int64_t total = 0;
  for (const KernelTree &tree : data.trees) {
    for (const KernelTree::Node &node : tree.nodes) {
      if (!node.leaf) continue;
      leaf_sizes.push_back((int64_t)node.data.size());
      total += leaf_sizes.back();
    }
  }

  int64_t num_parts = 1;
  if (total > limit) {
    const int64_t part_size = limit * 5 / 6;
    CHECK(part_size > 0) << "The limit is too small.";
    num_parts = (total + part_size - 1) / part_size;
    CHECK(num_parts <= 26) << "The parts are named with one letter.";
  }

  std::vector<int> part_of_leaf;
  int64_t before = 0;
  for (int64_t size : leaf_sizes) {
    part_of_leaf.push_back(
        (int)std::min(num_parts - 1, before * num_parts / total));
    before += size;
  }

  CubeModules cube{.centre = centre};
  for (int part = 0; part < num_parts; part++) {
    std::string name = std::format("C{:02}", number);
    std::string note;
    if (num_parts > 1) {
      name.push_back((char)('a' + part));
      note = std::format(", part {} of {}", part + 1, num_parts);
    }
    cube.parts.push_back(LeanModule{
        .name = name,
        .text = CubeText(name, centre, note, data, part_of_leaf, part)});
  }
  return cube;
}

static std::string ClaimText(std::string_view name, const CubeModules &cube) {
  std::string proof;
  for (const LeanModule &part : cube.parts) {
    const std::string one = std::format(
        "(Parts.of_cubeOK (by decide +kernel) (by decide +kernel) {}.ok)",
        part.name);
    proof = proof.empty() ? one :
      std::format("({}.merge\n    {})", proof, one);
  }
  return std::format(
      "theorem {}.all : ∀ i < 32, ∃ T : KTree, T.full = true ∧ "
      "Part (member ⟨{}⟩) (1 + 2 * i) T :=\n"
      "  {}.all (by decide +kernel)\n",
      name, CentreText(cube.centre), proof);
}

std::string TheoremText(std::span<const CubeModules> cubes) {
  std::string imports, claims;
  std::vector<std::string> proofs;
  for (size_t i = 0; i < cubes.size(); i++) {
    for (const LeanModule &part : cubes[i].parts) {
      imports += std::format("public import SeptopertFamilyKernel.Cubes.{}\n",
                             part.name);
    }
    const std::string name = std::format("C{:02}", i + 1);
    claims += ClaimText(name, cubes[i]);
    proofs.push_back(std::format("Kernel.{}.all", name));
  }

  std::string text = "module\n\npublic import SeptopertFamilyKernel.Family\n";
  text += imports;
  text += THEOREM_DOC;
  text += claims;
  text += THEOREM_START;
  text += Util::Join(proofs, ", ");
  text += THEOREM_END;
  return text;
}
