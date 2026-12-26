#include "kernel-modules.h"

#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "util.h"

#define CHECK_CONTAINS(text, part) \
  CHECK(Util::StrContains(text, part)) << (part) << "\nnot in:\n" << (text)

// The first tree has three leaves, the others have one.
static std::string ExampleText() {
  std::string text = "[.inner 1 2 3],\n[.corner 4 5]\n%\n";
  text += ".c 7 (.c 0x1f (.l 0xaaaa) (.l 0xbbbb)) (.l 0xcccc)\n%\n";
  for (int i = 1; i < NUM_ORTHANTS; i++) text += ".l 5\n%\n";
  return text;
}

static void TestParseCentres() {
  const std::vector<CubeCentre> centres = ParseCentres(
      "def other := [⟨1, 2, 3⟩]\n"
      "def centres : List Centre := [⟨-80, -16, 48⟩,\n"
      "  ⟨0, 16, -16⟩]\n"
      "theorem t : f ⟨a, b, c⟩ := ⟨x, y⟩\n");
  CHECK(centres.size() == 2);
  CHECK(centres[0] == (CubeCentre{-80, -16, 48}));
  CHECK(centres[1] == (CubeCentre{0, 16, -16}));
}

static void TestParseTree() {
  const KernelTree tree = ParseKernelTree("(.c 12 (.l 0xab) (.l 3))");
  CHECK(tree.nodes.size() == 3);
  CHECK(!tree.nodes[0].leaf);
  CHECK(tree.nodes[0].data == "12");
  CHECK(tree.nodes[1].leaf);
  CHECK(tree.nodes[1].data == "0xab");
  CHECK(tree.nodes[2].leaf);
  CHECK(tree.nodes[2].data == "3");
}

static void TestOneModule() {
  const CubeData data = ParseCubeData(ExampleText());
  CHECK(data.holds == "[.inner 1 2 3],\n[.corner 4 5]");
  CHECK(data.trees.size() == NUM_ORTHANTS);
  const CubeModules cube = MakeCubeModules(3, {-16, 0, 48}, data, 1000);
  CHECK(cube.parts.size() == 1);
  CHECK(cube.parts[0].name == "C03");
  const std::string &text = cube.parts[0].text;
  CHECK_CONTAINS(text, "namespace NearSept.Kernel.C03\n");
  CHECK_CONTAINS(text, "(Cube.member ⟨-16, 0, 48⟩)");
  CHECK_CONTAINS(text, "[\n[.inner 1 2 3],\n[.corner 4 5]]");
  CHECK_CONTAINS(
      text, "[\n  .c 7 (.c 0x1f (.l 0xaaaa) (.l 0xbbbb)) (.l 0xcccc),\n  .l 5");
  CHECK(!Util::StrContains(text, ".skip"));
}

// The leaves have 18 + 31 = 49 characters, so there are two parts with a
// limit of 30. The leaves that start before the middle are in the first one.
static void TestTwoParts() {
  const CubeData data = ParseCubeData(ExampleText());
  const CubeModules cube = MakeCubeModules(12, {1, 2, 3}, data, 30);
  CHECK(cube.parts.size() == 2);
  CHECK(cube.parts[0].name == "C12a");
  CHECK(cube.parts[1].name == "C12b");
  CHECK_CONTAINS(cube.parts[0].text, "`(1, 2, 3)`, part 1 of 2\n");
  CHECK_CONTAINS(cube.parts[1].text, "`(1, 2, 3)`, part 2 of 2\n");
  CHECK_CONTAINS(
      cube.parts[0].text,
      "  .c 7 (.c 0x1f (.l 0xaaaa) (.l 0xbbbb)) (.l 0xcccc),\n  .l 5,\n");
  CHECK_CONTAINS(cube.parts[0].text, ".skip]\n");
  CHECK_CONTAINS(cube.parts[1].text, "  .skip,\n  .skip,\n");
  CHECK_CONTAINS(cube.parts[1].text, "  .l 5]\n");
}

// Each leaf is in exactly one part, and a subtree without leaves is skipped.
static void TestManyParts() {
  const CubeData data = ParseCubeData(ExampleText());
  const CubeModules cube = MakeCubeModules(1, {0, 0, 0}, data, 7);
  CHECK(cube.parts.size() == 10);
  for (std::string_view leaf : {"0xaaaa", "0xbbbb", "0xcccc"}) {
    int count = 0;
    for (const LeanModule &part : cube.parts) {
      if (Util::StrContains(part.text, leaf)) count++;
    }
    CHECK(count == 1) << leaf;
  }
  CHECK_CONTAINS(cube.parts[0].text,
                 "  .c 7 (.c 0x1f (.l 0xaaaa) .skip) .skip,\n");
  CHECK_CONTAINS(cube.parts[2].text, "  .c 7 .skip (.l 0xcccc),\n");
}

static void TestTheorem() {
  const CubeData data = ParseCubeData(ExampleText());
  const std::vector<CubeModules> cubes = {
    MakeCubeModules(1, {1, 2, 3}, data, 1000),
    MakeCubeModules(2, {4, 5, 6}, data, 30),
  };
  const std::string text = TheoremText(cubes);
  for (std::string_view name : {"C01", "C02a", "C02b"}) {
    CHECK_CONTAINS(
        text, std::format("import SeptopertFamilyKernel.Cubes.{}\n", name));
    CHECK_CONTAINS(text, std::format("{}.ok)", name));
  }
  CHECK_CONTAINS(text, "theorem C01.all : ");
  CHECK_CONTAINS(text, "theorem C02.all : ");
  CHECK_CONTAINS(text, "(member ⟨4, 5, 6⟩)");
  CHECK_CONTAINS(text, "⟨Kernel.C01.all, Kernel.C02.all,\n");
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestParseCentres();
  TestParseTree();
  TestOneModule();
  TestTwoParts();
  TestManyParts();
  TestTheorem();

  Print("OK\n");
  return 0;
}
