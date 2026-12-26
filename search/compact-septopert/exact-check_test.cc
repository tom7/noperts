// Runs on the certificates in cert/, from the solid's directory.

#include "exact-check.h"

#include <array>
#include <cstddef>
#include <cstdint>
#include <format>
#include <string>
#include <string_view>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "util.h"

#ifndef SOLID
#define SOLID "solid-septopert.h"
#endif
#include SOLID

// These have every kind of node: M has multipliers, and U has boxes outside of
// the chamber.
static const std::vector<std::string> FILES = {"M", "R0", "U"};

static SolidVertices Vertices() {
  SolidVertices vertices;
  for (int v = 0; v < 7; v++) {
    for (int i = 0; i < 3; i++) vertices[v][i] = VX[v][i];
  }
  return vertices;
}

static std::vector<std::string> ReadLines(const std::string &name) {
  std::vector<std::string> lines =
    Util::ReadFileToLines(std::format("cert/{}.txt", name));
  CHECK(!lines.empty()) << "Can't read cert/" << name << ".txt";
  return lines;
}

static CheckResult CheckLines(const std::vector<std::string> &lines) {
  return CheckLocalCharts(Vertices(), Util::Join(lines, "\n"));
}

#define CHECK_REJECTED(lines) do {                              \
    const CheckResult result = CheckLines(lines);               \
    CHECK(!result.errors.empty()) << "Accepted a bad file.";    \
  } while (0)

// The index of the first line with the prefix, after the given line.
static size_t FindLine(const std::vector<std::string> &lines,
                       std::string_view prefix, size_t start = 0) {
  for (size_t i = start; i < lines.size(); i++) {
    if (lines[i].starts_with(prefix)) return i;
  }
  LOG(FATAL) << "There is no line " << prefix;
}

// The integers of a leaf: the number of contacts; then the pair and the vector
// of each contact; then the multipliers.
static std::vector<int64_t> LeafValues(const std::string &line) {
  std::vector<std::string> fields = Util::Tokenize(line, ' ');
  std::vector<int64_t> values;
  for (size_t i = 1; i < fields.size(); i++) {
    values.push_back(Util::ParseInt64(fields[i]));
  }
  return values;
}

static std::string LeafLine(const std::vector<int64_t> &values) {
  std::string line = "L";
  for (int64_t x : values) line += std::format(" {}", x);
  return line;
}

static void TestAccepts() {
  for (const std::string &name : FILES) {
    const CheckResult result = CheckLines(ReadLines(name));
    for (const std::string &error : result.errors) {
      Print("{}: {}\n", name, error);
    }
    CHECK(result.errors.empty()) << name;
    CHECK(result.charts > 0 && result.leaves > 0) << name;
  }
}

static void TestRejectsUnbalanced() {
  for (const std::string &name : FILES) {
    std::vector<std::string> lines = ReadLines(name);
    std::string &leaf = lines[FindLine(lines, "L ")];
    std::vector<int64_t> values = LeafValues(leaf);
    values[2]++;
    leaf = LeafLine(values);
    CHECK_REJECTED(lines);
  }
}

static void TestRejectsOppositeDirections() {
  for (const std::string &name : FILES) {
    std::vector<std::string> lines = ReadLines(name);
    std::string &leaf = lines[FindLine(lines, "L ")];
    std::vector<int64_t> values = LeafValues(leaf);
    for (int i = 0; i < values[0]; i++) {
      for (int j = 0; j < 3; j++) values[2 + 4 * i + j] *= -1;
    }
    leaf = LeafLine(values);
    CHECK_REJECTED(lines);
  }
}

static void TestRejectsTrivialLeaf() {
  // A leaf without contacts satisfies every inequality.
  for (const std::string &name : FILES) {
    std::vector<std::string> lines = ReadLines(name);
    std::string &leaf = lines[FindLine(lines, "L ")];
    std::vector<int64_t> values = LeafValues(leaf);
    values.erase(values.begin(), values.begin() + 1 + 4 * values[0]);
    for (int64_t &x : values) x = 0;
    values.insert(values.begin(), 0);
    leaf = LeafLine(values);
    CHECK_REJECTED(lines);
  }
}

static void TestRejectsNegativeMultiplier() {
  std::vector<std::string> lines = ReadLines("M");
  std::string &leaf = lines[FindLine(lines, "L ")];
  std::vector<int64_t> values = LeafValues(leaf);
  CHECK((int64_t)values.size() > 1 + 4 * values[0]);
  values.back() = -1;
  leaf = LeafLine(values);
  CHECK_REJECTED(lines);
}

static void TestRejectsWrongOutside() {
  // This box has views in the chamber.
  std::vector<std::string> lines = ReadLines("R0");
  lines[FindLine(lines, "L ")] = "X";
  CHECK_REJECTED(lines);
}

static void TestRejectsLargerBox() {
  // The leaf is right only for small rotations.
  for (const std::string &name : FILES) {
    std::vector<std::string> lines = ReadLines(name);
    lines[FindLine(lines, "BOX")] = "BOX 0 100 -1 1 -1 1 -1 1 -1 1";
    CHECK_REJECTED(lines);
  }

  // The directions are reversed for negative s.
  {
    std::vector<std::string> lines = ReadLines("R0");
    std::string &box = lines[FindLine(lines, "BOX")];
    CHECK(box.starts_with("BOX 0 1/8 "));
    box = "BOX -1/8 1/8 " + box.substr(10);
    CHECK_REJECTED(lines);
  }
}

static void TestRejectsWrongTree() {
  // Without the last node.
  for (const std::string &name : FILES) {
    std::vector<std::string> lines = ReadLines(name);
    lines.erase(lines.begin() + FindLine(lines, "END") - 1);
    CHECK_REJECTED(lines);
  }

  // With another node.
  for (const std::string &name : FILES) {
    std::vector<std::string> lines = ReadLines(name);
    const size_t leaf = FindLine(lines, "L ");
    lines.insert(lines.begin() + leaf, lines[leaf]);
    CHECK_REJECTED(lines);
  }
}

static void TestRejectsMalformed() {
  // Without the end of the file.
  for (const std::string &name : FILES) {
    std::vector<std::string> lines = ReadLines(name);
    lines.resize(lines.size() / 2);
    CHECK_REJECTED(lines);
  }

  // A leaf has one integer less or more than it should.
  {
    std::vector<std::string> lines = ReadLines("M");
    std::string &leaf = lines[FindLine(lines, "L ")];
    std::vector<int64_t> values = LeafValues(leaf);
    values.pop_back();
    leaf = LeafLine(values);
    CHECK_REJECTED(lines);
  }

  {
    std::vector<std::string> lines = ReadLines("M");
    lines[FindLine(lines, "L ")] += " 0";
    CHECK_REJECTED(lines);
  }

  // Division by zero.
  {
    std::vector<std::string> lines = ReadLines("R0");
    lines[FindLine(lines, "BOX")] = "BOX 0 1/0 -1 1 -1 1 -1 1 -1 1";
    CHECK_REJECTED(lines);
  }

  CHECK_REJECTED(std::vector<std::string>{});
}

static void TestRejectsWrongSolid() {
  SolidVertices vertices = Vertices();
  for (std::array<int64_t, 3> &vertex : vertices) vertex[0] *= 2;
  const std::string contents = Util::Join(ReadLines("R0"), "\n");
  CHECK(!CheckLocalCharts(vertices, contents).errors.empty());
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestAccepts();
  TestRejectsUnbalanced();
  TestRejectsOppositeDirections();
  TestRejectsTrivialLeaf();
  TestRejectsNegativeMultiplier();
  TestRejectsWrongOutside();
  TestRejectsLargerBox();
  TestRejectsWrongTree();
  TestRejectsMalformed();
  TestRejectsWrongSolid();

  Print("OK\n");
  return 0;
}
