#include "field-pack.h"

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <string>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "certificate.h"
#include "chart-poly.h"
#include "field-certificate.h"
#include "field-chart.h"
#include "vec3.h"

namespace {
// Decodes as FieldTree.lean does. The parts of a leaf that the certificate
// doesn't have are only checked.
struct Decoder {
  Decoder(const Bits &digits, const FieldCharts &charts,
          const FieldChart &chart, int max_power)
      : reader(digits), charts(charts), chart(chart), max_power(max_power),
        vertex_digits(
            std::bit_width((uint64_t)charts.vertices.size() - 1)) {}

  int64_t Nat(int width) { return (int64_t)reader.Get(width); }
  int64_t Num(int width) { return Nat(width) - (int64_t{1} << (width - 1)); }

  FieldTree Leaf() {
    FieldTree tree = {.kind = FieldTree::Kind::LEAF};
    const int width = (int)Nat(5);
    // The numbers of digits, divided by 8.
    CHECK(Nat(8) > 0);
    CHECK(Nat(8) > 0);
    const int direction_width = (int)Nat(5);
    int num_nonzero = 0;
    for (int i = 0; i < 3; i++) num_nonzero += Num(direction_width) != 0;
    CHECK(num_nonzero == 1);
    if (chart.mirror.has_value()) {
      for (int64_t &x : tree.witness.multipliers) x = Nat(16);
    }
    for (int power = 0; power <= max_power; power++) {
      const int num = (int)Nat(4);
      Int3 sum = {0, 0, 0};
      for (int i = 0; i < num; i++) {
        FieldContact contact = {.power = power};
        contact.inner = (int)Nat(vertex_digits);
        contact.outer = (int)Nat(vertex_digits);
        for (int j = 0; j < 3; j++) {
          contact.c[j] = i + 1 < num ? Num(width) : -sum[j];
          sum[j] += contact.c[j];
        }
        tree.witness.contacts.push_back(contact);
      }
    }
    return tree;
  }

  FieldTree Tree() {
    const int tag = (int)Nat(3);
    if (tag == 6) return Leaf();
    if (tag == 5) {
      return FieldTree{.kind = FieldTree::Kind::SKIP, .region = (int)Nat(3)};
    }
    FieldTree tree = {.kind = FieldTree::Kind::SPLIT, .axis = tag};
    tree.halves.push_back(Tree());
    tree.halves.push_back(Tree());
    return tree;
  }

  BitReader reader;
  const FieldCharts &charts;
  const FieldChart &chart;
  int max_power = 0;
  int vertex_digits = 0;
};
}  // namespace

static int MaxPower(const FieldTree &tree) {
  int power = 0;
  for (const FieldContact &contact : tree.witness.contacts) {
    power = std::max(power, contact.power);
  }
  for (const FieldTree &half : tree.halves) {
    power = std::max(power, MaxPower(half));
  }
  return power;
}

// The same tree, except that the contacts can have another order. All regions
// have to be used.
static bool SameTree(const FieldTree &a, const FieldTree &b) {
  if (a.kind != b.kind || a.axis != b.axis || a.region != b.region ||
      a.halves.size() != b.halves.size() ||
      a.witness.multipliers != b.witness.multipliers ||
      a.witness.contacts.size() != b.witness.contacts.size()) return false;
  for (const FieldContact &contact : a.witness.contacts) {
    if (std::count(b.witness.contacts.begin(), b.witness.contacts.end(),
                   contact) != 1) return false;
  }
  for (size_t i = 0; i < a.halves.size(); i++) {
    if (!SameTree(a.halves[i], b.halves[i])) return false;
  }
  return true;
}

static void TestSnubCube() {
  const FieldCharts charts = ReadFieldCertificate("charts/snub-cube.cert");
  int num_skipped = 0;
  for (const FieldChart &chart : charts.charts) {
    const Bits digits = PackFieldTree(charts, chart);
    Decoder decoder(digits, charts, chart, MaxPower(chart.tree));
    const FieldTree tree = decoder.Tree();
    CHECK(decoder.reader.Position() == digits.Size()) << chart.name;
    CHECK(SameTree(chart.tree, tree)) << chart.name;
    // So the first contact is the one that Lean needs.
    ChartBox box = chart.root;
    const FieldTree *leaf = &tree;
    while (leaf->kind == FieldTree::Kind::SPLIT) {
      box = box.Halves(leaf->axis).first;
      leaf = &leaf->halves[0];
    }
    if (leaf->kind == FieldTree::Kind::LEAF) {
      CHECK(TestFieldLeaf(charts, chart, box, leaf->witness)) << chart.name;
      CHECK(FindDirection(charts, chart, box, leaf->witness).value()
            .contact == 0) << chart.name;
    }
    num_skipped += tree.Count(FieldTree::Kind::SKIP);
  }
  CHECK(num_skipped > 0);
}

static void TestText() {
  const FieldCharts charts = ReadFieldCertificate("charts/snub-cube.cert");
  const std::string text = FieldChartsForLean("Module.Part", charts);
  CHECK(text.find("public import Module.Part\n") != std::string::npos);
  CHECK(text.find("namespace Module\n") != std::string::npos);
  for (const FieldChart &chart : charts.charts) {
    CHECK(text.find("theorem " + chart.name + " : ") != std::string::npos);
    CHECK(text.find(PackFieldTree(charts, chart).Hex()) != std::string::npos);
  }
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestSnubCube();
  TestText();

  Print("OK\n");
  return 0;
}
