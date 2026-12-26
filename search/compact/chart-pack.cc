#include "chart-pack.h"

#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <format>
#include <iterator>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "certificate.h"
#include "chart-certificate.h"
#include "chart-poly.h"
#include "chart-spec.h"
#include "chart.h"
#include "solid.h"
#include "util.h"
#include "vec3.h"

// Instead of an axis: the box is outside of the chamber.
static constexpr int OUTSIDE_TAG = 5;
// The decoder reads trees up to this depth.
static constexpr int MAX_LEAN_DEPTH = 31;

static std::vector<ChartContact> ContactsOfPower(const ChartWitness &witness,
                                                 int power) {
  std::vector<ChartContact> contacts;
  for (const ChartContact &contact : witness.contacts) {
    if (contact.pair.power == power) contacts.push_back(contact);
  }
  return contacts;
}

static void PutChecked(int64_t value, int width, Bits *out) {
  CHECK(value >= 0 && width < 63 && value >> width == 0) << value <<
    " doesn't fit in " << width << " digits.";
  out->Put((uint64_t)value, width);
}

int LeafBits(const ChartWitness &witness) {
  int64_t largest = 1, largest_stored = 0;
  for (int64_t x : witness.multipliers) largest = std::max(largest, x);
  for (int power = 0; power <= MAX_POWER; power++) {
    const std::vector<ChartContact> contacts =
      ContactsOfPower(witness, power);
    for (size_t i = 0; i < contacts.size(); i++) {
      for (int64_t x : contacts[i].c) {
        largest = std::max(largest, std::abs(x));
        if (i + 1 < contacts.size()) {
          largest_stored = std::max(largest_stored, x);
        }
      }
    }
  }
  const int bits = std::bit_width((uint64_t)(largest - 1));
  // The range of the stored numbers is [-2^bits, 2^bits).
  return largest_stored == int64_t{1} << bits ? bits + 1 : bits;
}

static void PackWitness(const ChartWitness &witness, int vertex_digits,
                        Bits *out) {
  const int bits = LeafBits(witness);
  PutChecked(bits, 5, out);

  const auto &[l0, l1] = witness.multipliers;
  const bool has_multipliers = l0 != 0 || l1 != 0;
  PutChecked(has_multipliers ? 1 : 0, 1, out);
  if (has_multipliers) {
    const int width = std::bit_width((uint64_t)std::max(l0, l1));
    PutChecked(width, 5, out);
    PutChecked(l0, width, out);
    PutChecked(l1, width, out);
  }

  size_t num_packed = 0;
  for (int power = 0; power <= MAX_POWER; power++) {
    const std::vector<ChartContact> contacts =
      ContactsOfPower(witness, power);
    num_packed += contacts.size();
    PutChecked((int64_t)contacts.size(), 4, out);
    Int3 sum = {0, 0, 0};
    for (size_t i = 0; i < contacts.size(); i++) {
      PutChecked(contacts[i].pair.inner, vertex_digits, out);
      PutChecked(contacts[i].pair.outer, vertex_digits, out);
      sum = Add(sum, contacts[i].c);
      if (i + 1 == contacts.size()) break;
      for (int64_t x : contacts[i].c) {
        PutChecked(x + (int64_t{1} << bits), bits + 1, out);
      }
    }
    CHECK(sum == (Int3{0, 0, 0})) << "The sum of the vectors isn't zero.";
  }
  CHECK(num_packed == witness.contacts.size()) << "Bad power of s.";
}

static void PackBox(const Chart &chart, const ChartTree &tree,
                    const ChartBox &box, int depth, Bits *out) {
  CHECK(depth <= MAX_LEAN_DEPTH);
  switch (tree.kind) {
  case ChartTree::Kind::SPLIT: {
    PutChecked(0, 1, out);
    PutChecked(tree.axis, 3, out);
    const auto &[low, high] = box.Halves(tree.axis);
    PackBox(chart, tree.halves[0], low, depth + 1, out);
    PackBox(chart, tree.halves[1], high, depth + 1, out);
    break;
  }

  case ChartTree::Kind::OUTSIDE: {
    const std::optional<OutsideReason> reason = Outside(chart, box);
    CHECK(reason.has_value()) << chart.name << ": a box isn't outside.";
    PutChecked(0, 1, out);
    PutChecked(OUTSIDE_TAG, 3, out);
    PutChecked(reason.value().inequality, 2, out);
    PutChecked(reason.value().variable, 3, out);
    break;
  }

  case ChartTree::Kind::LEAF:
    PutChecked(1, 1, out);
    PackWitness(tree.witness,
                std::bit_width((uint64_t)chart.vertices.size() - 1), out);
    break;

  case ChartTree::Kind::OPEN:
    LOG(FATAL) << chart.name << " has an open box.";
  }
}

void PackChartTree(const Chart &chart, const ChartTree &tree, Bits *out) {
  PackBox(chart, tree, chart.root, 0, out);
}

// The largest number of splits of each axis on a branch.
static std::array<int, NUM_VARIABLES> SplitDepth(const ChartTree &tree) {
  std::array<int, NUM_VARIABLES> depth = {0, 0, 0, 0, 0};
  for (const ChartTree &half : tree.halves) {
    const std::array<int, NUM_VARIABLES> other = SplitDepth(half);
    for (int i = 0; i < NUM_VARIABLES; i++) {
      depth[i] = std::max(depth[i], other[i]);
    }
  }
  if (tree.kind == ChartTree::Kind::SPLIT) depth[tree.axis]++;
  return depth;
}

static std::string LeanVector(const Int3 &v) {
  return std::format("⟨{}, {}, {}⟩", v[0], v[1], v[2]);
}

static std::string LeanTuple(const std::vector<int64_t> &values) {
  std::vector<std::string> parts;
  for (int64_t x : values) parts.push_back(std::format("{}", x));
  return Util::Join(parts, ", ");
}

static std::string SpecForLean(const ChartFamily &family,
                               const std::vector<int64_t> &denominators) {
  std::vector<std::string> chamber;
  for (const auto &[a, b] : family.chamber) {
    chamber.push_back(std::format("({}, {})", a, b));
  }
  std::string mirror = "none";
  if (family.mirror.has_value()) {
    const auto &[m0, m1, m2, m3] = family.mirror.value();
    CHECK(m0 == 0) << "Lean has only mirrors.";
    mirror = std::format("some ({}, {}, {})", m1, m2, m3);
  }
  return std::format(
      "def spec{} (P : Solid) : Spec where\n"
      "  P := P\n"
      "  e := {}\n  B1 := {}\n  B2 := {}\n"
      "  W0 := {}\n  W1 := {}\n  W2 := {}\n"
      "  k := {}\n  l := {}\n  q := {}\n  E := {}\n"
      "  cham := [{}]\n  den := ⟨{}⟩\n  mir := {}\n\n",
      family.name, LeanVector(family.e), LeanVector(family.b1),
      LeanVector(family.b2), LeanVector(family.w[0]), LeanVector(family.w[1]),
      LeanVector(family.w[2]), family.spin_power, family.spin_factor,
      family.scalar, MAX_POWER, Util::Join(chamber, ", "),
      LeanTuple(denominators), mirror);
}

std::string ChartsForLean(const Solid &solid,
                          const std::vector<ChartFamily> &families,
                          const std::vector<ChartCertificate> &certificates) {
  std::string out;
  for (const ChartFamily &family : families) {
    // By region, view face and rotation face.
    std::map<ChartFace, const ChartTree *> trees;
    std::array<int, NUM_VARIABLES> depth = {0, 0, 0, 0, 0};
    for (const ChartCertificate &certificate : certificates) {
      if (certificate.family != family.name) continue;
      CHECK(!trees.contains(certificate.face)) << family.name <<
        " has two trees for a face.";
      trees[certificate.face] = &certificate.tree;
      const std::array<int, NUM_VARIABLES> other =
        SplitDepth(certificate.tree);
      for (int i = 0; i < NUM_VARIABLES; i++) {
        depth[i] = std::max(depth[i], other[i]);
      }
    }
    if (trees.empty()) continue;

    // With these denominators, the ends of all intervals are integers. The
    // coordinates between -1 and 1 have at least 16, for uniformity.
    const ChartBox root =
      MakeChart(solid, family, trees.begin()->first).root;
    std::vector<int64_t> denominators;
    for (int i = 0; i < NUM_VARIABLES; i++) {
      const BigRat piece = BigRat::FromDouble(
          std::ldexp(root.hi[i] - root.lo[i], -depth[i]));
      const int64_t denominator =
        BigInt::LCM(BigRat::FromDouble(root.lo[i]).Denominator(),
                    piece.Denominator()).ToInt().value();
      const bool standard = i != VAR_S && !(i == VAR_X1 && family.curve);
      denominators.push_back(std::max(denominator,
                                      int64_t{standard ? 16 : 1}));
    }
    out += SpecForLean(family, denominators);

    auto it = trees.begin();
    while (it != trees.end()) {
      const ChartFace first = it->first;
      const Chart root_chart = MakeChart(solid, family, first);
      Bits bits;
      std::vector<int64_t> rotation_faces;
      for (; it != trees.end() && it->first.region == first.region &&
             it->first.view_face == first.view_face; ++it) {
        PackChartTree(MakeChart(solid, family, it->first), *it->second, &bits);
        rotation_faces.push_back(it->first.rotation_face);
      }

      auto Corner = [&](const std::array<double, NUM_VARIABLES> &x) {
        std::vector<int64_t> numerators;
        for (int i = 0; i < NUM_VARIABLES; i++) {
          numerators.push_back((int64_t)(x[i] * denominators[i]));
        }
        return LeanTuple(numerators);
      };
      const std::string face =
        first.region == 1 ? "" : std::format("{}", first.view_face);
      std::format_to(
          std::back_inserter(out),
          "theorem c{}_{}{} : Oks (spec{}.{}{}{}{}) ⟨{}⟩ ⟨{}⟩ {} := "
          "oks_of_tests\n  {}\n  (by decide +kernel)\n\n",
          family.name, first.region, face, family.name,
          family.curve ? "cv" : "pt", first.region, face.empty() ? "" : " ",
          face, Corner(root_chart.root.lo), Corner(root_chart.root.hi),
          rotation_faces.size() == 6 ? std::string("faces") :
          "[" + LeanTuple(rotation_faces) + "]", bits.Hex());
    }
  }
  return out;
}
