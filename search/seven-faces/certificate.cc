#include "certificate.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <iterator>
#include <memory>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "chart.h"
#include "exact-leaf.h"
#include "util.h"

int Tree::NumLeaves() const {
  if (type != Type::SPLIT) return 1;
  return low->NumLeaves() + high->NumLeaves();
}

int Tree::Depth() const {
  if (type != Type::SPLIT) return 0;
  return 1 + std::max(low->Depth(), high->Depth());
}

static void AppendTree(const Tree &tree, std::string *out) {
  switch (tree.type) {
  case Tree::Type::SPLIT:
    std::format_to(std::back_inserter(*out), "split {}\n", tree.axis);
    AppendTree(*tree.low, out);
    AppendTree(*tree.high, out);
    break;
  case Tree::Type::SMALL:
    out->append("small\n");
    break;
  case Tree::Type::LEAF:
    std::format_to(std::back_inserter(*out), "leaf {}", tree.leaf.kind);
    for (const auto &number : tree.leaf.a) {
      for (int64_t x : number) {
        std::format_to(std::back_inserter(*out), " {}", x);
      }
    }
    out->append("\n");
    break;
  }
}

std::string CertificateToString(const Certificate &certificate) {
  std::string out = std::format("chart {}\n", certificate.chart);
  for (const auto &tree : certificate.trees) AppendTree(*tree, &out);
  return out;
}

static std::unique_ptr<Tree> ParseTree(const std::vector<std::string> &lines,
                                       size_t *next) {
  CHECK(*next < lines.size()) << "The certificate is not complete.";
  std::string_view line = lines[(*next)++];
  const std::string word(Util::NextToken(&line, ' '));
  auto NextInt = [&]() {
    const std::string token(Util::NextToken(&line, ' '));
    const int64_t value = Util::ParseInt64(token, INT64_MIN);
    CHECK(value != INT64_MIN) << "Bad number: " << token;
    return value;
  };

  auto tree = std::make_unique<Tree>();
  if (word == "split") {
    tree->type = Tree::Type::SPLIT;
    tree->axis = (int)NextInt();
    CHECK(tree->axis >= 0 && tree->axis < NUM_PARAMETERS);
    tree->low = ParseTree(lines, next);
    tree->high = ParseTree(lines, next);

  } else if (word == "small") {
    tree->type = Tree::Type::SMALL;

  } else if (word == "leaf") {
    tree->type = Tree::Type::LEAF;
    tree->leaf.kind = (int)NextInt();
    for (auto &number : tree->leaf.a) {
      for (int64_t &x : number) x = NextInt();
    }
    SetDigits(&tree->leaf);

  } else {
    LOG(FATAL) << "Bad line: " << word;
  }
  return tree;
}

Certificate ParseCertificate(std::string_view text) {
  const std::vector<std::string> lines = Util::SplitToLines(text);
  CHECK(!lines.empty());
  std::string_view first = lines[0];
  CHECK(Util::NextToken(&first, ' ') == "chart");
  Certificate certificate{.chart = std::string(Util::NextToken(&first, ' '))};

  size_t next = 1;
  for (size_t i = 0; i < GetChart(certificate.chart).roots.size(); i++) {
    certificate.trees.push_back(ParseTree(lines, &next));
  }
  for (; next < lines.size(); next++) {
    CHECK(lines[next].empty()) << "More lines than needed.";
  }
  return certificate;
}

void Bits::Put(uint64_t put_value, int width) {
  CHECK(width < 64 && put_value >> width == 0) << put_value <<
    " doesn't fit in " << width << " digits.";
  value = value + BigInt::LeftShift(BigInt(put_value), size);
  size += width;
}

void Bits::Append(const Bits &other) {
  value = value + BigInt::LeftShift(other.value, size);
  size += other.size;
}

Bits PackTree(const Tree &tree) {
  static constexpr int SMALL_TAG = 4, LEAF_TAG = 5;
  Bits bits;
  switch (tree.type) {
  case Tree::Type::SPLIT:
    bits.Put(tree.axis, 3);
    bits.Append(PackTree(*tree.low));
    bits.Append(PackTree(*tree.high));
    break;

  case Tree::Type::SMALL:
    bits.Put(SMALL_TAG, 3);
    break;

  case Tree::Type::LEAF: {
    const Leaf &leaf = tree.leaf;
    bits.Put(LEAF_TAG, 3);
    bits.Put(leaf.kind, 4);
    bits.Put(leaf.constant_digits, 5);
    bits.Put(leaf.slope_digits, 5);
    auto PutSigned = [&](int64_t x, int digits) {
      bits.Put((uint64_t)(x + (int64_t{1} << (digits - 1))), digits);
    };
    for (const auto &number : leaf.a) {
      PutSigned(number[0], leaf.constant_digits);
    }
    for (const auto &number : leaf.a) {
      for (int i = 1; i < NUM_LINEAR; i++) {
        PutSigned(number[i], leaf.slope_digits);
      }
    }
    break;
  }
  }
  return bits;
}
