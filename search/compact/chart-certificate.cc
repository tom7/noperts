#include "chart-certificate.h"

#include <cstddef>
#include <cstdint>
#include <format>
#include <iterator>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

#include "base/logging.h"
#include "chart.h"
#include "util.h"
#include "vec3.h"

int ChartTree::Count(Kind which) const {
  int count = kind == which ? 1 : 0;
  for (const ChartTree &half : halves) count += half.Count(which);
  return count;
}

static void AppendTree(const ChartTree &tree, std::string *out) {
  auto to = std::back_inserter(*out);
  switch (tree.kind) {
  case ChartTree::Kind::SPLIT:
    std::format_to(to, "split {}\n", tree.axis);
    for (const ChartTree &half : tree.halves) AppendTree(half, out);
    break;

  case ChartTree::Kind::OUTSIDE:
    out->append("outside\n");
    break;

  case ChartTree::Kind::OPEN:
    out->append("open\n");
    break;

  case ChartTree::Kind::LEAF:
    std::format_to(to, "leaf {} {}\n", tree.witness.multipliers[0],
                   tree.witness.multipliers[1]);
    for (const ChartContact &contact : tree.witness.contacts) {
      std::format_to(to, "contact {} {} {}  {} {} {}\n", contact.pair.inner,
                     contact.pair.outer, contact.pair.power, contact.c[0],
                     contact.c[1], contact.c[2]);
    }
    break;
  }
}

std::string ChartCertificatesToString(
    const std::vector<ChartCertificate> &certificates) {
  std::string out;
  for (const ChartCertificate &certificate : certificates) {
    std::format_to(std::back_inserter(out), "chart {} {} {} {}\n",
                   certificate.family, certificate.face.region,
                   certificate.face.view_face, certificate.face.rotation_face);
    AppendTree(certificate.tree, &out);
  }
  return out;
}

namespace {
// Consumes the lines.
struct Parser {
  explicit Parser(std::string_view contents) {
    for (const std::string &line : Util::SplitToLines(contents)) {
      const std::string normal = Util::NormalizeWhitespace(line);
      if (!normal.empty()) lines.push_back(Util::Tokenize(normal, ' '));
    }
    rest = lines;
  }

  bool NextIs(std::string_view keyword) const {
    return !rest.empty() && rest.front()[0] == keyword;
  }

  // The values of the next line.
  std::vector<std::string> Line(std::string_view keyword, size_t count) {
    CHECK(NextIs(keyword)) << "Expected " << keyword;
    std::vector<std::string> words = rest.front();
    CHECK(words.size() == count + 1) << Util::Join(words, " ");
    words.erase(words.begin());
    rest = rest.subspan(1);
    return words;
  }

  static int64_t Int(const std::string &word) {
    const std::optional<int64_t> value = Util::ParseInt64Opt(word);
    CHECK(value.has_value()) << "Not an integer: " << word;
    return value.value();
  }

  // In [0, limit).
  static int Index(const std::string &word, int limit) {
    const int64_t value = Int(word);
    CHECK(value >= 0 && value < limit) << word << " is out of range.";
    return (int)value;
  }

  ChartTree Tree() {
    ChartTree tree;
    if (NextIs("split")) {
      tree.kind = ChartTree::Kind::SPLIT;
      tree.axis = Index(Line("split", 1)[0], NUM_VARIABLES);
      tree.halves.push_back(Tree());
      tree.halves.push_back(Tree());

    } else if (NextIs("outside")) {
      tree.kind = ChartTree::Kind::OUTSIDE;
      Line("outside", 0);

    } else {
      tree.kind = ChartTree::Kind::LEAF;
      const std::vector<std::string> multipliers = Line("leaf", 2);
      tree.witness.multipliers = {Int(multipliers[0]), Int(multipliers[1])};
      while (NextIs("contact")) {
        const std::vector<std::string> words = Line("contact", 6);
        tree.witness.contacts.push_back(ChartContact{
            .pair = {Index(words[0], MAX_VERTICES),
                     Index(words[1], MAX_VERTICES),
                     Index(words[2], MAX_POWER + 1)},
            .c = {Int(words[3]), Int(words[4]), Int(words[5])}});
      }
    }
    return tree;
  }

  ChartCertificate Certificate() {
    const std::vector<std::string> words = Line("chart", 4);
    ChartCertificate certificate = {
      .family = words[0],
      .face = {Index(words[1], 3), Index(words[2], 4), Index(words[3], 6)}};
    certificate.tree = Tree();
    return certificate;
  }

  std::vector<std::vector<std::string>> lines;
  std::span<const std::vector<std::string>> rest;
};
}  // namespace

std::vector<ChartCertificate> ParseChartCertificates(
    std::string_view contents) {
  Parser parser(contents);
  std::vector<ChartCertificate> certificates;
  while (!parser.rest.empty()) certificates.push_back(parser.Certificate());
  return certificates;
}

std::vector<ChartCertificate> ReadChartCertificates(
    const std::string &filename) {
  std::optional<std::string> contents = Util::ReadFileOpt(filename);
  CHECK(contents.has_value()) << "Can't read " << filename;
  return ParseChartCertificates(contents.value());
}
