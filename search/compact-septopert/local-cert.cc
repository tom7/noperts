#include "local-cert.h"

#include <array>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "bignum/polynomial.h"
#include "util.h"

std::pair<ChartBox, ChartBox> SplitBox(const ChartBox &box, int axis) {
  const BigRat mid = (box[axis].lo + box[axis].hi) / 2;
  ChartBox low = box, high = box;
  low[axis].hi = mid;
  high[axis].lo = mid;
  return {low, high};
}

Polynomial Dot(const PolyVec &a, const PolyVec &b) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

namespace {

// Consumes the text, one token at a time.
struct Parser {
  explicit Parser(std::string_view contents) : rest(contents) {
    Util::RemoveLeadingWhitespace(&rest);
  }

  bool Done() const { return rest.empty(); }

  std::string_view Token() {
    CHECK(!rest.empty()) << "Unexpected end of file.";
    const size_t len = std::min(rest.find_first_of(" \r\n\t"), rest.size());
    std::string_view token = rest.substr(0, len);
    rest.remove_prefix(len);
    Util::RemoveLeadingWhitespace(&rest);
    return token;
  }

  void Expect(std::string_view keyword) {
    std::string_view token = Token();
    CHECK(token == keyword) << "Expected " << keyword << " but got " << token;
  }

  int64_t Int() {
    std::string_view token = Token();
    std::optional<int64_t> value = Util::ParseInt64Opt(token);
    CHECK(value.has_value()) << "Not an integer: " << token;
    return value.value();
  }

  // In [0, limit).
  int Index(int limit) {
    const int64_t value = Int();
    CHECK(value >= 0 && value < limit) << value << " is out of range.";
    return (int)value;
  }

  Polynomial Poly() {
    Polynomial p;
    const int64_t num_terms = Int();
    for (int64_t i = 0; i < num_terms; i++) {
      Term term;
      for (const char *variable : CHART_VARIABLES) {
        const int exponent = Index(100);
        if (exponent > 0) term.product[variable] = exponent;
      }
      p = p + Polynomial(term, BigRat(Token()));
    }
    return p;
  }

  PolyVec Vec() {
    PolyVec v;
    for (Polynomial &p : v) p = Poly();
    return v;
  }

  ChartTree Tree(const LocalChart &chart) {
    ChartTree tree;
    std::string_view token = Token();
    if (token == "X") {
      tree.kind = ChartTree::Kind::OUTSIDE;

    } else if (token == "L") {
      tree.kind = ChartTree::Kind::LEAF;
      tree.contacts.resize(Index(chart.pairs.size() + 1));
      for (Contact &contact : tree.contacts) {
        contact.pair = Index(chart.pairs.size());
        for (int64_t &x : contact.force) x = Int();
      }
      tree.multipliers.resize(chart.mult.size());
      for (int64_t &x : tree.multipliers) x = Int();

    } else {
      tree.kind = ChartTree::Kind::SPLIT;
      CHECK(token.size() == 1 && token[0] >= '0' && token[0] <= '4') <<
          "Not a tree node: " << token;
      tree.axis = token[0] - '0';
      tree.low = std::make_unique<ChartTree>(Tree(chart));
      tree.high = std::make_unique<ChartTree>(Tree(chart));
    }
    return tree;
  }

  LocalChart Chart() {
    LocalChart chart;
    Expect("CHART");
    chart.name = std::string(Token());
    CHECK(chart.name.size() > 3) << chart.name;
    std::string_view digits = std::string_view(chart.name);
    digits.remove_prefix(digits.size() - 3);
    chart.region = digits[0] - '0';
    chart.view_face = digits[1] - '0';
    chart.rotation_face = digits[2] - '0';
    CHECK(chart.region == 1 || chart.region == 2) << chart.name;
    CHECK(chart.view_face >= 0 && chart.view_face < 4) << chart.name;
    CHECK(chart.rotation_face >= 0 && chart.rotation_face < 6) << chart.name;

    Expect("BOX");
    for (Interval &side : chart.root) {
      side.lo = BigRat(Token());
      side.hi = BigRat(Token());
    }
    Expect("N");
    chart.view = Vec();
    Expect("W");
    chart.rotation = Vec();

    Expect("MULT");
    chart.mult.resize(Index(100));
    for (Polynomial &p : chart.mult) p = Poly();

    Expect("PAIRS");
    chart.pairs.resize(Index(1000));
    for (ForcePair &pair : chart.pairs) {
      pair.inner = Index(7);
      pair.outer = Index(7);
      pair.power = Index(100);
    }

    Expect("TREE");
    chart.tree = Tree(chart);
    Expect("END");
    return chart;
  }

  std::string_view rest;
};

}  // namespace

std::vector<LocalChart> ParseLocalCharts(std::string_view contents) {
  Parser parser(contents);
  std::vector<LocalChart> charts;
  while (!parser.Done()) charts.push_back(parser.Chart());
  return charts;
}

std::vector<LocalChart> ReadLocalCharts(std::string_view filename) {
  std::optional<std::string> contents = Util::ReadFileOpt(filename);
  CHECK(contents.has_value()) << "Can't read " << filename;
  return ParseLocalCharts(contents.value());
}
