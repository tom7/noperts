#include "field-spec.h"

#include <cctype>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "chart-poly.h"
#include "field-chart.h"
#include "field-poly.h"
#include "util.h"

namespace {
using Names = std::map<std::string, std::string, std::less<>>;

// Evaluates an expression, by recursive descent. Names are looked up in the
// text, so an error can be a cycle.
class Evaluator {
 public:
  explicit Evaluator(const Names &names) : names(names) {}

  FieldPoly Evaluate(std::string_view expression) {
    static constexpr int MAX_DEPTH = 50;
    CHECK(++depth < MAX_DEPTH) << "A name is defined by itself.";
    const std::string_view outer = std::exchange(rest, expression);
    const FieldPoly value = Sum();
    CHECK(Next() == '\0') << "Unexpected `" << rest << "` in " << expression;
    rest = outer;
    depth--;
    return value;
  }

 private:
  // The next character that isn't a space; 0 at the end.
  char Next() {
    while (!rest.empty() && rest[0] == ' ') rest.remove_prefix(1);
    return rest.empty() ? '\0' : rest[0];
  }

  bool Consume(char c) {
    if (Next() != c) return false;
    rest.remove_prefix(1);
    return true;
  }

  // The characters at the beginning for which the function is true.
  template<class F>
  std::string_view ConsumeWhile(F function) {
    size_t length = 0;
    while (length < rest.size() && function(rest[length])) length++;
    const std::string_view word = rest.substr(0, length);
    rest.remove_prefix(length);
    return word;
  }

  FieldPoly Sum() {
    FieldPoly sum = Consume('-') ? FieldPoly() - Product() : Product();
    for (;;) {
      if (Consume('+')) {
        sum = sum + Product();
      } else if (Consume('-')) {
        sum = sum - Product();
      } else {
        return sum;
      }
    }
  }

  FieldPoly Product() {
    FieldPoly product = Power();
    for (;;) {
      if (Consume('*')) {
        product = product * Power();
      } else if (Consume('/')) {
        product = DivideByMonomial(product, Power());
      } else {
        return product;
      }
    }
  }

  FieldPoly Power() {
    const FieldPoly base = Atom();
    if (!Consume('^')) return base;
    Next();
    const std::string_view digits = Digits();
    CHECK(digits.size() == 1) << "Bad exponent.";
    FieldPoly power(1);
    for (int i = 0; i < digits[0] - '0'; i++) power = power * base;
    return power;
  }

  std::string_view Digits() {
    return ConsumeWhile([](char c) { return c >= '0' && c <= '9'; });
  }

  FieldPoly Atom() {
    if (Consume('(')) {
      const FieldPoly value = Sum();
      CHECK(Consume(')')) << "Expected ) before `" << rest << "`";
      return value;
    }
    const std::string_view digits = Digits();
    if (!digits.empty()) return FieldPoly(BigRat(digits));

    const std::string_view word = ConsumeWhile([](char c) {
        return std::isalnum((unsigned char)c) || c == '_';
      });
    CHECK(!word.empty()) << "Expected a value before `" << rest << "`";
    if (word == "theta") return FieldPoly::Theta();
    if (word.size() == 2 && word[0] == 'x' && word[1] >= '0' &&
        word[1] < '0' + NUM_VARIABLES) {
      return FieldPoly::Variable(word[1] - '0');
    }
    const auto it = names.find(word);
    CHECK(it != names.end()) << "Unknown name " << word;
    return Evaluate(it->second);
  }

  const Names &names;
  std::string_view rest;
  int depth = 0;
};

struct Region {
  std::string name;
  std::vector<std::string> inequalities;
};

struct ChartText {
  std::string name;
  Names names;
  std::string root, size;
  std::vector<Region> regions;
};
}  // namespace

static std::string Trim(std::string_view text) {
  return Util::NormalizeWhitespace(std::string(text));
}

static std::vector<std::string> SplitList(std::string_view text) {
  std::vector<std::string> items;
  for (const std::string &item : Util::Split(text, ',')) {
    items.push_back(Trim(item));
  }
  return items;
}

// The parts of `A: B`.
static std::pair<std::string, std::string> SplitLabel(std::string_view text) {
  const size_t colon = text.find(':');
  CHECK(colon != std::string_view::npos) << "Expected a colon: " << text;
  return {Trim(text.substr(0, colon)), Trim(text.substr(colon + 1))};
}

static int SmallInt(std::string_view text) {
  const std::optional<int64_t> value = Util::ParseInt64Opt(text);
  CHECK(value.has_value() && value.value() >= 0 && value.value() < 100) <<
    "Bad integer: " << text;
  return (int)value.value();
}

static std::vector<FieldPoly> EvaluateList(
    const Names &names, const std::vector<std::string> &list) {
  Evaluator evaluator(names);
  std::vector<FieldPoly> values;
  for (const std::string &expression : list) {
    values.push_back(evaluator.Evaluate(expression));
  }
  return values;
}

static FieldPolyVec EvaluateVector(const Names &names,
                                   const std::vector<std::string> &list) {
  CHECK(list.size() == 3) << "Expected a vector: " << Util::Join(list, ", ");
  const std::vector<FieldPoly> values = EvaluateList(names, list);
  return {values[0], values[1], values[2]};
}

static BigRat Rational(std::string_view expression) {
  const Names none;
  const FieldPoly value = Evaluator(none).Evaluate(expression);
  CHECK(value.IsRational()) << "Not a rational number: " << expression;
  return value.IsZero() ? BigRat(0) : value.terms.begin()->second[0];
}

static ChartBox ParseBox(std::string_view text) {
  const std::vector<std::string> sides = SplitList(text);
  CHECK(sides.size() == NUM_VARIABLES) << "A box has five sides: " << text;
  ChartBox box;
  for (int i = 0; i < NUM_VARIABLES; i++) {
    const std::vector<std::string> ends = Util::Tokenize(sides[i], ' ');
    CHECK(ends.size() == 2) << "Expected two numbers: " << sides[i];
    const BigRat lo = Rational(ends[0]), hi = Rational(ends[1]);
    box.lo[i] = lo.ToDouble();
    box.hi[i] = hi.ToDouble();
    CHECK(BigRat::FromDouble(box.lo[i]) == lo &&
          BigRat::FromDouble(box.hi[i]) == hi && lo < hi) <<
      "Not a dyadic interval: " << sides[i];
  }
  CHECK(box.lo[0] >= 0.0) << "x0 is negative.";
  return box;
}

namespace {
struct SpecParser {
  // A line that begins with a keyword.
  void Line(const std::string &key, const std::string &value) {
    if (key == "chart") {
      charts.push_back(ChartText{.name = value});

    } else if (key == "region") {
      const auto &[name, list] = SplitLabel(value);
      const Region region = {name, SplitList(list)};
      (charts.empty() ? regions : charts.back().regions).push_back(region);

    } else if (!charts.empty()) {
      ChartText &chart = charts.back();
      if (key == "root") {
        chart.root = value;
      } else if (key == "size") {
        chart.size = value;
      } else if (key == "use") {
        bool found = false;
        for (const Region &region : regions) {
          if (region.name != value) continue;
          chart.regions.push_back(region);
          found = true;
        }
        CHECK(found) << "Unknown region " << value;
      } else {
        LOG(FATAL) << "Unknown line in a chart: " << key;
      }

    } else if (key == "field") {
      const auto &[degree, rule] = SplitLabel(value);
      const FieldPoly sum = EvaluateList({}, {rule})[0];
      result.field.rule.resize(SmallInt(degree));
      for (const auto &[e, x] : sum.terms) {
        CHECK(e == Exponents{} && x.size() <= result.field.Degree()) << value;
        for (size_t i = 0; i < x.size(); i++) result.field.rule[i] = x[i];
      }

    } else if (key == "theta") {
      const std::optional<double> theta = Util::ParseDoubleOpt(value);
      CHECK(theta.has_value()) << "Not a number: " << value;
      result.field.theta = theta.value();

    } else if (key == "corner") {
      std::vector<BigRat> corner;
      for (const std::string &x : SplitList(value)) {
        corner.push_back(Rational(x));
      }
      result.field.corners.push_back(corner);

    } else if (key == "vertex") {
      vertices.push_back(SplitList(value));

    } else if (key == "numbers") {
      CHECK(numbers.empty()) << "Two lines `numbers`.";
      numbers = SplitList(value);

    } else if (key == "values") {
      const std::vector<std::string> items = SplitList(value);
      CHECK(!numbers.empty() && items.size() == numbers.size()) <<
        "Expected " << numbers.size() << " values: " << value;
      Names &solid = values.emplace_back();
      for (size_t i = 0; i < items.size(); i++) {
        CHECK(solid.try_emplace(numbers[i], items[i]).second) <<
          numbers[i] << " is there twice.";
      }

    } else if (key == "basis") {
      CHECK(num_basis < 3) << "Too many lines `basis`.";
      result.basis[num_basis++] = EvaluateVector({}, SplitList(value));

    } else if (key == "view") {
      view = SplitList(value);

    } else if (key == "quaternion") {
      quaternion = SplitList(value);

    } else if (key == "mirror") {
      const auto &[variable, vector] = SplitLabel(value);
      multiplier_variable = SmallInt(variable);
      CHECK(multiplier_variable < NUM_VARIABLES);
      mirror = EvaluateVector({}, SplitList(vector));

    } else if (key == "view_factor") {
      result.lean_form.view_factor = SmallInt(value);

    } else if (key == "quaternion_factor") {
      const std::vector<std::string> words = Util::Tokenize(value, ' ');
      CHECK(words.size() == 1 || (words.size() == 2 && words[1] == "view")) <<
        "Bad factor: " << value;
      result.lean_form.quaternion_factor = SmallInt(words[0]);
      result.lean_form.quaternion_has_view_scale = words.size() == 2;

    } else if (key == "parameters") {
      const std::vector<std::string> groups = Util::Split(value, ';');
      CHECK(groups.size() == 2) << "Expected two groups of names.";
      view_parameters = SplitList(groups[0]);
      rotation_parameters = SplitList(groups[1]);

    } else {
      LOG(FATAL) << "Unknown line: " << key;
    }
  }

  // The vertices, for each line `values`.
  void SetVertices() {
    CHECK(numbers.empty() || !values.empty()) << "No values for the numbers.";
    if (values.empty()) values.emplace_back();
    for (size_t i = 0; i < values.size(); i++) {
      std::vector<FieldPolyVec> &solid =
        i == 0 ? result.vertices : result.more_vertices.emplace_back();
      for (const std::vector<std::string> &vertex : vertices) {
        solid.push_back(EvaluateVector(values[i], vertex));
      }
    }
  }

  FieldChart Chart(const ChartText &text) const {
    Names all = text.names;
    all.insert(names.begin(), names.end());

    FieldChart chart = {.name = text.name};
    chart.view = EvaluateVector(all, view);
    CHECK(quaternion.size() == 4) << "Expected a quaternion.";
    const std::vector<FieldPoly> q = EvaluateList(all, quaternion);
    chart.scalar = q[0];
    chart.rotation = {q[1], q[2], q[3]};
    chart.mirror = mirror;
    chart.multiplier_variable = multiplier_variable;
    for (const std::string &name : view_parameters) {
      chart.parameters.push_back(FieldParameter{
          true, name, EvaluateList(all, {name})[0]});
    }
    for (const std::string &name : rotation_parameters) {
      chart.parameters.push_back(FieldParameter{
          false, name, EvaluateList(all, {name})[0]});
    }
    all["v0"] = ParameterScale(chart.parameters, true).ToString();
    all["r0"] = ParameterScale(chart.parameters, false).ToString();
    for (const Region &region : text.regions) {
      chart.regions.push_back(FieldRegion{
          region.name, EvaluateList(all, region.inequalities)});
    }
    CHECK(!text.root.empty() && !text.size.empty()) << text.name <<
      " needs lines `root` and `size`.";
    chart.root = ParseBox(text.root);
    chart.size = EvaluateList(all, {text.size})[0];
    return chart;
  }

  FieldCharts result;
  std::vector<std::vector<std::string>> vertices;
  std::vector<std::string> numbers;
  std::vector<Names> values;
  int num_basis = 0;
  Names names;
  std::vector<std::string> view, quaternion;
  std::optional<FieldPolyVec> mirror;
  int multiplier_variable = 2;
  std::vector<std::string> view_parameters, rotation_parameters;
  std::vector<Region> regions;
  std::vector<ChartText> charts;
};
}  // namespace

FieldCharts ParseFieldSpec(std::string_view contents) {
  SpecParser parser;
  std::string text;
  for (const std::string &line : Util::SplitToLines(contents)) {
    if (!text.ends_with(',')) text.clear();
    text += Trim(line.substr(0, line.find('#')));
    if (text.empty() || text.ends_with(',')) continue;
    const size_t equals = text.find('=');
    if (equals != std::string::npos) {
      Names &names =
        parser.charts.empty() ? parser.names : parser.charts.back().names;
      const std::string name = Trim(text.substr(0, equals));
      CHECK(!names.contains(name)) << name << " is defined twice.";
      names[name] = text.substr(equals + 1);
      continue;
    }
    const size_t space = text.find(' ');
    CHECK(space != std::string::npos) << "No value: " << text;
    parser.Line(text.substr(0, space), Trim(text.substr(space + 1)));
  }
  parser.result.field.Check();
  CHECK(parser.num_basis == 3) << "Expected three lines `basis`.";
  parser.SetVertices();
  for (const ChartText &text : parser.charts) {
    parser.result.charts.push_back(parser.Chart(text));
  }
  return parser.result;
}

static std::string ReadWithIncludes(const std::string &filename) {
  static constexpr std::string_view INCLUDE = "include ";
  const std::optional<std::string> contents = Util::ReadFileOpt(filename);
  CHECK(contents.has_value()) << "Can't read " << filename;
  std::string text;
  for (const std::string &line : Util::SplitToLines(contents.value())) {
    if (line.starts_with(INCLUDE)) {
      const std::string name = Trim(line.substr(INCLUDE.size()));
      const std::string path =
        Util::DirPlus(std::string(Util::PathOf(filename)), name);
      CHECK(path != filename) << filename << " includes itself.";
      text += ReadWithIncludes(path);
    } else {
      text += line + "\n";
    }
  }
  return text;
}

FieldCharts ReadFieldSpec(const std::string &filename) {
  return ParseFieldSpec(ReadWithIncludes(filename));
}
