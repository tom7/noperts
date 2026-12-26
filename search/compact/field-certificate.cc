#include "field-certificate.h"

#include <cstdint>
#include <format>
#include <iterator>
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
#include "vec3.h"

namespace {
struct Writer {
  explicit Writer(const FieldCharts &charts) :
    charts(charts), degree(charts.field.Degree()) {}

  template<class... Args>
  void Append(std::format_string<Args...> format, Args &&...args) {
    std::format_to(std::back_inserter(out), format,
                   std::forward<Args>(args)...);
  }

  void Number(const BigRat &x) {
    Append(" {}", x.Numerator().ToString());
    if (x.Denominator() != 1) Append("/{}", x.Denominator().ToString());
  }

  void Element(const FieldNumber &x) {
    CHECK(x.size() <= degree) << "Not reduced.";
    for (int i = 0; i < degree; i++) {
      Number(i < x.size() ? x[i] : BigRat(0));
    }
  }

  void Constant(const FieldPoly &p) {
    const FieldPoly reduced = Reduce(charts.field, p);
    if (reduced.IsZero()) {
      Element({});
      return;
    }
    const auto &[e, x] = *reduced.terms.begin();
    CHECK(reduced.terms.size() == 1 && e == Exponents{}) << "Not a constant.";
    Element(x);
  }

  void Vector(const FieldPolyVec &v) {
    for (const FieldPoly &p : v) Constant(p);
  }

  void Polynomial(const FieldPoly &p) {
    const FieldPoly reduced = Reduce(charts.field, p);
    Append(" {}", reduced.terms.size());
    for (const auto &[e, x] : reduced.terms) {
      Element(x);
      for (int k : e) Append(" {}", k);
    }
    Append("\n");
  }

  void Header() {
    const Field &field = charts.field;
    Append("field {}", degree);
    Element(field.rule);
    Append("\ntheta {:.17g}\n", field.theta);
    for (const std::vector<BigRat> &corner : field.corners) {
      Append("corner");
      for (const BigRat &x : corner) Number(x);
      Append("\n");
    }
    bool first = true;
    for (const std::vector<FieldPolyVec> &solid : charts.AllVertices()) {
      if (!first) Append("solid\n");
      first = false;
      for (const FieldPolyVec &v : solid) {
        Append("vertex");
        Vector(v);
        Append("\n");
      }
    }
    for (const FieldPolyVec &v : charts.basis) {
      Append("basis");
      Vector(v);
      Append("\n");
    }
    Append("factors {} {} {}\n", charts.lean_form.view_factor,
           charts.lean_form.quaternion_factor,
           charts.lean_form.quaternion_has_view_scale ? 1 : 0);
  }

  void Tree(const FieldChart &chart, const FieldTree &tree) {
    switch (tree.kind) {
    case FieldTree::Kind::SPLIT:
      Append("split {}\n", tree.axis);
      for (const FieldTree &half : tree.halves) Tree(chart, half);
      break;

    case FieldTree::Kind::SKIP:
      Append("skip {}\n", chart.regions[tree.region].name);
      break;

    case FieldTree::Kind::OPEN:
      Append("open\n");
      break;

    case FieldTree::Kind::LEAF:
      Append("leaf {} {}\n", tree.witness.multipliers[0],
             tree.witness.multipliers[1]);
      for (const FieldContact &contact : tree.witness.contacts) {
        Append("contact {} {} {}  {} {} {}\n", contact.inner, contact.outer,
               contact.power, contact.c[0], contact.c[1], contact.c[2]);
      }
      break;
    }
  }

  void Chart(const FieldChart &chart) {
    Append("\nchart {}\n", chart.name);
    for (int i = 0; i < 3; i++) {
      Append("view {}", i);
      Polynomial(chart.view[i]);
    }
    Append("quaternion 0");
    Polynomial(chart.scalar);
    for (int i = 0; i < 3; i++) {
      Append("quaternion {}", i + 1);
      Polynomial(chart.rotation[i]);
    }
    if (chart.mirror.has_value()) {
      Append("mirror {}", chart.multiplier_variable);
      Vector(chart.mirror.value());
      Append("\n");
    }
    for (const FieldRegion &region : chart.regions) {
      for (const FieldPoly &p : region.inequalities) {
        Append("region {}", region.name);
        Polynomial(p);
      }
    }
    for (const FieldParameter &parameter : chart.parameters) {
      Append("parameter {} {}", parameter.of_view ? "view" : "quaternion",
             parameter.name);
      Polynomial(parameter.value);
    }
    Append("root");
    for (int i = 0; i < NUM_VARIABLES; i++) {
      Number(BigRat::FromDouble(chart.root.lo[i]));
      Number(BigRat::FromDouble(chart.root.hi[i]));
    }
    Append("\n");
    Tree(chart, chart.tree);
  }

  const FieldCharts &charts;
  const int degree;
  std::string out;
};

// Consumes the words, line by line.
struct Parser {
  explicit Parser(std::string_view contents) {
    for (const std::string &line : Util::SplitToLines(contents)) {
      const std::string normal =
        Util::NormalizeWhitespace(line.substr(0, line.find('#')));
      if (!normal.empty()) lines.push_back(Util::Tokenize(normal, ' '));
    }
  }

  bool AtEnd() const { return line == lines.size(); }

  bool NextIs(std::string_view keyword) const {
    return !AtEnd() && lines[line][0] == keyword;
  }

  // Begins a line.
  void Begin(std::string_view keyword) {
    CHECK(NextIs(keyword)) << "Expected " << keyword << ", not " <<
      (AtEnd() ? "the end" : Util::Join(lines[line], " "));
    word = 1;
  }

  void End() {
    CHECK(word == lines[line].size()) << "Too long: " <<
      Util::Join(lines[line], " ");
    line++;
  }

  const std::string &Word() {
    CHECK(word < lines[line].size()) << "Too short: " <<
      Util::Join(lines[line], " ");
    return lines[line][word++];
  }

  int64_t Int() {
    const std::string &text = Word();
    const std::optional<int64_t> value = Util::ParseInt64Opt(text);
    CHECK(value.has_value()) << "Not an integer: " << text;
    return value.value();
  }

  // In [0, limit).
  int Index(int limit) {
    const int64_t value = Int();
    CHECK(value >= 0 && value < limit) << value << " is out of range.";
    return (int)value;
  }

  double Double() {
    const std::string &text = Word();
    const std::optional<double> value = Util::ParseDoubleOpt(text);
    CHECK(value.has_value()) << "Not a number: " << text;
    return value.value();
  }

  BigRat Number() {
    const std::string &text = Word();
    CHECK(text.find_first_not_of("-/0123456789") == std::string::npos) <<
      "Not a number: " << text;
    return BigRat(text);
  }

  FieldNumber Element() {
    FieldNumber x;
    for (int i = 0; i < degree; i++) x.push_back(Number());
    return x;
  }

  // An element times the monomial.
  FieldPoly Term(const FieldNumber &x, const Exponents &e) {
    FieldPoly monomial(1);
    for (int i = 0; i < NUM_VARIABLES; i++) {
      for (int k = 0; k < e[i]; k++) {
        monomial = monomial * FieldPoly::Variable(i);
      }
    }
    FieldPoly sum, power(1);
    for (const BigRat &a : x) {
      sum = sum + FieldPoly(a) * power;
      power = power * FieldPoly::Theta();
    }
    return sum * monomial;
  }

  FieldPoly Constant() { return Term(Element(), Exponents{}); }

  FieldPolyVec Vector() {
    FieldPolyVec v;
    for (FieldPoly &p : v) p = Constant();
    return v;
  }

  FieldPoly Polynomial() {
    static constexpr int MAX_TERMS = 1000, MAX_EXPONENT = 11;
    FieldPoly sum;
    const int num_terms = Index(MAX_TERMS);
    for (int t = 0; t < num_terms; t++) {
      const FieldNumber x = Element();
      Exponents e = {};
      for (int &k : e) k = Index(MAX_EXPONENT + 1);
      sum = sum + Term(x, e);
    }
    return sum;
  }

  std::vector<FieldPolyVec> Vertices() {
    std::vector<FieldPolyVec> vertices;
    while (NextIs("vertex")) {
      Begin("vertex");
      vertices.push_back(Vector());
      End();
    }
    return vertices;
  }

  void Header() {
    Field &field = charts.field;
    static constexpr int MAX_DEGREE = 8;
    Begin("field");
    degree = Index(MAX_DEGREE + 1);
    field.rule = Element();
    End();
    Begin("theta");
    field.theta = Double();
    End();
    while (NextIs("corner")) {
      Begin("corner");
      field.corners.push_back(Element());
      End();
    }
    field.Check();
    charts.vertices = Vertices();
    while (NextIs("solid")) {
      Begin("solid");
      End();
      charts.more_vertices.push_back(Vertices());
      CHECK(charts.more_vertices.back().size() == charts.vertices.size()) <<
        "The solids have different numbers of vertices.";
    }
    for (FieldPolyVec &v : charts.basis) {
      Begin("basis");
      v = Vector();
      End();
    }
    static constexpr int MAX_FACTOR = 1000;
    Begin("factors");
    charts.lean_form.view_factor = Index(MAX_FACTOR + 1);
    charts.lean_form.quaternion_factor = Index(MAX_FACTOR + 1);
    charts.lean_form.quaternion_has_view_scale = Index(2) == 1;
    CHECK(charts.lean_form.view_factor > 0 &&
          charts.lean_form.quaternion_factor > 0);
    End();
  }

  FieldTree Tree(const FieldChart &chart) {
    FieldTree tree;
    if (NextIs("split")) {
      tree.kind = FieldTree::Kind::SPLIT;
      Begin("split");
      tree.axis = Index(NUM_VARIABLES);
      End();
      tree.halves.push_back(Tree(chart));
      tree.halves.push_back(Tree(chart));

    } else if (NextIs("skip")) {
      tree.kind = FieldTree::Kind::SKIP;
      Begin("skip");
      const std::string &name = Word();
      while (tree.region < chart.regions.size() &&
             chart.regions[tree.region].name != name) tree.region++;
      CHECK(tree.region < chart.regions.size()) << "No region " << name;
      End();

    } else {
      tree.kind = FieldTree::Kind::LEAF;
      Begin("leaf");
      for (int64_t &x : tree.witness.multipliers) x = Int();
      End();
      while (NextIs("contact")) {
        Begin("contact");
        FieldContact contact;
        contact.inner = Index((int)charts.vertices.size());
        contact.outer = Index((int)charts.vertices.size());
        contact.power = Index(MAX_FIELD_POWER + 1);
        for (int64_t &x : contact.c) x = Int();
        tree.witness.contacts.push_back(contact);
        End();
      }
    }
    return tree;
  }

  FieldChart Chart() {
    FieldChart chart;
    Begin("chart");
    chart.name = Word();
    End();
    for (int i = 0; i < 3; i++) {
      Begin("view");
      CHECK(Int() == i) << "view " << i;
      chart.view[i] = Polynomial();
      End();
    }
    for (int i = 0; i < 4; i++) {
      Begin("quaternion");
      CHECK(Int() == i) << "quaternion " << i;
      (i == 0 ? chart.scalar : chart.rotation[i - 1]) = Polynomial();
      End();
    }
    if (NextIs("mirror")) {
      Begin("mirror");
      chart.multiplier_variable = Index(NUM_VARIABLES);
      chart.mirror = Vector();
      End();
    }
    while (NextIs("region")) {
      Begin("region");
      const std::string &name = Word();
      if (chart.regions.empty() || chart.regions.back().name != name) {
        chart.regions.push_back(FieldRegion{.name = name});
      }
      chart.regions.back().inequalities.push_back(Polynomial());
      End();
    }
    while (NextIs("parameter")) {
      Begin("parameter");
      const std::string &group = Word();
      CHECK(group == "view" || group == "quaternion") << group;
      FieldParameter parameter = {.of_view = group == "view"};
      parameter.name = Word();
      parameter.value = Polynomial();
      chart.parameters.push_back(parameter);
      End();
    }
    Begin("root");
    for (int i = 0; i < NUM_VARIABLES; i++) {
      const BigRat lo = Number(), hi = Number();
      chart.root.lo[i] = lo.ToDouble();
      chart.root.hi[i] = hi.ToDouble();
      CHECK(BigRat::FromDouble(chart.root.lo[i]) == lo &&
            BigRat::FromDouble(chart.root.hi[i]) == hi && lo < hi) <<
        "Bad root box.";
    }
    CHECK(chart.root.lo[0] >= 0.0) << "x0 is negative.";
    End();
    chart.tree = Tree(chart);
    return chart;
  }

  FieldCharts charts;
  int degree = 0;
  std::vector<std::vector<std::string>> lines;
  size_t line = 0, word = 0;
};
}  // namespace

std::string FieldCertificateToString(const FieldCharts &charts) {
  Writer writer(charts);
  writer.Header();
  for (const FieldChart &chart : charts.charts) writer.Chart(chart);
  return writer.out;
}

FieldCharts ParseFieldCertificate(std::string_view contents) {
  Parser parser(contents);
  parser.Header();
  while (!parser.AtEnd()) parser.charts.charts.push_back(parser.Chart());
  return parser.charts;
}

FieldCharts ReadFieldCertificate(const std::string &filename) {
  std::optional<std::string> contents = Util::ReadFileOpt(filename);
  CHECK(contents.has_value()) << "Can't read " << filename;
  return ParseFieldCertificate(contents.value());
}
