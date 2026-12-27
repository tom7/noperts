// Writes a core as a Lean file, for the checker in
// proof/Minimality/SignCore/Check.lean.
//
// Usage: write.exe core file.lean
//
// The search says for each lemma from which constraints it follows. The checker
// wants to know the steps: which constraint tells what about which atom. They
// are found here, without the ones that aren't needed.

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <format>
#include <fstream>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "algebra.h"
#include "base/logging.h"
#include "base/print.h"
#include "bignum/big.h"
#include "menu.h"
#include "signs.h"
#include "solid-type.h"
#include "util.h"

// The number 1 is an atom, too.
static constexpr int ONE = -1;

// The checker's numbers for the basis vectors.
static int BasisCode(int v) {
  if (v >= NORMAL) return 64 + v - NORMAL;
  const auto &[a, b] = EdgeEnds(v);
  return 8 * a + b;
}

static uint32_t AtomCode(const AtomKey &key) {
  static constexpr int USED[3] = {2, 3, 4};
  uint32_t code = key.kind;
  for (int i = 0; i < 4; i++)
    code = code * 128 + (i < USED[key.kind] ? BasisCode(key.v[i]) : 0);
  return code;
}
static constexpr uint32_t ONE_CODE = 3u << 28;

// A number with digits in several bases, the first one lowest.
struct Packer {
  BigInt value{0};
  BigInt unit{1};
  void Digit(int base, int d) {
    CHECK(d >= 0 && d < base) << d << " in base " << base;
    value = BigInt::Plus(value, BigInt::Times(unit, BigInt(d)));
    unit = BigInt::Times(unit, BigInt(base));
  }
  std::string Hex() const { return "0x" + value.ToString(16); }
};

struct Literal {
  int atom = 0;
  int signs = 0;
};

struct Step {
  int constraint = 0;
  // For a clause: the atom that is left.
  int atom = 0;
  // For a relation: the term, which of its two atoms, and the signs that this
  // atom doesn't have; all of them for a contradiction.
  int signs = 0;
  int side = 0;
  int term = 0;
};

// A term as the checker has it: a sign and the numbers of two atoms.
struct CheckerTerm {
  int sign = 0;
  std::array<int, 2> atoms = {0, 0};
};

struct Entry {
  // The exceptions come first, and aren't in the list of numbers.
  enum Kind { RELATION, LEAF, LEMMA, EXCEPTION };
  Kind kind = RELATION;
  Relation relation;
  std::vector<CheckerTerm> terms;
  View view;
  int turn = 0;
  int tilt = 0;
  // The first vertex of the side, or -1 if the leaf is a plain one.
  int split_edge = -1;
  int split_corner = -1;
  std::vector<Literal> clause;
  std::vector<Step> steps;
};

using State = std::vector<uint8_t>;

struct Writer {
  explicit Writer(const std::string &filename) : type(Read(filename)),
                                                 algebra(type) {
    std::ifstream file(filename);
    std::string word;
    int number, flip;
    file >> word >> number >> flip;
    while (file >> word) lines.push_back(ReadLine(word, &file));
  }

  // What a line of the core file says.
  struct Line {
    char kind = 0;
    Relation relation;
    View view;
    int turn = 0, tilt = 0, split_edge = -1, split_corner = -1;
    std::vector<std::pair<AtomKey, int>> clause;
    std::vector<int> antecedents;
  };

  static SolidType Read(const std::string &filename) {
    std::ifstream file(filename);
    std::string word;
    int number, flip;
    CHECK(file >> word >> number >> flip && word == "type") << filename;
    return GetSolidType(number, flip);
  }

  static Line ReadLine(const std::string &word, std::ifstream *file) {
    Line line{.kind = word[0]};
    if (line.kind == 'r') {
      Relation &r = line.relation;
      int schema, kind;
      *file >> schema >> kind >> r.f.v[0] >> r.f.v[1] >> r.v[0] >> r.v[1] >>
        r.v[2] >> r.v[3];
      r.schema = (Relation::Schema)schema;
      r.f.kind = (Functional::Kind)kind;
      return line;
    }
    if (line.kind == 'l') {
      *file >> line.view.a >> line.view.b >> line.view.face >> line.turn >>
        line.tilt >> line.split_edge >> line.split_corner;
    }
    int size;
    *file >> size;
    while (size--) {
      AtomKey key;
      int kind, signs;
      *file >> kind >> key.v[0] >> key.v[1] >> key.v[2] >> key.v[3] >> signs;
      key.kind = (AtomKey::Kind)kind;
      line.clause.emplace_back(key, signs);
    }
    if (line.kind == 'x') {
      *file >> size;
      while (size--) {
        int a;
        *file >> a;
        line.antecedents.push_back(a);
      }
    }
    return line;
  }

  void Convert() {
    // The atoms that occur.
    std::set<int> used;
    std::vector<std::vector<Algebra::Product>> products(lines.size());
    for (int i = 0; i < (int)lines.size(); i++) {
      if (lines[i].kind == 'r') {
        products[i] = algebra.Products(lines[i].relation);
        for (const auto &[sign, x, y] : products[i])
          if (x.sign != 0 && y.sign != 0)
            for (const Quantity &q : {x, y})
              if (q.atom >= 0) used.insert(q.atom);
      } else {
        for (const auto &[key, signs] : lines[i].clause)
          used.insert(algebra.AtomIndex(key));
      }
    }
    codes = {ONE_CODE};
    for (int a : used) codes.push_back(AtomCode(algebra.atoms[a]));
    std::sort(codes.rbegin(), codes.rend());
    CHECK(codes.size() < 4096);
    std::map<uint32_t, int> index;
    for (int i = 0; i < (int)codes.size(); i++) index[codes[i]] = i;
    CHECK(index.size() == codes.size());
    CHECK(codes[0] == ONE_CODE);
    auto Atom = [&](int a) {
        return a == ONE ? 0 : index.at(AtomCode(algebra.atoms[a]));
      };

    // What the checker knows from the start.
    start.assign(codes.size(), 0);
    start[0] = NEG | ZERO;
    for (int a : used) {
      const AtomKey &key = algebra.atoms[a];
      if (key.kind == AtomKey::WEDGE && key.v[0] == key.v[2] &&
          key.v[1] == key.v[3]) start[Atom(a)] = NEG;
    }

    std::vector<int> number(lines.size(), -1);
    // Clauses with one literal say that a square isn't negative, which the
    // checker knows.
    for (int i = 0; i < (int)lines.size(); i++) {
      if (lines[i].kind != 'c' || lines[i].clause.size() == 1) continue;
      Entry e{.kind = Entry::EXCEPTION};
      for (const auto &[key, signs] : lines[i].clause)
        e.clause.push_back({Atom(algebra.AtomIndex(key)), signs});
      number[i] = entries.size();
      entries.push_back(e);
    }

    for (int i = 0; i < (int)lines.size(); i++) {
      const Line &line = lines[i];
      if (line.kind == 'c') continue;
      Entry e;
      for (const auto &[key, signs] : line.clause)
        e.clause.push_back({Atom(algebra.AtomIndex(key)), signs});
      switch (line.kind) {
      case 'r':
        e.kind = Entry::RELATION;
        e.relation = line.relation;
        for (const auto &[sign, x, y] : products[i]) {
          CheckerTerm t;
          t.sign = sign * x.sign * y.sign;
          if (t.sign != 0) t.atoms = {Atom(x.atom), Atom(y.atom)};
          e.terms.push_back(t);
        }
        break;
      case 'l':
        e.kind = Entry::LEAF;
        e.view = line.view;
        e.turn = line.turn;
        e.tilt = line.tilt;
        e.split_edge = line.split_edge;
        e.split_corner = line.split_corner;
        break;
      case 'x': {
        e.kind = Entry::LEMMA;
        std::vector<int> antecedents;
        for (int a : line.antecedents)
          if (number[a] >= 0) antecedents.push_back(number[a]);
        e.steps = FindSteps(e.clause, antecedents);
        break;
      }
      default: LOG(FATAL) << "Bad line";
      }
      number[i] = entries.size();
      entries.push_back(e);
    }
    CHECK(entries.back().clause.empty() &&
          entries.back().kind == Entry::LEMMA);
  }

  static int Excluded(const State &s, const CheckerTerm &t) {
    if (t.sign == 0) return NEG | POS;
    return Scale(t.sign, ExcludedProduct(s[t.atoms[0]], s[t.atoms[1]]));
  }

  static bool Violated(const State &s, const std::vector<CheckerTerm> &terms) {
    int all = ALL_SIGNS, some = 0;
    for (const CheckerTerm &t : terms) {
      const int e = Excluded(s, t);
      all &= e;
      some |= e;
    }
    return (all & (NEG | POS)) && (some & ZERO);
  }

  // Makes a step. Returns nothing if the checker rejects it, and otherwise
  // whether it is a contradiction.
  std::optional<bool> Apply(const Step &step, State *s) const {
    const Entry &e = entries[step.constraint];
    if (e.kind == Entry::RELATION) {
      const int atom = e.terms[step.term].atoms[step.side];
      const uint8_t before = (*s)[atom];
      (*s)[atom] = before | (ALL_SIGNS & ~step.signs);
      if (!Violated(*s, e.terms)) return std::nullopt;
      (*s)[atom] = before | step.signs;
      return step.signs == ALL_SIGNS;
    }
    const Literal *open = nullptr;
    int count = 0;
    for (const Literal &l : e.clause) {
      if ((l.signs & ~(*s)[l.atom]) == 0) continue;
      count++;
      open = &l;
    }
    if (count == 0) return true;
    if (count > 1) return std::nullopt;
    (*s)[open->atom] |= ALL_SIGNS & ~open->signs;
    return false;
  }

  bool Valid(State s, const std::vector<Step> &steps) const {
    for (const Step &step : steps) {
      const std::optional<bool> result = Apply(step, &s);
      if (!result.has_value()) return false;
      if (*result) return true;
    }
    return false;
  }

  // The steps from the negation of the clause to a contradiction.
  std::vector<Step> FindSteps(const std::vector<Literal> &clause,
                              const std::vector<int> &antecedents) const {
    State first = start;
    for (const Literal &l : clause) first[l.atom] |= l.signs;
    State s = first;
    std::vector<Step> steps;
    auto Run = [&]() {
        for (bool progress = true; progress; ) {
          progress = false;
          for (int i = (int)antecedents.size() - 1; i >= 0; i--) {
            const int c = antecedents[i];
            const Entry &e = entries[c];
            if (e.kind != Entry::RELATION) {
              State next = s;
              const Step step = {.constraint = c};
              const std::optional<bool> result = Apply(step, &next);
              if (!result.has_value()) continue;
              if (*result) { steps.push_back(step); return true; }
              if (next == s) continue;
              steps.push_back(step);
              s = next;
              progress = true;
              continue;
            }
            for (int t = 0; t < (int)e.terms.size(); t++) {
              for (int side = 0; side < 2; side++) {
                if (e.terms[t].sign == 0) continue;
                for (int signs : {7, 6, 5, 3, 4, 2, 1}) {
                  const Step step = {.constraint = c, .signs = signs,
                    .side = side, .term = t};
                  State next = s;
                  const std::optional<bool> result = Apply(step, &next);
                  if (!result.has_value()) continue;
                  if (*result) { steps.push_back(step); return true; }
                  if (next == s) continue;
                  steps.push_back(step);
                  s = next;
                  progress = true;
                }
              }
            }
          }
        }
        return false;
      };
    CHECK(Run()) << "A lemma with " << clause.size() << " literals and " <<
      antecedents.size() << " antecedents doesn't follow";
    // Leave out what isn't needed, from the end.
    for (int i = (int)steps.size() - 1; i >= 0; i--) {
      std::vector<Step> without = steps;
      without.erase(without.begin() + i);
      if (Valid(first, without)) steps = without;
    }
    s = first;
    for (Step &step : steps) {
      const Entry &e = entries[step.constraint];
      if (e.kind != Entry::RELATION)
        for (const Literal &l : e.clause)
          if (l.signs & ~s[l.atom]) step.atom = l.atom;
      Apply(step, &s);
    }
    return steps;
  }

  // Numbers for the checker.

  static void PackFunctional(const Functional &f, Packer *p) {
    p->Digit(128, (int)f.kind);
    p->Digit(128, BasisCode(f.v[0]));
    p->Digit(128, f.kind == Functional::DOT ? 0 : BasisCode(f.v[1]));
  }

  static void PackClause(const std::vector<Literal> &clause, Packer *p) {
    for (const Literal &l : clause) {
      p->Digit(8, l.signs);
      p->Digit(4096, l.atom);
    }
  }

  static int SignCode(int s) { return s == -1 ? 2 : s; }

  std::string Pack(const Entry &e) const {
    Packer p;
    p.Digit(4, (int)e.kind);
    switch (e.kind) {
    case Entry::RELATION: {
      const Relation &r = e.relation;
      p.Digit(4, (int)r.schema);
      PackFunctional(r.f, &p);
      const int n = r.schema == Relation::CRAMER ? 4 : 3;
      for (int i = 0; i < n; i++) {
        p.Digit(128, r.schema == Relation::TRIANGLE ? r.v[i] :
                BasisCode(r.v[i]));
      }
      break;
    }
    case Entry::LEAF: {
      PackFunctional(e.view.Along(), &p);
      PackFunctional(e.view.Turned(), &p);
      p.Digit(4, SignCode(e.turn));
      p.Digit(4, SignCode(e.tilt));
      p.Digit(16, e.view.face);
      const auto &[outline, split] = Outline(e);
      p.Digit(4, SignCode(split.sign));
      p.Digit(8, split.side);
      p.Digit(8, split.corner);
      p.Digit(8, outline.size());
      for (int v : outline) p.Digit(8, v);
      p.Digit(256, e.clause.size());
      PackClause(e.clause, &p);
      break;
    }
    case Entry::LEMMA:
      p.Digit(256, e.clause.size());
      p.Digit(4096, e.steps.size());
      PackClause(e.clause, &p);
      for (const Step &s : e.steps) {
        p.Digit(16384, s.constraint);
        if (entries[s.constraint].kind != Entry::RELATION) {
          p.Digit(4096, s.atom);
          continue;
        }
        p.Digit(8, s.signs);
        p.Digit(2, s.side);
        p.Digit(4, s.term);
      }
      break;
    case Entry::EXCEPTION:
      LOG(FATAL) << "Exceptions aren't in the list.";
    }
    return p.Hex();
  }

  // A split leaf: the numbers of the first vertex of the side and of the corner
  // along the outline, and the sign of height times slope.
  struct Split {
    int sign = 0;
    int side = 0;
    int corner = 0;
  };

  // The clause of a leaf determines which faces are in front.
  std::pair<std::vector<int>, Split> Outline(const Entry &e) const {
    std::map<uint32_t, int> excluded = {{ONE_CODE, NEG | ZERO}};
    for (const Literal &l : e.clause) excluded[codes[l.atom]] |= l.signs;
    Algebra g(type);
    auto Excluded = [&](int sign, const Quantity &q) {
        if (sign * q.sign == 0) return NEG | POS;
        const uint32_t code = q.atom < 0 ? ONE_CODE : AtomCode(g.atoms[q.atom]);
        const auto it = excluded.find(code);
        return it == excluded.end() ? 0 : Scale(sign * q.sign, it->second);
      };
    // The sign of the first number that isn't zero.
    auto FirstSign = [](const std::vector<int> &all) {
        int common = NEG | POS;
        for (int x : all) {
          common &= x;
          if (common == 0) break;
          if (x & ZERO) return (common & NEG) ? 1 : -1;
        }
        return 0;
      };
    const Functional along = e.view.Along();
    const Functional turned = e.view.Turned();
    uint32_t front = 0;
    for (int t = 0; t < type.NumFaces(); t++) {
      const int n = NORMAL + t;
      const int sign = FirstSign(
          {Excluded(1, g.Apply(along, n)),
           Excluded(e.turn, g.Apply(turned, n)),
           Excluded(e.tilt, g.Dot(NORMAL + e.view.face, n))});
      CHECK(sign != 0);
      if (sign > 0) front |= 1u << t;
    }
    const std::vector<int> outline = type.Silhouette(front);
    if (e.split_edge < 0) return {outline, {}};

    Split split;
    const int n = outline.size();
    for (int i = 0; i < n; i++) {
      if (outline[i] == e.split_edge) split.side = i;
      if (outline[i] == e.split_corner) split.corner = i;
    }
    auto Edge = [&](int i, int j) {
        return EdgeIndex(outline[i % n], outline[j % n]);
      };
    // One of the products is enough here.
    int i = split.side + 1;
    if (i % n == split.corner) i++;
    const auto &[h, hs] = Edge(i, split.corner);
    const auto &[r, rs] = Edge(i + 1, i);
    const auto &[a, as] = Edge(split.side + 1, split.side);
    const int height = hs * FirstSign(
        {Excluded(1, g.Apply(along, h)), Excluded(e.turn, g.Apply(turned, h))});
    const Quantity rise = along.kind == Functional::DOT ?
      g.Det(r, a, along.v[0]) : g.Wedge(r, a, along.v[0], along.v[1]);
    const int slope = rs * as * FirstSign({Excluded(1, rise)});
    split.sign = height * slope;
    CHECK(split.sign != 0);
    return {outline, split};
  }

  // The names of the basis vectors in Lean: the digits in base 8 are the two
  // vertices of an edge.
  static std::string BasisName(int v) {
    return std::format("0o{:02o}", BasisCode(v));
  }

  // The exceptions as conditions on numbers of the solid.
  std::string Exceptions() const {
    std::map<uint32_t, AtomKey> keys;
    for (const AtomKey &key : algebra.atoms) keys[AtomCode(key)] = key;
    std::string out;
    for (const Entry &e : entries) {
      if (e.kind != Entry::EXCEPTION) continue;
      if (!out.empty()) out += ",\n   ";
      out += "[";
      // The order in the core comes from the search. The hand proofs need one
      // that doesn't change.
      std::map<std::pair<int, std::array<int, 4>>, int> condition;
      for (const Literal &l : e.clause) {
        const AtomKey &key = keys.at(codes[l.atom]);
        condition[{(int)key.kind, key.v}] = l.signs;
      }
      const char *separator = "";
      for (const auto &[key, signs] : condition) {
        const auto &[kind, v] = key;
        static constexpr const char *NAMES[3] = {".dot", ".det", ".wedge"};
        out += std::format("{}({}", separator, NAMES[kind]);
        for (int i = 0; i < kind + 2; i++) out += " " + BasisName(v[i]);
        out += std::format(", 0b{:03b})", signs);
        separator = ", ";
      }
      out += "]";
    }
    return out;
  }

  // Which triangles determine the orientation of which others.
  std::string Orientation() const {
    using Triangle = std::pair<int, int>;
    std::vector<Triangle> queue;
    std::set<Triangle> done;
    auto Visit = [&](int t, int mask) {
        if (done.insert({t, mask}).second) {
          queue.push_back({t, mask});
          return true;
        }
        return false;
      };
    const std::vector<int> &c = type.cycles[0];
    Visit(0, (1 << c[0]) | (1 << c[1]) | (1 << c[2]));
    std::string out;
    for (int i = 0; i < (int)queue.size(); i++) {
      const auto [t, mask] = queue[i];
      for (int c = 0; c < 7; c++) {
        if (!((mask >> c) & 1)) continue;
        const int side = mask & ~(1 << c);
        const int a = std::countr_zero((unsigned)side);
        const int b = std::countr_zero((unsigned)(side & (side - 1)));
        for (int s = 0; s < type.NumFaces(); s++) {
          if ((type.masks[s] & side) != side || type.Contains(s, c)) continue;
          for (int d = 0; d < 7; d++) {
            if (d == a || d == b || type.Contains(t, d) ||
                !type.Contains(s, d)) continue;
            if (Visit(s, side | (1 << d))) {
              if (!out.empty()) out += ", ";
              out += std::format("⟨{}, {}, {}, {}, {}, {}⟩", t, a, b, c, s, d);
            }
          }
        }
      }
    }
    return out;
  }

  // What the core consists of, with the number of leaves for each direction.
  std::string Summary() const {
    std::array<int, 4> counts = {0, 0, 0, 0};
    std::map<std::pair<int, int>, int> views;
    for (const Entry &e : entries) {
      counts[e.kind]++;
      if (e.kind == Entry::LEAF) views[{e.view.a, e.view.b}]++;
    }
    std::string directions;
    std::string line;
    for (const auto &[view, count] : views) {
      const auto &[a, b] = view;
      const std::string word = std::format(
          "{}{}{} ({}){}", BasisString(a), b < 0 ? "" : "×",
          b < 0 ? "" : BasisString(b), count,
          view == views.rbegin()->first ? "." : ", ");
      if (line.size() + word.size() > 118) {
        directions += line.substr(0, line.size() - 1) + "\n";
        line.clear();
      }
      line += word;
    }
    directions += line;
    return std::format(
        "It has {} relations between the numbers of the solid, {} leaves, and "
        "{} lemmas; the last lemma is the empty set\nof signs. "
        "`Minimality.SignCore.check` reads it. The leaves look along these "
        "directions, where `ab` is the edge from vertex `b`\nto vertex `a` "
        "and `Nt` is the normal of face `t` (in parentheses, the number of "
        "leaves):\n\n{}\n",
        counts[Entry::RELATION], counts[Entry::LEAF], counts[Entry::LEMMA],
        directions);
  }

  std::string LeanFile() const {
    const std::string number = std::format("{:02}", type.number);
    std::string faces;
    for (int t = 0; t < type.NumFaces(); t++) {
      std::string places = "0000000";
      for (int i = 0; i < (int)type.cycles[t].size(); i++)
        places[6 - type.cycles[t][i]] = '0' + i;
      if (t > 0) faces += ", ";
      faces += std::format("⟨0b{:07b}, 0o{}⟩", type.masks[t], places);
    }
    Packer atoms;
    for (uint32_t code : codes)
      for (int i = 0; i < 4; i++) atoms.Digit(256, (code >> (8 * i)) & 255);

    std::string core;
    std::string line = " ";
    for (int i = 0; i < (int)entries.size(); i++) {
      if (entries[i].kind == Entry::EXCEPTION) continue;
      std::string word = Pack(entries[i]);
      if (i + 1 < (int)entries.size()) word += ",";
      if (line.size() + word.size() > 158 && line.size() > 1) {
        core += line + "\n";
        line = " ";
      }
      line += " " + word;
    }
    core += line;

    const std::string exceptions = Exceptions();
    std::string lean = std::format(
        "-- Generated by `make core{0}` in search/sign-cores; do not edit by "
        "hand.\n"
        "module\n\n"
        "public import Minimality.SignCore.Main\n\n"
        "@[expose] public section\n\n"
        "/-!\n"
        "# Type {0}: the sign core\n\n"
        "The core proves that every solid with these faces{7} has an inward "
        "motion: every set of signs that its numbers can have\nis excluded by "
        "the relations between them, or shows that one of the leaves "
        "applies.\n\n{8}"
        "-/\n\n"
        "set_option autoImplicit false\n"
        "set_option maxRecDepth 100000\n"
        "open Minimality.SignCore\n\n"
        "namespace Minimality.H{0}.SAT\n\n"
        "/-- The faces, in the order of `sevenTypeFaces {1}`. -/\n"
        "def faces : List Face :=\n  [{2}]\n\n"
        "/-- How the orientation of one triangle determines the others. -/\n"
        "def steps : List Step :=\n  [{3}]\n\n"
        "/-- The atoms: the codes of the {4} numbers whose signs the core is "
        "about. -/\n"
        "def atoms : ℕ :=\n  {5}\n\n"
        "/-- The constraints and the lemmas. -/\n"
        "def core : List ℕ := [\n{6}]\n\n",
        number, type.number - 1, faces, Orientation(), codes.size(),
        atoms.Hex(), core,
        exceptions.empty() ? "" : ", apart from the `exceptions`,", Summary());

    const std::string conclusion = "HasInwardMotion (Finset.univ.image ";
    const std::string checks = "(by decide +kernel) (by decide +kernel) "
      "(by decide +kernel) (by decide +kernel)";
    if (exceptions.empty()) {
      lean += std::format(
          "/-- **Type {0}: every realizing solid has an inward motion**, with "
          "no hypothesis on its position. -/\n"
          "theorem hasInwardMotion_type{0} {{x : Fin 7 → ℝ³}} (hR : "
          "RealizesFaces x (sevenTypeFaces {1})) : {2}x) :=\n"
          "  hasInwardMotion_of_core (F := faces) (es := steps) (K := atoms) "
          "(core := core) (n := {3})\n    {4} hR\n\n",
          number, type.number - 1, conclusion, codes.size(), checks);
    } else {
      lean += std::format(
          "/-- The solids that the core leaves out satisfy one of these "
          "conditions on their signs. The edge from `a` to `b` is `0oab`, and "
          "the\nnormal of face `t` is `0o10t`. -/\n"
          "def exceptions : List Condition :=\n  [{5}]\n\n"
          "/-- **Type {0}, up to the exceptions**: if they have an inward "
          "motion, then every realizing solid does. -/\n"
          "theorem hasInwardMotion_of_exceptions (h : ∀ {{y : Fin 7 → ℝ³}} "
          "{{N : ℕ → ℝ³}}, Solid faces (extend y) N →\n"
          "      ∀ c ∈ exceptions, c.Holds (vec (extend y) N) → {2}y))\n"
          "    {{x : Fin 7 → ℝ³}} (hR : RealizesFaces x (sevenTypeFaces {1})) "
          ": {2}x) :=\n"
          "  hasInwardMotion_of_core_except (F := faces) (es := steps) "
          "(K := atoms) (core := core) (n := {3})\n    {4} h hR\n\n",
          number, type.number - 1, conclusion, codes.size(), checks,
          exceptions);
    }
    return lean + std::format("end Minimality.H{}.SAT\n", number);
  }

  const SolidType type;
  Algebra algebra;
  std::vector<Line> lines;

  // The atoms, in descending order.
  std::vector<uint32_t> codes;
  State start;
  std::vector<Entry> entries;
};

int main(int argc, char **argv) {
  CHECK(argc == 3) << "./write.exe core file.lean";
  Writer writer(argv[1]);
  writer.Convert();
  const std::string lean = writer.LeanFile();
  Util::WriteFile(argv[2], lean);
  int64_t steps = 0, literals = 0;
  for (const Entry &e : writer.entries) {
    steps += e.steps.size();
    literals += e.clause.size();
  }
  Print("{} atoms, {} constraints and lemmas, {} literals, {} steps. "
        "{} bytes\n", writer.codes.size(), writer.entries.size(), literals,
        steps, lean.size());
  return 0;
}
