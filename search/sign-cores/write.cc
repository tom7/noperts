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

struct CheckerRelation {
  enum Schema { TRIANGLE, CRAMER, DOUBLE };
  Schema schema = TRIANGLE;
  Functional f;
  std::array<int, 4> v = {0, 0, 0, 0};
};

struct Entry {
  enum Kind { RELATION, LEAF, LEMMA };
  Kind kind = RELATION;
  CheckerRelation relation;
  std::vector<CheckerTerm> terms;
  View view;
  int turn = 0;
  int tilt = 0;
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
    int turn = 0, tilt = 0, split_edge = -1;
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
      int corner;
      *file >> line.view.a >> line.view.b >> line.view.face >> line.turn >>
        line.tilt >> line.split_edge >> corner;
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

  // In the terms of the checker. There, all relations are of three kinds.
  static CheckerRelation Convert(const Relation &r) {
    const auto &[a, b, c, d] = r.v;
    using enum CheckerRelation::Schema;
    switch (r.schema) {
    case Relation::TRIANGLE: return {TRIANGLE, r.f, r.v};
    case Relation::CRAMER: return {CRAMER, r.f, r.v};
    case Relation::BINET:
      return {DOUBLE, {.kind = Functional::DOT, .v = {d, 0}}, {a, b, c, 0}};
    case Relation::TRIPLE: return {DOUBLE, r.f, {a, b, c, 0}};
    case Relation::FLAT:
      CHECK(d < 0) << "The checker doesn't have this relation.";
      return {CRAMER, r.f, {a, b, c, r.f.v[0]}};
    case Relation::LAGRANGE: break;
    }
    LOG(FATAL) << "The checker doesn't have this relation.";
  }

  using QuantityTerm = std::pair<int, std::array<Quantity, 2>>;
  std::vector<QuantityTerm> Terms(const CheckerRelation &r) {
    static constexpr Quantity One = {.sign = 1};
    const auto &[a, b, c, d] = r.v;
    const Functional &f = r.f;
    Algebra &g = algebra;
    switch (r.schema) {
    case CheckerRelation::TRIANGLE:
      return {{1, {g.ApplyPoints(f, a, b), One}},
              {1, {g.ApplyPoints(f, b, c), One}},
              {-1, {g.ApplyPoints(f, a, c), One}}};
    case CheckerRelation::CRAMER:
      return {{1, {g.Det(b, c, d), g.Apply(f, a)}},
              {-1, {g.Det(a, c, d), g.Apply(f, b)}},
              {1, {g.Det(a, b, d), g.Apply(f, c)}},
              {-1, {g.Det(a, b, c), g.Apply(f, d)}}};
    case CheckerRelation::DOUBLE: {
      Quantity both;
      if (f.kind == Functional::DOT) {
        both = g.Wedge(a, b, c, f.v[0]);
      } else {
        // The cross product is a multiple of a basis vector.
        const std::vector<Term> t = g.Terms({.schema = Relation::TRIPLE,
            .f = f, .v = {a, b, c, 0}});
        const Quantity x = g.Dot(a, c), y = g.Apply(f, b);
        const Quantity z = g.Dot(b, c), w = g.Apply(f, a);
        const int others = (x.sign * y.sign != 0) + (z.sign * w.sign != 0);
        if ((int)t.size() > others)
          both = {.sign = -t[0].sign, .atom = t[0].atoms[0]};
      }
      return {{-1, {both, One}},
              {1, {g.Dot(a, c), g.Apply(f, b)}},
              {-1, {g.Dot(b, c), g.Apply(f, a)}}};
    }
    }
    LOG(FATAL) << "Bad schema.";
  }

  void Convert() {
    // The atoms that occur.
    std::set<int> used;
    std::vector<std::vector<QuantityTerm>> terms(lines.size());
    for (int i = 0; i < (int)lines.size(); i++) {
      if (lines[i].kind == 'r') {
        terms[i] = Terms(Convert(lines[i].relation));
        for (const auto &[sign, q] : terms[i])
          if (q[0].sign != 0 && q[1].sign != 0)
            for (const Quantity &x : q)
              if (x.atom >= 0) used.insert(x.atom);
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
    for (int i = 0; i < (int)lines.size(); i++) {
      const Line &line = lines[i];
      Entry e;
      for (const auto &[key, signs] : line.clause)
        e.clause.push_back({Atom(algebra.AtomIndex(key)), signs});
      switch (line.kind) {
      case 'r':
        e.kind = Entry::RELATION;
        e.relation = Convert(line.relation);
        for (const auto &[sign, q] : terms[i]) {
          CheckerTerm t;
          t.sign = sign * q[0].sign * q[1].sign;
          if (t.sign != 0) t.atoms = {Atom(q[0].atom), Atom(q[1].atom)};
          e.terms.push_back(t);
        }
        break;
      case 'l':
        CHECK(line.split_edge < 0) << "Unimplemented";
        e.kind = Entry::LEAF;
        e.view = line.view;
        e.turn = line.turn;
        e.tilt = line.tilt;
        break;
      case 'c':
        CHECK(line.clause.size() == 1) << "Unimplemented";
        continue;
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
      const CheckerRelation &r = e.relation;
      p.Digit(4, (int)r.schema);
      PackFunctional(r.f, &p);
      const int n = r.schema == CheckerRelation::CRAMER ? 4 : 3;
      for (int i = 0; i < n; i++) {
        p.Digit(128, r.schema == CheckerRelation::TRIANGLE ? r.v[i] :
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
      const std::vector<int> outline = Outline(e);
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
    }
    return p.Hex();
  }

  // The clause of a leaf determines which faces are in front.
  std::vector<int> Outline(const Entry &e) const {
    std::map<uint32_t, int> excluded = {{ONE_CODE, NEG | ZERO}};
    for (const Literal &l : e.clause) excluded[codes[l.atom]] |= l.signs;
    Algebra g(type);
    auto Excluded = [&](int sign, const Quantity &q) {
        if (sign * q.sign == 0) return NEG | POS;
        const uint32_t code = q.atom < 0 ? ONE_CODE : AtomCode(g.atoms[q.atom]);
        const auto it = excluded.find(code);
        return it == excluded.end() ? 0 : Scale(sign * q.sign, it->second);
      };
    uint32_t front = 0;
    for (int t = 0; t < type.NumFaces(); t++) {
      const int n = NORMAL + t;
      const std::array<int, 3> all =
        {Excluded(1, g.Apply(e.view.Along(), n)),
         Excluded(e.turn, g.Apply(e.view.Turned(), n)),
         Excluded(e.tilt, g.Dot(NORMAL + e.view.face, n))};
      // Not negative until one of them is positive.
      for (int x : all) {
        if (!(x & NEG)) break;
        if (x & ZERO) {
          front |= 1u << t;
          break;
        }
      }
    }
    return type.Silhouette(front);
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
      std::string word = Pack(entries[i]);
      if (i + 1 < (int)entries.size()) word += ",";
      if (line.size() + word.size() > 158 && line.size() > 1) {
        core += line + "\n";
        line = " ";
      }
      line += " " + word;
    }
    core += line;

    return std::format(
        "-- Generated by search/sign-cores; do not edit by hand.\n"
        "module\n\n"
        "public import Minimality.SignCore.Main\n\n"
        "@[expose] public section\n\n"
        "/-!\n"
        "# Type {0}: every solid with the faces of type {0} has an inward "
        "motion\n\n"
        "The core is a list of relations between the numbers of the solid, "
        "leaves, and lemmas; `Minimality.SignCore.check` reads it.\n"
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
        "def core : List ℕ := [\n{6}]\n\n"
        "/-- **Type {0}: every realizing solid has an inward motion**, with no "
        "hypothesis on its position. -/\n"
        "theorem hasInwardMotion_type{0} {{x : Fin 7 → ℝ³}} (hR : RealizesFaces "
        "x (sevenTypeFaces {1})) : HasInwardMotion (Finset.univ.image x) :=\n"
        "  hasInwardMotion_of_core (F := faces) (es := steps) (K := atoms) "
        "(core := core) (n := {4}) (by decide +kernel) (by decide +kernel)\n"
        "    (by decide +kernel) (by decide +kernel) hR\n\n"
        "end Minimality.H{0}.SAT\n",
        number, type.number - 1, faces, Orientation(), codes.size(),
        atoms.Hex(), core);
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
