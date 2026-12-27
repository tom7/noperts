#include "line.h"

#include <format>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

#include "algebra.h"
#include "base/logging.h"
#include "menu.h"
#include "signs.h"
#include "solver.h"

Line ParseLine(const std::string &line) {
  std::istringstream in(line);
  auto Int = [&]() {
      int i;
      CHECK(in >> i) << "A number is missing: " << line;
      return i;
    };
  // A number from 0 to max.
  auto UpTo = [&](int max) {
      const int i = Int();
      CHECK(i >= 0 && i <= max) << i << " is too large: " << line;
      return i;
    };

  std::string word;
  in >> word;
  Line out;
  if (word == "r") {
    out.kind = Line::RELATION;
    Relation &r = out.relation;
    r.schema = (Relation::Schema)UpTo(Relation::PARALLEL);
    r.f.kind = (Functional::Kind)UpTo(Functional::WEDGE);
    for (int &v : r.f.v) v = Int();
    for (int &v : r.v) v = Int();
  } else if (word == "l") {
    out.kind = Line::LEAF;
    Leaf &l = out.leaf;
    for (int *i : {&l.view.a, &l.view.b, &l.view.face, &l.turn, &l.tilt,
                   &l.split_edge, &l.split_corner}) *i = Int();
  } else if (word == "c") {
    out.kind = Line::EXCEPTION;
  } else if (word == "x") {
    out.kind = Line::LEMMA;
  } else if (word == "view" || word == "split" || word == "parallel") {
    out.kind = word == "view" ? Line::VIEW : word == "split" ? Line::SPLIT :
      Line::PARALLEL;
    out.a = Int();
    out.b = Int();
  } else if (word == "determinants") {
    out.kind = Line::DETERMINANTS;
  } else {
    LOG(FATAL) << "Unknown kind of line: " << line;
  }

  if (word == "l" || word == "c" || word == "x") {
    // Only the last lemma has no literals.
    const int size = Int();
    CHECK(size > 0 || (size == 0 && word == "x")) << line;
    for (int i = 0; i < size; i++) {
      AtomKey key;
      key.kind = (AtomKey::Kind)UpTo(AtomKey::WEDGE);
      for (int &v : key.v) v = Int();
      const int signs = UpTo(ALL_SIGNS);
      out.clause.emplace_back(key, signs);
    }
  }
  if (word == "x") {
    const int size = Int();
    for (int i = 0; i < size; i++) out.antecedents.push_back(Int());
  }

  std::string rest;
  CHECK(!(in >> rest)) << "The line goes on after its end: " << line;
  return out;
}

std::vector<std::string> ReadLines(const std::string &filename) {
  std::ifstream file(filename);
  CHECK(file.good()) << filename;
  std::vector<std::string> out;
  std::string line;
  for (bool first = true; std::getline(file, line); first = false)
    if (!line.empty() && !(first && line.starts_with("type ")))
      out.push_back(line);
  return out;
}

std::string ClauseText(const KeyClause &clause) {
  std::string out = std::format("{}", clause.size());
  for (const auto &[k, signs] : clause)
    out += std::format("  {} {} {} {} {} {}", (int)k.kind, k.v[0], k.v[1],
                       k.v[2], k.v[3], signs);
  return out;
}

void CheckException(const KeyClause &clause, Algebra *algebra) {
  for (const auto &[key, signs] : clause) {
    const int possible =
      ALL_SIGNS & ~algebra->impossible[algebra->AtomIndex(key)];
    CHECK((possible & ~signs) != 0) << "The type forces one of the signs: " <<
      ClauseText(clause);
  }
}
