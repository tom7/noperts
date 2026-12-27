// Collects relations and leaves for a type of solids that together leave no
// choice for the signs. From these, refine.exe makes a core.
//
// Usage: search.exe type seed menu-level leaf-rounds starts pool [hints]
//
// A negative type is the type with the opposite orientation. Every start makes
// a new refutation. The pool has what any of them put to use. The same arguments
// give the same result.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <format>
#include <fstream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "algebra.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "menu.h"
#include "random-solid.h"
#include "solid-type.h"
#include "solver.h"
#include "util.h"

using KeyClause = std::vector<std::pair<AtomKey, int>>;

struct Search {
  Search(int number, uint64_t seed) :
    type(GetSolidType(std::abs(number), number < 0)), flip(number < 0),
    rc(seed),
    views(AllViews(type)) {
    for (const View &v : views)
      for (int turn : {-1, 1})
        for (int tilt : {-1, 1})
          all_leaves.push_back({.view = v, .turn = turn, .tilt = tilt});
    while (examples.size() < 3000) examples.push_back(RandomSolid(type, &rc));
  }

  // Adds what the solver put to use, as lines of the core file.
  static void AddToPool(const Solver &solver, std::set<std::string> *pool) {
    for (const Constraint &k : solver.constraints) {
      if (k.kind == Constraint::RELATION) {
        const Relation &r = solver.relations[k.id];
        pool->insert(std::format("r {} {} {} {} {} {} {} {}", (int)r.schema,
                                 (int)r.f.kind, r.f.v[0], r.f.v[1], r.v[0],
                                 r.v[1], r.v[2], r.v[3]));
      } else if (k.kind == Constraint::LEAF) {
        const Leaf &l = solver.leaves[k.id];
        KeyClause clause;
        for (const Literal &x : k.clause)
          clause.emplace_back(solver.algebra.atoms[x.atom], x.signs);
        std::sort(clause.begin(), clause.end());
        pool->insert(std::format("l {} {} {} {} {} {} {} {}", l.view.a,
                                 l.view.b, l.view.face, l.turn, l.tilt,
                                 l.split_edge, l.split_corner,
                                 ClauseText(clause)));
      }
    }
  }

  static std::string ClauseText(const KeyClause &clause) {
    std::string out = std::format("{}", clause.size());
    for (const auto &[k, signs] : clause)
      out += std::format("  {} {} {} {} {} {}", (int)k.kind, k.v[0], k.v[1],
                         k.v[2], k.v[3], signs);
    return out;
  }

  void Find(int menu_level, bool verbose, std::set<std::string> *pool) {
    Solver solver(type, examples, rc.Word64());
    solver.split_views = split_views;
    solver.AddLeaves(all_leaves);
    solver.good_views = good_views;
    solver.can_drop_leaves = true;
    solver.max_leaf_rounds = max_leaf_rounds;
    if (!good_relations.empty()) {
      solver.AddRelations(good_relations);
    }
    solver.AddRelations(AllRelations(type, views, menu_level),
                        Solver::HIGH_COST);
    for (const View &v : split_views)
      solver.AddRelations(SplitRelations(v), Solver::HIGH_COST);
    for (const auto &clause : given)
      solver.AddClause(MakeClause(&solver, clause));
    const Solver::Result result = solver.Refute(1000000, verbose);
    CHECK(result == Solver::Result::UNSAT) <<
      "Signs that nothing in the menu excludes";
    AddToPool(solver, pool);
  }

  static std::vector<Literal> MakeClause(
      Solver *solver, const KeyClause &clause) {
    std::vector<Literal> out;
    for (const auto &[key, signs] : clause)
      out.push_back({.atom = solver->algebra.AtomIndex(key), .signs = signs});
    return out;
  }

  static KeyClause ReadClause(std::ifstream *file) {
    int size;
    *file >> size;
    KeyClause clause;
    while (size--) {
      AtomKey key;
      int kind, signs;
      *file >> kind >> key.v[0] >> key.v[1] >> key.v[2] >> key.v[3] >> signs;
      key.kind = (AtomKey::Kind)kind;
      clause.emplace_back(key, signs);
    }
    return clause;
  }

  // Reads relations and views to prefer.
  void ReadHints(const std::string &filename) {
    std::ifstream file(filename);
    CHECK(file.good()) << filename;
    std::string word;
    while (file >> word) {
      if (word == "r") {
        Relation r;
        int schema, kind;
        file >> schema >> kind >> r.f.v[0] >> r.f.v[1] >> r.v[0] >> r.v[1] >>
          r.v[2] >> r.v[3];
        r.schema = (Relation::Schema)schema;
        r.f.kind = (Functional::Kind)kind;
        good_relations.push_back(r);
      } else if (word == "c") {
        // Those with one literal say that squares are not negative.
        const KeyClause clause = ReadClause(&file);
        if (clause.size() > 1) given.push_back(clause);
      } else if (word == "view" || word == "split") {
        int a, b;
        file >> a >> b;
        for (const View &v : views) {
          if ((v.a != a || v.b != b) && (v.a != b || v.b != a)) continue;
          good_views.insert(v);
          if (word == "split" && v.a == a) split_views.insert(v);
        }
      } else {
        std::getline(file, word);
      }
    }
    Print("{} relations, {} views\n", good_relations.size(),
          good_views.size());
  }

  int max_leaf_rounds = 1000;
  std::vector<Relation> good_relations;
  // What else is known about the solids.
  std::vector<KeyClause> given;
  std::set<View> good_views;
  std::set<View> split_views;

  const SolidType type;
  const bool flip = false;
  ArcFour rc;
  const std::vector<View> views;
  std::vector<Leaf> all_leaves;
  std::vector<Solid> examples;
};

int main(int argc, char **argv) {
  CHECK(argc >= 7) << "./search.exe type seed menu-level leaf-rounds starts "
    "pool [hints]";
  Search search(atoi(argv[1]), atoll(argv[2]));
  search.max_leaf_rounds = atoi(argv[4]);
  if (argc > 7) search.ReadHints(argv[7]);
  std::set<std::string> pool;
  const int num_starts = atoi(argv[5]);
  for (int i = 0; i < num_starts; i++) {
    search.Find(atoi(argv[3]), i == 0, &pool);
    Print("Start {}: {} relations and leaves\n", i, pool.size());
    fflush(stdout);
  }
  std::string text = std::format("type {} {}\n", search.type.number,
                                 search.flip ? 1 : 0);
  for (const KeyClause &clause : search.given)
    text += "c " + Search::ClauseText(clause) + "\n";
  for (const std::string &line : pool) text += line + "\n";
  Util::WriteFile(argv[6], text);
  return 0;
}
