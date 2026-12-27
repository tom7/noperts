// Collects relations and leaves for a type of solids that together leave no
// choice for the signs. From these, refine.exe makes a core.
//
// Usage: search.exe type seed menu-level leaf-rounds starts pool [hints]
//
// A negative type is the type with the opposite orientation. Every start makes
// a new refutation. The pool has what any of them put to use. The same
// arguments give the same result.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <format>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "algebra.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "line.h"
#include "menu.h"
#include "random-solid.h"
#include "solid-type.h"
#include "solver.h"
#include "util.h"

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
      if (k.kind == Constraint::RELATION || k.kind == Constraint::PARALLEL) {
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
    solver.AddRelations(AllRelations(type, views, menu_level, determinants),
                        Solver::HIGH_COST);
    for (const View &v : split_views)
      solver.AddRelations(SplitRelations(v), Solver::HIGH_COST);
    for (const auto &[a, b] : parallel)
      solver.AddRelations(ParallelRelations(type, a, b), Solver::HIGH_COST);
    for (const auto &clause : given)
      solver.AddClause(MakeClause(&solver, clause));
    const Solver::Result result = solver.Refute(1000000, verbose);
    // With the whole earlier core in the pool there is a proof anyway, and
    // refine.exe checks this.
    if (result != Solver::Result::UNSAT) {
      CHECK(!earlier_core.empty()) << "Signs that nothing in the menu excludes";
      Print("Signs that nothing in the menu excludes. The pool has what was "
            "found so far, and the earlier core.\n");
    }
    AddToPool(solver, pool);
  }

  static std::vector<Literal> MakeClause(
      Solver *solver, const KeyClause &clause) {
    CheckException(clause, &solver->algebra);
    std::vector<Literal> out;
    for (const auto &[key, signs] : clause)
      out.push_back({.atom = solver->algebra.AtomIndex(key), .signs = signs});
    return out;
  }

  // Reads relations and views to prefer, the leaves of an earlier core, and the
  // exceptions.
  void ReadHints(const std::string &filename) {
    std::vector<std::string> relation_lines;
    for (const std::string &text : ReadLines(filename)) {
      const Line line = ParseLine(text);
      switch (line.kind) {
      case Line::RELATION:
        good_relations.push_back(line.relation);
        relation_lines.push_back(text);
        break;
      case Line::LEAF:
        earlier_core.insert(text);
        break;
      case Line::EXCEPTION:
        given.push_back(line.clause);
        break;
      case Line::VIEW:
      case Line::SPLIT: {
        const auto &[a, b] = std::pair(line.a, line.b);
        bool found = false;
        for (const View &v : views) {
          if ((v.a != a || v.b != b) && (v.a != b || v.b != a)) continue;
          found = true;
          good_views.insert(v);
          if (line.kind == Line::SPLIT && v.a == a) split_views.insert(v);
        }
        CHECK(found) << "The type has no such view: " << text;
        break;
      }
      case Line::PARALLEL:
        parallel.emplace_back(line.a, line.b);
        break;
      case Line::DETERMINANTS:
        determinants = true;
        break;
      case Line::LEMMA:
        LOG(FATAL) << "Not a hint: " << text;
      }
    }
    if (!earlier_core.empty())
      earlier_core.insert(relation_lines.begin(), relation_lines.end());
    Print("{} relations, {} views, {} exceptions\n", good_relations.size(),
          good_views.size(), given.size());
  }

  int max_leaf_rounds = 1000;
  std::vector<Relation> good_relations;
  // If the hints have leaves, then these and the relations go to the pool in any
  // case.
  std::set<std::string> earlier_core;
  // What else is known about the solids.
  std::vector<KeyClause> given;
  std::vector<std::pair<int, int>> parallel;
  // Whether to use the relations between the determinants of three edges.
  bool determinants = false;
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
  std::set<std::string> pool = search.earlier_core;
  const int num_starts = atoi(argv[5]);
  for (int i = 0; i < num_starts; i++) {
    search.Find(atoi(argv[3]), i == 0, &pool);
    Print("Start {}: {} relations and leaves\n", i, pool.size());
    fflush(stdout);
  }
  std::string text = std::format("type {} {}\n", search.type.number,
                                 search.flip ? 1 : 0);
  for (const KeyClause &clause : search.given)
    text += "c " + ClauseText(clause) + "\n";
  for (const std::string &line : pool) text += line + "\n";
  Util::WriteFile(argv[6], text);
  return 0;
}
