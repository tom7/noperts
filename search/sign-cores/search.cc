// Finds a core for a type of solids: relations and leaves that together leave
// no choice for the signs, and the lemmas that show it.
//
// Usage: search.exe type seed menu-level leaf-rounds starts rounds core [hints]
//
// A negative type is the type with the opposite orientation. The search makes
// several starts, takes the best core, and then tries for a number of rounds to
// find a smaller one. The same arguments give the same result. With no starts it
// continues from a core, given as the hints.

#include <algorithm>
#include <array>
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
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "menu.h"
#include "random-solid.h"
#include "randutil.h"
#include "solid-type.h"
#include "solver.h"
#include "timer.h"
#include "util.h"

using KeyClause = std::vector<std::pair<AtomKey, int>>;

struct LeafClause {
  Leaf leaf;
  KeyClause clause;
};

// A set of relations and leaves without a consistent choice of signs, and
// the size of the refutation that was found.
struct Core {
  std::vector<Relation> relations;
  std::vector<LeafClause> leaves;
  // The refutation, as text.
  std::string text;
  int num_lemmas = 0;
  int64_t num_literals = 0;
  int64_t num_hints = 0;

  int64_t ConstraintCost() const {
    return 4 * relations.size() + 15 * leaves.size();
  }
  int64_t Cost() const { return num_hints + num_literals + ConstraintCost(); }
};

template<class... Args>
static void AppendFormat(std::string *s, std::format_string<Args...> f,
                         Args &&...args) {
  *s += std::format(f, std::forward<Args>(args)...);
}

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

  // In the text, every line with a constraint has the next number, and the
  // lemmas refer to these numbers.
  Core GetCore(const Solver &solver) const {
    Core core;
    AppendFormat(&core.text, "type {} {}\n", type.number, flip ? 1 : 0);
    std::map<int, int> number;
    auto ClauseText = [&](const std::vector<Literal> &clause) {
        std::string s = std::format("{}", clause.size());
        for (const Literal &l : clause) {
          const AtomKey &k = solver.algebra.atoms[l.atom];
          AppendFormat(&s, "  {} {} {} {} {} {}", (int)k.kind, k.v[0], k.v[1],
                       k.v[2], k.v[3], l.signs);
        }
        return s;
      };
    for (int c : solver.UsedConstraints()) {
      const Constraint &k = solver.constraints[c];
      number.emplace(c, (int)number.size());
      switch (k.kind) {
      case Constraint::RELATION: {
        const Relation &r = solver.relations[k.id];
        AppendFormat(&core.text, "r {} {} {} {} {} {} {} {}\n", (int)r.schema,
                     (int)r.f.kind, r.f.v[0], r.f.v[1], r.v[0], r.v[1], r.v[2],
                     r.v[3]);
        break;
      }
      case Constraint::LEAF: {
        const Leaf &l = solver.leaves[k.id];
        AppendFormat(&core.text, "l {} {} {} {} {} {} {} {}\n", l.view.a,
                     l.view.b, l.view.face, l.turn, l.tilt, l.split_edge,
                     l.split_corner, ClauseText(k.clause));
        break;
      }
      case Constraint::GIVEN:
        AppendFormat(&core.text, "c {}\n", ClauseText(k.clause));
        break;
      case Constraint::LEARNED:
        AppendFormat(&core.text, "x {}  {}", ClauseText(k.clause),
                     k.antecedents.size());
        for (int a : k.antecedents)
          AppendFormat(&core.text, " {}", number.at(a));
        core.text += "\n";
        break;
      }
      switch (k.kind) {
      case Constraint::RELATION:
        core.relations.push_back(solver.relations[k.id]);
        break;
      case Constraint::LEAF: {
        LeafClause leaf{.leaf = solver.leaves[k.id]};
        for (const Literal &l : k.clause)
          leaf.clause.emplace_back(solver.algebra.atoms[l.atom], l.signs);
        core.leaves.push_back(leaf);
        break;
      }
      case Constraint::LEARNED:
        core.num_lemmas++;
        core.num_literals += k.clause.size();
        core.num_hints += k.antecedents.size();
        break;
      case Constraint::GIVEN: break;
      }
    }
    return core;
  }

  std::optional<Core> Find(int menu_level, bool verbose) {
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
    if (result == Solver::Result::SAT) Print("SAT!\n");
    if (result != Solver::Result::UNSAT) return std::nullopt;
    return GetCore(solver);
  }

  static std::vector<Literal> MakeClause(
      Solver *solver, const KeyClause &clause) {
    std::vector<Literal> out;
    for (const auto &[key, signs] : clause)
      out.push_back({.atom = solver->algebra.AtomIndex(key), .signs = signs});
    return out;
  }

  // Refute exactly these.
  std::optional<Core> Again(const std::vector<Relation> &relations,
                            const std::vector<LeafClause> &leaves,
                            int64_t max_conflicts) {
    Solver solver(type, examples, rc.Word64());
    solver.restart_interval = 10 << (rc.Byte() % 5);
    solver.decay = 1.0 - 0.01 * (1 + rc.Byte() % 15);
    solver.AddRelations(relations);
    for (int i = 0; i < (int)solver.relations.size(); i++) solver.UseRelation(i);
    for (const LeafClause &l : leaves)
      solver.UseLeaf(l.leaf, MakeClause(&solver, l.clause));
    for (const auto &clause : given)
      solver.AddClause(MakeClause(&solver, clause));
    const Solver::Result result = solver.Solve(max_conflicts);
    if (result != Solver::Result::UNSAT)
      return std::nullopt;
    return GetCore(solver);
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
      } else if (word == "l") {
        LeafClause l;
        file >> l.leaf.view.a >> l.leaf.view.b >> l.leaf.view.face >>
          l.leaf.turn >> l.leaf.tilt >> l.leaf.split_edge >>
          l.leaf.split_corner;
        l.clause = ReadClause(&file);
        good_leaves.push_back(l);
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
  std::vector<LeafClause> good_leaves;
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
  CHECK(argc >= 8) << "./search.exe type seed menu-level leaf-rounds starts "
    "rounds core [hints]";
  Search search(atoi(argv[1]), atoll(argv[2]));
  search.max_leaf_rounds = atoi(argv[4]);
  if (argc > 8) search.ReadHints(argv[8]);
  Timer timer;
  std::optional<Core> best;
  const int num_starts = atoi(argv[5]);
  const int64_t num_rounds = atoll(argv[6]);
  const std::string filename = argv[7];
  if (num_starts == 0)
    best = search.Again(search.good_relations, search.good_leaves, 1000000);
  CHECK(num_starts > 0 || best.has_value());
  for (int i = 0; i < num_starts; i++) {
    std::optional<Core> core = search.Find(atoi(argv[3]), i == 0);
    CHECK(core.has_value());
    Print("Start {}: {} relations, {} leaves, {} lemmas, cost {}\n", i,
          core->relations.size(), core->leaves.size(), core->num_lemmas,
          core->Cost());
    fflush(stdout);
    if (!best.has_value() || core->Cost() < best->Cost()) {
      best = std::move(core);
    }
  }

  Timer print_timer;
  double drop = 0.2;
  int64_t rounds = 0;
  int64_t accepted = 0;
  auto Status = [&]() {
      Util::WriteFile(filename, best->text);
      Print("{:.0f} s, {}/{} rounds, drop {:.4f}: {} relations, "
            "{} leaves, {} lemmas with {} literals and {} hints. Cost {}\n",
            timer.Seconds(), accepted, rounds, drop, best->relations.size(),
            best->leaves.size(), best->num_lemmas,
            best->num_literals, best->num_hints, best->Cost());
      fflush(stdout);
    };
  Status();
  // The length of a refutation varies a lot with the luck of the solver, so
  // first look for few constraints, whatever the length, and then for a short
  // refutation.
  auto Better = [&](const Core &a, const Core &b) {
      if (rounds < num_rounds / 2)
        return a.ConstraintCost() < b.ConstraintCost();
      return a.Cost() <= b.Cost();
    };
  while (rounds < num_rounds) {
    if (print_timer.Seconds() > 20.0) {
      Status();
      print_timer.Reset();
    }
    // Try without some of them.
    const double p = (rounds % 3) == 0 ? 0.0 : drop;
    auto Some = [&](const auto &v) {
        auto out = v;
        out.clear();
        for (const auto &x : v)
          if (RandDouble(&search.rc) >= p) out.push_back(x);
        return out;
      };
    rounds++;
    std::optional<Core> next =
      search.Again(Some(best->relations), Some(best->leaves),
                   3 * best->num_lemmas + 1000);
    if (next.has_value() && Better(*next, *best)) {
      best = std::move(next);
      if (p > 0.0) drop = std::min(drop * 1.3, 0.3);
      accepted++;
    } else if (p > 0.0) {
      drop = std::max(drop * 0.93, 0.0005);
    }
  }
  Status();
  return 0;
}
