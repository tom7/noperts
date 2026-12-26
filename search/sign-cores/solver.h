// Decides whether the signs of the atoms can be chosen so that no relation is
// violated and no leaf applies.
//
// This is a SAT solver with conflict-driven clause learning. A literal says
// that the sign of an atom is in some set, and the relations propagate
// directly. Relations and leaves are only used once a proposed choice of the
// signs violates them. Atoms that aren't used yet have the signs that they have
// for a random solid.

#ifndef _SIGN_CORES_SOLVER_H
#define _SIGN_CORES_SOLVER_H

#include <array>
#include <cstdint>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "algebra.h"
#include "arcfour.h"
#include "menu.h"
#include "random-solid.h"
#include "solid-type.h"

// The fact that the atom doesn't have sign number s (0, 1, 2).
using Fact = int;
inline constexpr Fact MakeFact(int atom, int s) { return atom * 3 + s; }

// The sign of the atom is in the set.
struct Literal {
  int atom = 0;
  int signs = 0;
  auto operator<=>(const Literal &) const = default;
};

// A view with the signs of its two turns.
struct Leaf {
  View view;
  // Of d, and of the last turn toward the normal.
  int turn = 1;
  int tilt = 1;
  // If the depths along the rim have more than one top and bottom, two parts
  // of the solid can still move apart: on one side of the rim edge that starts
  // at split_edge and of the vertex split_corner, and on the other.
  int split_edge = -1;
  int split_corner = -1;
  auto operator<=>(const Leaf &) const = default;
};

struct Constraint {
  enum Kind { GIVEN, LEAF, LEARNED, RELATION };
  Kind kind = GIVEN;
  // One of these holds, except for a relation.
  std::vector<Literal> clause;
  // For relations.
  std::vector<Term> terms;
  // The number of the relation or leaf.
  int id = -1;
  // For learned clauses, the constraints that imply it by propagation, in
  // this order.
  std::vector<int> antecedents;
  double activity = 0.0;
  // The number of levels when it was learned.
  int glue = 0;
  bool deleted = false;
};

struct Solver {
  // The solids are examples of the type.
  Solver(const SolidType &type, const std::vector<Solid> &examples,
         uint64_t seed);

  // What the solver may use. It uses those with HIGH_COST only if it has to.
  static constexpr int HIGH_COST = 1000;
  int max_leaf_rounds = 10;
  void AddRelations(const std::vector<Relation> &relations, int cost = 0);
  void AddLeaves(const std::vector<Leaf> &leaves);
  void AddClause(const std::vector<Literal> &clause);

  enum class Result { UNSAT, SAT, LIMIT };
  // SAT means that nothing in the menu excludes the signs in `model`.
  Result Refute(int64_t max_conflicts, bool verbose);

  // Puts to use a relation of the menu, and the leaf with this clause.
  void UseRelation(int id);
  void UseLeaf(const Leaf &leaf, const std::vector<Literal> &clause);
  // Whether the signs of the atoms in use satisfy the constraints in use.
  Result Solve(int64_t max_conflicts);

  // The constraints that the refutation uses, in order. The last one is the
  // empty clause.
  std::vector<int> UsedConstraints() const;

  const SolidType &type;
  Algebra algebra;
  // The views to use first, or all if empty.
  std::set<View> good_views;
  // The views where leaves may split. (Set this before adding leaves.)
  std::set<View> split_views;
  std::vector<Relation> relations;
  std::vector<Leaf> leaves;
  // Those in use.
  std::vector<Constraint> constraints;
  // The excluded signs of each atom.
  std::vector<int> excluded;
  int64_t num_conflicts = 0;
  // Conflicts between restarts, and how fast the activity decays.
  int restart_interval = 100;
  double decay = 0.95;
  // Whether to forget leaves that are of little use. They may come back.
  bool can_drop_leaves = false;
  // The proposed sign of each atom, as the set of the excluded signs.
  std::vector<int> model;

 private:
  // Prefer the signs of a random solid to which no leaf in use applies, if
  // there is one, or else of any.
  void PreferSolid();
  // Puts relations and leaves to use that the model violates.
  int AddViolated();
  void Activate(int atom);

  // For each view the quantities <N_t, u>, <N_t, d>, <N_t, N>, and for edges
  // <e, u> and <e, d>.
  struct ViewData {
    View view;
    std::vector<std::array<Quantity, 3>> facing;
    std::array<std::array<Quantity, 2>, NUM_EDGES> depth;
    std::vector<std::pair<int, int>> turns;
    // For views where leaves may split, <e x f, u> for edges e and f.
    std::vector<std::array<Quantity, NUM_EDGES>> rise;
  };

  // The facts that an explanation needs.
  struct Explanation {
    std::vector<Fact> facts;
    bool Has(Fact f) const;
    void Add(Fact f);
  };

  void GrowAtoms();
  int AddConstraint(Constraint c);
  void WatchClause(int c);
  bool IsTrue(Fact f) const { return (excluded[f / 3] >> (f % 3)) & 1; }
  void Assign(Fact f, int why);
  void Exclude(int atom, int signs, int why);
  bool Propagate();
  void PropagateRelation(int c);
  bool PropagateClause(int c, int atom);

  // The signs that were excluded when the trail had this length.
  int ExcludedBefore(int atom, int before) const;
  int TermExcluded(const Term &t, int before) const;
  void ExplainTerm(const Term &t, int signs, int before,
                   Explanation *why) const;
  // The facts before f from which the constraint implies it.
  Explanation Explain(Fact f) const;
  int UnitFor(Fact f);

  // The sign of the first nonzero one, or 0 if it isn't known.
  int LexSign(const Quantity *q, const int *scale, int n) const;
  void ExplainLex(const Quantity *q, const int *scale, int n, int sign,
                  Explanation *why) const;
  // The number of examples for which the facts are true.
  int Coverage(const Explanation &why) const;
  // Whether a leaf with this view applies to the model.
  bool LeafApplies(const ViewData &data, int turn, int tilt, Leaf *leaf,
                   Explanation *why);
  bool SplitApplies(const ViewData &data, const std::vector<int> &cycle,
                    Leaf *leaf, Explanation *why);

  // Learns from facts that the constraints exclude together. False if that's
  // a refutation.
  bool Learn(const std::vector<Fact> &facts, int constraint);
  void Backtrack(int new_level);
  void Bump(int atom);
  bool Decide();
  void Reduce();

  ArcFour rc;
  // Per fact.
  std::vector<int> position, level, reason, unit;
  std::vector<uint8_t> seen;
  // Per atom.
  std::vector<std::vector<int>> clause_watches, relation_watches;
  std::vector<double> activity;
  std::vector<int> phase;
  std::vector<uint8_t> active;
  std::set<std::pair<double, int>> order;

  std::vector<Fact> trail;
  std::vector<int> level_start;
  int head = 0;
  double bump = 1.0;
  int conflict_atom = -1;
  bool refuted = false;

  std::vector<std::vector<Term>> relation_terms;
  std::vector<int> relation_cost;
  std::vector<uint8_t> relation_used;
  const std::vector<Solid> &examples;
  // The signs of the atoms for the examples.
  std::vector<std::vector<uint8_t>> solids;
  // For each fact, the set of the examples for which it's true.
  std::vector<std::vector<uint64_t>> true_for;
  std::vector<ViewData> view_data;
  std::map<uint32_t, std::vector<int>> silhouettes;
  int num_leaf_rounds = 0;
  std::vector<int> relation_queue;
  std::vector<uint8_t> queued;
};

std::string FactString(const Algebra &algebra, Fact f);
std::string ClauseString(const Algebra &algebra, const Constraint &c);

#endif
