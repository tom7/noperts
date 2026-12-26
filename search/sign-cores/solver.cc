#include "solver.h"

#include <algorithm>
#include <array>
#include <bit>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <format>
#include <functional>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "algebra.h"
#include "base/logging.h"
#include "base/print.h"
#include "menu.h"
#include "random-solid.h"
#include "randutil.h"
#include "signs.h"
#include "solid-type.h"

static constexpr const char *SIGN_NAMES[] = {"-", "0", "+"};

std::string FactString(const Algebra &algebra, Fact f) {
  return std::format("{} != {}", algebra.AtomString(f / 3), SIGN_NAMES[f % 3]);
}

std::string ClauseString(const Algebra &algebra, const Constraint &c) {
  std::string s;
  for (const Literal &l : c.clause) {
    if (!s.empty()) s += " or ";
    s += algebra.AtomString(l.atom) + " in {";
    for (int i = 0; i < 3; i++)
      if ((l.signs >> i) & 1) s += SIGN_NAMES[i];
    s += "}";
  }
  return s;
}

bool Solver::Explanation::Has(Fact f) const {
  return std::find(facts.begin(), facts.end(), f) != facts.end();
}

void Solver::Explanation::Add(Fact f) {
  if (!Has(f)) facts.push_back(f);
}

Solver::Solver(const SolidType &type, const std::vector<Solid> &examples,
               uint64_t seed) :
  type(type), algebra(type), rc(seed), examples(examples) {
  rc.Discard(1024);
}

void Solver::GrowAtoms() {
  while (excluded.size() < algebra.atoms.size()) {
    excluded.push_back(0);
    for (int s = 0; s < 3; s++) {
      position.push_back(-1);
      level.push_back(-1);
      reason.push_back(-1);
      unit.push_back(-1);
      seen.push_back(0);
    }
    clause_watches.emplace_back();
    relation_watches.emplace_back();
    activity.push_back(RandDouble(&rc) * 1e-3);
    phase.push_back((rc.Byte() & 1) ? NEG : POS);
    active.push_back(0);
  }
}

int Solver::AddConstraint(Constraint c) {
  constraints.push_back(std::move(c));
  queued.push_back(0);
  return (int)constraints.size() - 1;
}

void Solver::Activate(int a) {
  if (active[a]) return;
  active[a] = 1;
  order.emplace(-activity[a], a);
  if (algebra.impossible[a])
    AddClause({{.atom = a, .signs = ALL_SIGNS & ~algebra.impossible[a]}});
}

void Solver::AddRelations(const std::vector<Relation> &rels, int cost) {
  for (const Relation &r : rels) {
    const std::vector<Term> terms = algebra.Terms(r);
    if (terms.empty()) continue;
    relations.push_back(r);
    relation_terms.push_back(terms);
    relation_cost.push_back(cost);
    relation_used.push_back(0);
  }
  GrowAtoms();
}

void Solver::UseRelation(int id) {
  if (relation_used[id]) return;
  relation_used[id] = 1;
  const std::vector<Term> &terms = relation_terms[id];
  const int c = AddConstraint(
      {.kind = Constraint::RELATION, .terms = terms, .id = id});
  std::vector<int> atoms;
  for (const Term &t : terms)
    for (int a : t.atoms)
      if (a >= 0) atoms.push_back(a);
  std::sort(atoms.begin(), atoms.end());
  atoms.erase(std::unique(atoms.begin(), atoms.end()), atoms.end());
  for (int a : atoms) {
    Activate(a);
    relation_watches[a].push_back(c);
  }
  relation_queue.push_back(c);
  queued[c] = 1;
}

void Solver::AddLeaves(const std::vector<Leaf> &ls) {
  std::map<View, std::vector<std::pair<int, int>>> by_view;
  for (const Leaf &l : ls)
    by_view[l.view].emplace_back(l.turn, l.tilt);
  for (const auto &[view, turns] : by_view) {
    ViewData data;
    data.view = view;
    data.turns = turns;
    const Functional along = view.Along();
    const Functional turned = view.Turned();
    for (int t = 0; t < type.NumFaces(); t++) {
      data.facing.push_back({algebra.Apply(along, NORMAL + t),
          algebra.Apply(turned, NORMAL + t),
          algebra.Dot(NORMAL + view.face, NORMAL + t)});
    }
    for (int e = 0; e < NUM_EDGES; e++)
      data.depth[e] = {algebra.Apply(along, e), algebra.Apply(turned, e)};
    if (split_views.contains(view)) {
      data.rise.resize(NUM_EDGES);
      for (int e = 0; e < NUM_EDGES; e++)
        for (int f = 0; f < NUM_EDGES; f++)
          data.rise[e][f] = view.b < 0 ? algebra.Det(e, f, view.a) :
            algebra.Wedge(e, f, view.a, view.b);
    }
    view_data.push_back(std::move(data));
  }
  GrowAtoms();
}

void Solver::AddClause(const std::vector<Literal> &clause) {
  GrowAtoms();
  for (const Literal &l : clause) Activate(l.atom);
  const int c = AddConstraint({.kind = Constraint::GIVEN, .clause = clause});
  WatchClause(c);
}

// The first two literals are watched.
void Solver::WatchClause(int c) {
  std::vector<Literal> &clause = constraints[c].clause;
  if (level_start.empty()) {
    // Some of the literals may be false already.
    std::stable_partition(clause.begin(), clause.end(), [&](const Literal &l) {
        return (l.signs & ~excluded[l.atom]) != 0;
      });
    if (clause.size() == 1 || !(clause[1].signs & ~excluded[clause[1].atom]))
      Exclude(clause[0].atom, ALL_SIGNS & ~clause[0].signs, c);
  }
  for (int i = 0; i < 2 && i < (int)clause.size(); i++)
    clause_watches[clause[i].atom].push_back(c);
}

void Solver::Assign(Fact f, int why) {
  const int a = f / 3;
  const int bit = 1 << (f % 3);
  if (excluded[a] & bit) return;
  excluded[a] |= bit;
  position[f] = trail.size();
  level[f] = level_start.size();
  reason[f] = why;
  trail.push_back(f);
  if (excluded[a] == ALL_SIGNS && conflict_atom < 0) conflict_atom = a;
}

void Solver::Exclude(int atom, int signs, int why) {
  for (int s = 0; s < 3; s++)
    if ((signs >> s) & 1) Assign(MakeFact(atom, s), why);
}

int Solver::ExcludedBefore(int atom, int before) const {
  int e = excluded[atom];
  for (int s = 0; s < 3; s++)
    if (((e >> s) & 1) && position[MakeFact(atom, s)] >= before) e &= ~(1 << s);
  return e;
}

int Solver::TermExcluded(const Term &t, int before) const {
  const auto &[a, b] = t.atoms;
  int e = ALL_SIGNS & ~POS;
  if (a >= 0) {
    e = ExcludedBefore(a, before);
    if (b == a) {
      e = ExcludedSquare(e);
    } else if (b >= 0) {
      e = ExcludedProduct(e, ExcludedBefore(b, before));
    }
  }
  return Scale(t.sign, e);
}

// The signs excluded for term j of the relation by the others.
static int ExcludedByOthers(const std::vector<int> &terms, int j) {
  int common = ALL_SIGNS;
  bool nonzero = false;
  for (int i = 0; i < (int)terms.size(); i++) {
    if (i == j) continue;
    common &= terms[i];
    if (terms[i] & ZERO) nonzero = true;
  }
  return ExcludedTerm(common, nonzero);
}

void Solver::PropagateRelation(int c) {
  const std::vector<Term> &terms = constraints[c].terms;
  std::vector<int> ex(terms.size());
  for (int i = 0; i < (int)terms.size(); i++)
    ex[i] = TermExcluded(terms[i], INT_MAX);
  for (int j = 0; j < (int)terms.size(); j++) {
    const auto &[a, b] = terms[j].atoms;
    if (a < 0) continue;
    const int e = Scale(terms[j].sign, ExcludedByOthers(ex, j));
    if (e == 0) continue;
    if (b < 0) {
      Exclude(a, e, c);
    } else if (a == b) {
      Exclude(a, ExcludedRoot(e), c);
    } else {
      const int ea = excluded[a];
      const int eb = excluded[b];
      Exclude(a, ExcludedFactor(e, eb), c);
      Exclude(b, ExcludedFactor(e, ea), c);
    }
    if (conflict_atom >= 0) return;
  }
}

// Returns true if the watch moved away.
bool Solver::PropagateClause(int c, int atom) {
  std::vector<Literal> &clause = constraints[c].clause;
  auto IsFalse = [&](const Literal &l) {
      return (l.signs & ~excluded[l.atom]) == 0;
    };
  auto IsSatisfied = [&](const Literal &l) {
      return ((ALL_SIGNS & ~l.signs) & ~excluded[l.atom]) == 0;
    };
  if (clause.size() == 1) {
    Exclude(clause[0].atom, ALL_SIGNS & ~clause[0].signs, c);
    return false;
  }
  if (clause[0].atom == atom) std::swap(clause[0], clause[1]);
  if (!IsFalse(clause[1]) || IsSatisfied(clause[0])) return false;
  for (int i = 2; i < (int)clause.size(); i++) {
    if (!IsFalse(clause[i])) {
      std::swap(clause[1], clause[i]);
      clause_watches[clause[1].atom].push_back(c);
      return true;
    }
  }
  Exclude(clause[0].atom, ALL_SIGNS & ~clause[0].signs, c);
  return false;
}

// False if there is a conflict.
bool Solver::Propagate() {
  while (conflict_atom < 0) {
    if (head < (int)trail.size()) {
      const int a = trail[head++] / 3;
      std::vector<int> &watches = clause_watches[a];
      int kept = 0;
      for (int i = 0; i < (int)watches.size(); i++) {
        const int c = watches[i];
        if (constraints[c].deleted) continue;
        if (conflict_atom >= 0 || !PropagateClause(c, a)) watches[kept++] = c;
      }
      watches.resize(kept);
      for (int c : relation_watches[a]) {
        if (!queued[c]) {
          queued[c] = 1;
          relation_queue.push_back(c);
        }
      }

    } else if (!relation_queue.empty()) {
      const int c = relation_queue.back();
      relation_queue.pop_back();
      queued[c] = 0;
      PropagateRelation(c);
    } else {
      return true;
    }
  }
  return false;
}

// Adds facts that show that the term has none of the signs.
void Solver::ExplainTerm(const Term &t, int signs, int before,
                         Explanation *why) const {
  const auto &[a, b] = t.atoms;
  if (a < 0) return;
  signs = Scale(t.sign, signs);
  if (b < 0 || a == b) {
    for (int s = -1; s <= 1; s++) {
      const int value = b < 0 ? s : s * s;
      if (signs & SignBit(value)) why->Add(MakeFact(a, s + 1));
    }
    return;
  }
  const int ea = ExcludedBefore(a, before);
  const int eb = ExcludedBefore(b, before);
  for (int s = -1; s <= 1; s++) {
    for (int r = -1; r <= 1; r++) {
      if (!(signs & SignBit(s * r))) continue;
      const Fact fa = MakeFact(a, s + 1);
      const Fact fb = MakeFact(b, r + 1);
      const bool can_a = ea & SignBit(s);
      const bool can_b = eb & SignBit(r);
      CHECK(can_a || can_b);
      if ((can_a && why->Has(fa)) || (can_b && why->Has(fb))) continue;
      if (!can_b) {
        why->Add(fa);
      } else if (!can_a) {
        why->Add(fb);
      } else {
        why->Add(std::pair(level[fa], position[fa]) <
                 std::pair(level[fb], position[fb]) ? fa : fb);
      }
    }
  }
}

Solver::Explanation Solver::Explain(Fact f) const {
  const int c = reason[f];
  CHECK(c >= 0);
  const Constraint &constraint = constraints[c];
  const int before = position[f];
  const int atom = f / 3;
  Explanation why;
  if (constraint.kind != Constraint::RELATION) {
    for (const Literal &l : constraint.clause) {
      if (l.atom == atom) continue;
      for (int s = 0; s < 3; s++)
        if ((l.signs >> s) & 1) why.Add(MakeFact(l.atom, s));
    }
    return why;
  }

  const std::vector<Term> &terms = constraint.terms;
  std::vector<int> ex(terms.size());
  for (int i = 0; i < (int)terms.size(); i++)
    ex[i] = TermExcluded(terms[i], before);
  for (int j = 0; j < (int)terms.size(); j++) {
    const Term &t = terms[j];
    if (t.atoms[0] != atom && t.atoms[1] != atom) continue;
    const int e = Scale(t.sign, ExcludedByOthers(ex, j));
    const int sign = f % 3 - 1;

    // The signs that this term must not have.
    int need = 0;
    Explanation attempt;
    const int other = t.atoms[0] == atom ? t.atoms[1] : t.atoms[0];
    if (other < 0) {
      need = SignBit(sign);
    } else if (other == atom) {
      need = SignBit(sign * sign);
    } else {
      const int eo = ExcludedBefore(other, before);
      for (int r = -1; r <= 1; r++)
        if (!(eo & SignBit(r))) need |= SignBit(sign * r);
      for (int r = -1; r <= 1; r++)
        if (!(need & SignBit(sign * r))) attempt.Add(MakeFact(other, r + 1));
    }
    if ((need & e) != need) continue;

    // Now from the other terms. If the term can't be negative, then because
    // no other term is positive.
    need = Scale(t.sign, need);
    int common = ALL_SIGNS;
    for (int i = 0; i < (int)terms.size(); i++)
      if (i != j) common &= ex[i];
    int direction = 0;
    if (need & NEG) direction |= POS;
    if (need & POS) direction |= NEG;
    if (direction == 0) direction = (common & NEG) ? NEG : POS;
    CHECK((common & direction) == direction);
    for (int i = 0; i < (int)terms.size(); i++)
      if (i != j) ExplainTerm(terms[i], direction, before, &attempt);
    if (need & ZERO) {
      int best = -1;
      size_t best_size = 0;
      for (int i = 0; i < (int)terms.size(); i++) {
        if (i == j || !(ex[i] & ZERO)) continue;
        Explanation more = attempt;
        ExplainTerm(terms[i], ZERO, before, &more);
        if (best < 0 || more.facts.size() < best_size) {
          best = i;
          best_size = more.facts.size();
        }
      }
      CHECK(best >= 0);
      ExplainTerm(terms[best], ZERO, before, &attempt);
    }
    return attempt;
  }
  LOG(FATAL) << "No explanation.";
}

// The constraint that says the fact, which doesn't depend on decisions.
int Solver::UnitFor(Fact f) {
  if (unit[f] >= 0) return unit[f];
  const Explanation why = Explain(f);
  std::vector<int> antecedents;
  for (Fact g : why.facts) antecedents.push_back(UnitFor(g));
  antecedents.push_back(reason[f]);
  unit[f] = AddConstraint(
      {.kind = Constraint::LEARNED,
       .clause = {{.atom = f / 3, .signs = ALL_SIGNS & ~(1 << (f % 3))}},
       .antecedents = antecedents});
  return unit[f];
}

int Solver::LexSign(const Quantity *q, const int *scale, int n) const {
  // The signs that are possible so far, if all the previous ones are zero.
  for (int sign : {1, -1}) {
    for (int i = 0; i < n; i++) {
      int e = ALL_SIGNS & ~ZERO;
      if (q[i].sign != 0) {
        const int base =
          q[i].atom < 0 ? (ALL_SIGNS & ~POS) : model[q[i].atom];
        e = Scale(q[i].sign * scale[i] * sign, base);
      }
      if (!(e & NEG)) break;
      if (e & ZERO) return sign;
    }
  }
  return 0;
}

void Solver::ExplainLex(const Quantity *q, const int *scale, int n, int sign,
                        Explanation *why) const {
  for (int i = 0; i < n; i++) {
    if (q[i].sign == 0) continue;
    const int s = q[i].sign * scale[i] * sign;
    if (q[i].atom < 0) {
      CHECK(s > 0);
      return;
    }
    const int e = Scale(s, model[q[i].atom]);
    CHECK(e & NEG);
    why->Add(MakeFact(q[i].atom, 1 - s));
    if (e & ZERO) {
      why->Add(MakeFact(q[i].atom, 1));
      return;
    }
  }
  LOG(FATAL) << "Not known.";
}

int Solver::Coverage(const Explanation &why) const {
  int count = 0;
  const int words = (solids.size() + 63) / 64;
  for (int i = 0; i < words; i++) {
    uint64_t both = ~uint64_t{0};
    for (Fact f : why.facts) both &= true_for[f][i];
    count += std::popcount(both);
  }
  return std::min(count, (int)solids.size());
}

bool Solver::LeafApplies(const ViewData &data, int turn, int tilt,
                         Leaf *leaf, Explanation *why) {
  *leaf = {.view = data.view, .turn = turn, .tilt = tilt};
  const int scale[3] = {1, turn, tilt};
  uint32_t front = 0;
  for (int t = 0; t < type.NumFaces(); t++) {
    const int s = LexSign(data.facing[t].data(), scale, 3);
    if (s == 0) return false;
    if (s > 0) front |= 1 << t;
  }
  const auto &[it, inserted] = silhouettes.try_emplace(front);
  if (inserted) it->second = type.Silhouette(front);
  const std::vector<int> &cycle = it->second;
  const int n = cycle.size();
  if (n < 3) return false;

  // above[i][j] if point i is known to be higher than point j.
  bool above[7][7] = {};
  for (int i = 0; i < n; i++) {
    for (int j = i + 1; j < n; j++) {
      const auto &[e, s] = EdgeIndex(cycle[i], cycle[j]);
      const int z = s * LexSign(data.depth[e].data(), scale, 2);
      if (z > 0) above[i][j] = true;
      if (z < 0) above[j][i] = true;
    }
  }

  // Four points in this order along the rim. The first and third can't both
  // be at least as high as the others, and neither can the others.
  auto Alternations = [&](const auto &f) {
      for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
          for (int k = j + 1; k < n; k++)
            for (int l = k + 1; l < n; l++)
              if (!f(i, j, k, l) || !f(j, k, l, i)) return false;
      return true;
    };
  const bool simple = Alternations([&](int i, int j, int k, int l) {
      return above[j][i] || above[j][k] || above[l][i] || above[l][k];
    });
  if (!simple && data.rise.empty()) return false;

  for (int t = 0; t < type.NumFaces(); t++)
    ExplainLex(data.facing[t].data(), scale, 3, ((front >> t) & 1) ? 1 : -1,
               why);
  if (!simple) return SplitApplies(data, cycle, leaf, why);

  Alternations([&](int i, int j, int k, int l) {
      const std::array<std::pair<int, int>, 4> ways =
        {{{j, i}, {j, k}, {l, i}, {l, k}}};
      Explanation best;
      std::pair<int, int> best_cost = {INT_MAX, INT_MAX};
      for (const auto &[p, q] : ways) {
        if (!above[p][q]) continue;
        const auto &[e, s] = EdgeIndex(cycle[p], cycle[q]);
        Explanation more = *why;
        ExplainLex(data.depth[e].data(), scale, 2, s, &more);
        const std::pair<int, int> cost = {-Coverage(more),
          (int)more.facts.size()};
        if (cost < best_cost) {
          best_cost = cost;
          best = more;
        }
      }
      *why = best;
      return true;
    });
  return true;
}

// For every other edge of the rim and each of its ends other than the corner,
// the height of the end above the corner and the rise along the edge, measured
// across the split edge, have the same product of their signs.
bool Solver::SplitApplies(const ViewData &data, const std::vector<int> &cycle,
                          Leaf *leaf, Explanation *why) {
  const int scale[2] = {1, leaf->turn};
  static constexpr int one[1] = {1};
  const int n = cycle.size();
  auto Next = [&](int i) { return (i + 1) % n; };
  bool found = false;
  Explanation best;
  std::pair<int, int> best_cost = {INT_MAX, INT_MAX};
  for (int a = 0; a < n; a++) {
    for (int c = 0; c < n; c++) {
      if (c == a || c == Next(a)) continue;
      const auto &[ea, sa] = EdgeIndex(cycle[Next(a)], cycle[a]);
      Explanation more = *why;
      int sign = 0;
      bool ok = true;
      for (int i = 0; ok && i < n; i++) {
        if (i == a) continue;
        const auto &[ei, si] = EdgeIndex(cycle[Next(i)], cycle[i]);
        const int rise = LexSign(&data.rise[ei][ea], one, 1);
        if (rise == 0) {
          ok = false;
          break;
        }
        ExplainLex(&data.rise[ei][ea], one, 1, rise, &more);
        for (int j : {i, Next(i)}) {
          if (j == c) continue;
          const auto &[ej, sj] = EdgeIndex(cycle[j], cycle[c]);
          const int height = LexSign(data.depth[ej].data(), scale, 2);
          const int product = height * sj * rise * si * sa;
          if (product == 0 || product == -sign) {
            ok = false;
            break;
          }
          sign = product;
          ExplainLex(data.depth[ej].data(), scale, 2, height, &more);
        }
      }
      if (!ok) continue;
      const std::pair<int, int> cost = {-Coverage(more),
        (int)more.facts.size()};
      if (cost < best_cost) {
        found = true;
        best_cost = cost;
        best = more;
        leaf->split_edge = cycle[a];
        leaf->split_corner = cycle[c];
      }
    }
  }
  if (found) *why = best;
  return found;
}

static std::vector<Literal> ClauseAgainst(std::vector<Fact> facts) {
  std::sort(facts.begin(), facts.end());
  std::vector<Literal> clause;
  for (Fact f : facts) {
    if (clause.empty() || clause.back().atom != f / 3)
      clause.push_back({.atom = f / 3, .signs = 0});
    clause.back().signs |= 1 << (f % 3);
  }
  return clause;
}

void Solver::UseLeaf(const Leaf &leaf, const std::vector<Literal> &clause) {
  GrowAtoms();
  for (const Literal &l : clause) Activate(l.atom);
  const int id = leaves.size();
  leaves.push_back(leaf);
  WatchClause(AddConstraint(
      {.kind = Constraint::LEAF, .clause = clause, .id = id}));
}

int Solver::AddViolated() {
  std::vector<std::pair<int, int>> violated;
  for (int i = 0; i < (int)relations.size(); i++) {
    if (relation_used[i]) continue;
    int common = ALL_SIGNS;
    bool nonzero = false;
    int cost = relation_cost[i];
    for (const Term &t : relation_terms[i]) {
      int e = ALL_SIGNS & ~POS;
      const auto &[a, b] = t.atoms;
      if (a >= 0) e = model[a];
      if (b >= 0) e = ExcludedProduct(e, model[b]);
      e = Scale(t.sign, e);
      common &= e;
      if (e & ZERO) nonzero = true;
      cost++;
      if (a >= 0 && !active[a]) cost += 3;
      if (b >= 0 && !active[b]) cost += 3;
    }
    if (nonzero && (common & (NEG | POS))) violated.emplace_back(cost, i);
  }
  // First what has no cost, then a leaf at a good view, then the rest. This way
  // the leaves are for choices of signs that are nearly possible.
  std::sort(violated.begin(), violated.end());
  auto Use = [&](bool all) {
      const int max_relations = all ? 2 : 10;
      int used = 0;
      for (const auto &[cost, id] : violated) {
        if (used == max_relations || (!all && cost >= HIGH_COST)) break;
        UseRelation(id);
        used++;
      }
      return used;
    };
  const int num_used = Use(false);
  if (num_used > 0) return num_used;

  // The one that covers the most examples, or else with few conditions.
  struct Found {
    int missed = 0;
    int num_facts = 0;
    Leaf leaf;
    std::vector<Literal> clause;
    auto operator<=>(const Found &) const = default;
  };
  std::optional<Found> good, bad;
  for (const ViewData &data : view_data) {
    for (const auto &[turn, tilt] : data.turns) {
      Explanation why;
      Leaf leaf;
      if (!LeafApplies(data, turn, tilt, &leaf, &why)) continue;
      Found f{
        .missed = (int)solids.size() - Coverage(why),
        .num_facts = (int)why.facts.size(),
        .leaf = leaf,
        .clause = ClauseAgainst(why.facts)};
      std::optional<Found> &best = good_views.empty() ||
        good_views.contains(data.view) ? good : bad;
      if (!best.has_value() || f < *best) best = std::move(f);
    }
  }
  // If only leaves were added for a while, then the signs may be impossible
  // because of another relation.
  if (!good.has_value() || ++num_leaf_rounds % max_leaf_rounds == 0)
    if (Use(true) > 0) return 1;
  if (!good.has_value()) good = std::move(bad);
  if (!good.has_value()) return 0;
  UseLeaf(good->leaf, good->clause);
  return 1;
}

void Solver::Bump(int atom) {
  order.erase({-activity[atom], atom});
  activity[atom] += bump;
  order.emplace(-activity[atom], atom);
}

void Solver::Backtrack(int new_level) {
  if ((int)level_start.size() <= new_level) return;
  const int start = level_start[new_level];
  while ((int)trail.size() > start) {
    const Fact f = trail.back();
    trail.pop_back();
    const int a = f / 3;
    const int allowed = ALL_SIGNS & ~excluded[a];
    if (std::has_single_bit((unsigned)allowed)) phase[a] = allowed;
    excluded[a] &= ~(1 << (f % 3));
    position[f] = -1;
    order.emplace(-activity[a], a);
  }
  level_start.resize(new_level);
  head = trail.size();
  conflict_atom = -1;
  for (int c : relation_queue) queued[c] = 0;
  relation_queue.clear();
}

bool Solver::Learn(const std::vector<Fact> &conflict, int constraint) {
  num_conflicts++;
  // Constraints with the position of what they imply.
  std::vector<std::pair<int, int>> used;
  std::vector<int> units;
  std::vector<Fact> marked;
  int top = 0;
  for (Fact f : conflict) top = std::max(top, level[f]);
  Backtrack(top);

  int open = 0;
  auto Mark = [&](Fact f) {
      if (seen[f]) return;
      seen[f] = 1;
      marked.push_back(f);
      Bump(f / 3);
      if (level[f] == 0) {
        units.push_back(UnitFor(f));
      } else if (level[f] == top) {
        open++;
      }
    };
  for (Fact f : conflict) Mark(f);
  used.emplace_back(INT_MAX, constraint);

  auto Resolve = [&](Fact f) {
      Constraint &c = constraints[reason[f]];
      c.activity += bump;
      used.emplace_back(position[f], reason[f]);
      return Explain(f);
    };

  std::vector<Fact> facts;
  if (top > 0) {
    for (int i = (int)trail.size() - 1; ; i--) {
      const Fact f = trail[i];
      if (!seen[f]) continue;
      open--;
      if (open == 0) {
        facts.push_back(f);
        break;
      }
      const Explanation why = Resolve(f);
      seen[f] = 2;
      for (Fact g : why.facts) Mark(g);
    }
    std::vector<Fact> rest;
    for (Fact f : marked)
      if (level[f] > 0 && level[f] < top) rest.push_back(f);
    // Leave out facts that follow from the others.
    std::sort(rest.begin(), rest.end(), [&](Fact f, Fact g) {
        return position[f] > position[g];
      });
    for (Fact f : rest) {
      bool redundant = false;
      if (reason[f] >= 0) {
        redundant = true;
        const Explanation why = Explain(f);
        for (Fact g : why.facts)
          if (seen[g] != 1 && level[g] != 0) redundant = false;
        if (redundant) {
          Resolve(f);
          for (Fact g : why.facts)
            if (level[g] == 0) Mark(g);
        }
      }
      if (!redundant) facts.push_back(f);
    }
  }
  for (Fact f : marked) seen[f] = 0;

  std::sort(used.begin(), used.end());
  std::vector<int> antecedents = units;
  for (const auto &[p, c] : used)
    if (antecedents.empty() || antecedents.back() != c)
      antecedents.push_back(c);

  int back = 0;
  std::vector<int> levels;
  for (int i = 0; i < (int)facts.size(); i++) {
    levels.push_back(level[facts[i]]);
    if (i > 0) back = std::max(back, level[facts[i]]);
  }
  std::sort(levels.begin(), levels.end());
  const int glue =
    std::unique(levels.begin(), levels.end()) - levels.begin();
  std::vector<Literal> clause = ClauseAgainst(facts);
  if (!facts.empty()) {
    // The fact to be refuted first, then one from the level we return to.
    auto Find = [&](int from, Fact f) {
        for (int i = from; i < (int)clause.size(); i++)
          if (clause[i].atom == f / 3) std::swap(clause[from], clause[i]);
      };
    Find(0, facts[0]);
    for (int i = 1; i < (int)facts.size(); i++) {
      if (level[facts[i]] == back && facts[i] / 3 != facts[0] / 3) {
        Find(1, facts[i]);
        break;
      }
    }
  }
  const int c = AddConstraint(
      {.kind = Constraint::LEARNED, .clause = clause,
       .antecedents = antecedents, .activity = bump, .glue = glue});
  if (clause.empty()) {
    refuted = true;
    return false;
  }
  Backtrack(back);
  WatchClause(c);
  Exclude(clause[0].atom, ALL_SIGNS & ~clause[0].signs, c);
  bump *= 1.0 / decay;
  if (bump > 1e100) {
    order.clear();
    for (int a = 0; a < (int)activity.size(); a++) {
      activity[a] *= 1e-100;
      order.emplace(-activity[a], a);
    }
    for (Constraint &k : constraints) k.activity *= 1e-100;
    bump *= 1e-100;
  }
  return true;
}

void Solver::PreferSolid() {
  while (solids.size() < examples.size()) {
    const Solid &solid = examples[solids.size()];
    std::vector<uint8_t> signs;
    for (const AtomKey &k : algebra.atoms) {
      const double v = solid.Value(k);
      signs.push_back(v < -1e-9 ? NEG : v > 1e-9 ? POS : ZERO);
    }
    solids.push_back(std::move(signs));
  }

  const int n = solids.size();
  const int start = rc.Word64() % n;
  for (Fact f = true_for.size(); f < 3 * (int)algebra.atoms.size(); f++) {
    std::vector<uint64_t> bits((n + 63) / 64, 0);
    for (int i = 0; i < n; i++)
      if (!(solids[i][f / 3] & (1 << (f % 3))))
        bits[i / 64] |= uint64_t{1} << (i % 64);
    true_for.push_back(std::move(bits));
  }

  int best = start;
  for (int i = 0; i < n; i++) {
    const std::vector<uint8_t> &signs = solids[(start + i) % n];
    bool ok = true;
    for (const Constraint &c : constraints) {
      if (c.kind != Constraint::LEAF && c.kind != Constraint::GIVEN) continue;
      bool satisfied = false;
      for (const Literal &l : c.clause)
        if (l.signs & signs[l.atom]) satisfied = true;
      if (!satisfied) {
        ok = false;
        break;
      }
    }
    if (ok) {
      best = (start + i) % n;
      break;
    }
  }
  for (int a = 0; a < (int)phase.size(); a++) phase[a] = solids[best][a];
}

bool Solver::Decide() {
  while (!order.empty()) {
    const int a = order.begin()->second;
    const int allowed = ALL_SIGNS & ~excluded[a];
    if (std::has_single_bit((unsigned)allowed)) {
      order.erase(order.begin());
      continue;
    }
    int others = allowed & ~phase[a];
    if (others == allowed) others &= ~(NEG | POS) | ((rc.Byte() & 1) ? NEG : POS);
    // Exclude zero first.
    const int choice = (others & ZERO) ? ZERO : (others & -others);
    level_start.push_back(trail.size());
    Assign(MakeFact(a, std::countr_zero((unsigned)choice)), -1);
    return true;
  }
  return false;
}

// Forgets half of the clauses that weren't useful.
void Solver::Reduce() {
  std::vector<int> candidates;
  for (int c = 0; c < (int)constraints.size(); c++) {
    Constraint &k = constraints[c];
    if (k.deleted || k.clause.size() < 3) continue;
    if (k.kind != Constraint::LEARNED &&
        !(k.kind == Constraint::LEAF && can_drop_leaves)) continue;
    if (k.kind == Constraint::LEARNED && k.glue <= 3) continue;
    bool in_use = false;
    for (int s = 0; s < 3; s++) {
      const Fact f = MakeFact(k.clause[0].atom, s);
      const Fact g = MakeFact(k.clause[1].atom, s);
      if (position[f] >= 0 && reason[f] == c) in_use = true;
      if (position[g] >= 0 && reason[g] == c) in_use = true;
    }
    if (!in_use) candidates.push_back(c);
  }
  std::sort(candidates.begin(), candidates.end(), [&](int a, int b) {
      return constraints[a].activity < constraints[b].activity;
    });
  for (int i = 0; i < (int)candidates.size() / 2; i++)
    constraints[candidates[i]].deleted = true;
}

Solver::Result Solver::Refute(int64_t max_conflicts, bool verbose) {
  PreferSolid();
  for (int round = 1; ; round++) {
    const Result result = Solve(max_conflicts);
    model.resize(excluded.size());
    for (int a = 0; a < (int)model.size(); a++) {
      const int allowed = ALL_SIGNS & ~excluded[a];
      model[a] = std::has_single_bit((unsigned)allowed) ? excluded[a] :
        ALL_SIGNS & ~phase[a];
    }
    if (verbose && (round % 20 == 0 || result != Result::SAT)) {
      int num_active = 0;
      for (uint8_t a : active) num_active += a;
      int num_relations = 0;
      for (uint8_t r : relation_used) num_relations += r;
      Print("{} rounds, {} conflicts, {} atoms, {} relations, {} leaves, "
            "{} facts at level 0\n",
            round, num_conflicts, num_active, num_relations, leaves.size(),
            level_start.empty() ? (int)trail.size() : level_start[0]);
      fflush(stdout);
    }
    if (result != Result::SAT) return result;
    Backtrack(0);
    if (AddViolated() == 0) return Result::SAT;
    PreferSolid();
  }
}

Solver::Result Solver::Solve(int64_t max_conflicts) {
  if (refuted) return Result::UNSAT;
  int64_t next_restart = num_conflicts + restart_interval;
  int64_t next_reduce = num_conflicts + 4000;
  int round = 0;
  auto Luby = [](int i) {
      for (;;) {
        const int k = std::bit_width((unsigned)i);
        if (i == (1 << k) - 1) return 1 << (k - 1);
        i -= (1 << (k - 1)) - 1;
      }
    };
  for (;;) {
    if (!Propagate()) {
      // The atom has no sign left. Start from the reason for the last fact,
      // since it's no news that the atom has one of the three signs.
      Fact last = MakeFact(conflict_atom, 0);
      for (int s = 1; s < 3; s++) {
        const Fact f = MakeFact(conflict_atom, s);
        if (position[f] > position[last]) last = f;
      }
      Explanation why = Explain(last);
      for (int s = 0; s < 3; s++)
        if (MakeFact(conflict_atom, s) != last)
          why.Add(MakeFact(conflict_atom, s));
      if (!Learn(why.facts, reason[last])) return Result::UNSAT;
      continue;
    }

    if (num_conflicts >= max_conflicts) return Result::LIMIT;
    if (num_conflicts >= next_restart) {
      round++;
      next_restart = num_conflicts + restart_interval * Luby(round);
      Backtrack(0);
    }
    if (num_conflicts >= next_reduce) {
      Reduce();
      next_reduce = num_conflicts + 4000 + 100 * round;
    }
    if (!Decide()) return Result::SAT;
  }
}

std::vector<int> Solver::UsedConstraints() const {
  std::vector<uint8_t> used(constraints.size(), 0);
  std::vector<int> result;
  // Constraints can come later than those that use them, so follow the
  // antecedents.
  const std::function<void(int)> Visit = [&](int c) {
      if (used[c]) return;
      used[c] = 1;
      for (int a : constraints[c].antecedents) Visit(a);
      result.push_back(c);
    };
  Visit((int)constraints.size() - 1);
  return result;
}
