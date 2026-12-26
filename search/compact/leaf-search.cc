#include "leaf-search.h"

#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <optional>
#include <utility>
#include <vector>

#include "box.h"
#include "certificate.h"
#include "exact-test.h"
#include "leaf-lp.h"
#include "solid.h"
#include "vec3.h"

// Margins outside of this range are errors of the solver.
static constexpr double MIN_MARGIN = 1e-9;
static constexpr double MAX_MARGIN = 1e6;

// The scales are 2^(i / 8) for the largest coordinate.
static constexpr int MIN_SCALE = 4;
static constexpr int MAX_SCALE = 100;
static double ScaleValue(int i) { return std::exp2(i / 8.0); }

// The sizes of the numbers that a leaf can have.
static constexpr double MAX_CONTACT = 32700.0;
static constexpr double MAX_MULTIPLIER = 30000.0;

// Up to this number of vertices, Improve tries all sets.
static constexpr int FEW_VERTICES = 8;
// Otherwise the sets with at most this number, among a limited number of
// vertices. (With 16 candidates the leaves are only 0.1 % smaller.)
static constexpr int SMALL_SUPPORT = 4;
static constexpr int MAX_CANDIDATES = 9;

// In larger sets of vertices, RemoveVertices takes the shortest vector away
// that can be removed, without comparing all of them.
static constexpr int LARGE_SUPPORT = 7;

static bool IsSmall(const Box &box) {
  for (const Interval &side : box.side) {
    if (side.hi - side.lo > UNIT / 512) return false;
  }
  return true;
}

static bool CanBeSplit(const Box &box) {
  for (const Interval &side : box.side) {
    if (side.hi - side.lo > 1) return true;
  }
  return false;
}

LeafSearch::LeafSearch(const Solid &solid) : solid(solid), lp(solid) {}

void LeafSearch::SetBox(const Box &new_box) {
  box = new_box;
  lp.SetBox(box);

  // The best line for the average length of the view.
  double length = 0.0;
  for (const auto &[p, q] : ViewCorners(solid, box)) {
    const Vec3 n = {1.0, p / (double)UNIT, q / (double)UNIT};
    length += std::sqrt(Dot(n, n)) / NUM_VIEW_CORNERS;
  }
  const int root = solid.flip_root;
  const double best = UNIT / (std::sqrt((double)root) * length);
  const double first = (double)SlopeValue(0, root);
  const double step = (double)SlopeValue(1, root) - first;
  slope = (int)std::clamp(std::lround((best - first) / step), 0L, 15L);
}

std::optional<Witness> LeafSearch::Round(
    const LeafSolution &solution, VertexSet support, int balance,
    double scale) const {
  Witness witness;
  witness.balance = balance;
  for (int s = 0; s < solid.NumVertices(); s++) {
    if (s == balance || !(support >> s & 1)) continue;
    Contact contact{.vertex = s};
    for (int i = 0; i < 3; i++) {
      const double x = scale * solution.c[s][i];
      if (!(std::abs(x) <= MAX_CONTACT)) return std::nullopt;
      contact.c[i] = std::lround(x);
    }
    if (contact.c != Int3{0, 0, 0}) witness.contacts.push_back(contact);
  }
  for (int64_t x : witness.BalanceVector()) {
    if (std::abs(x) > (int64_t)MAX_CONTACT) return std::nullopt;
  }

  bool any_multiplier = false;
  for (double m : solution.multipliers) {
    const double x = scale * m;
    if (!(std::abs(x) < MAX_MULTIPLIER)) return std::nullopt;
    witness.multipliers.push_back(std::lround(x));
    if (witness.multipliers.back() != 0) any_multiplier = true;
  }
  if (any_multiplier) {
    witness.slope = slope;
  } else {
    witness.multipliers.clear();
  }
  if (!any_multiplier && witness.contacts.empty()) return std::nullopt;
  return witness;
}

bool LeafSearch::Test(const Witness &witness) {
  num_tests++;
  return FitsFormat(witness) && Excludes(solid, box, witness);
}

void LeafSearch::Consider(const Witness &witness, Best *best) const {
  const int size = LeafSize(solid, witness);
  if (!best->witness.has_value() || size < best->size) {
    best->size = size;
    best->witness = witness;
  }
}

static double LargestCoordinate(const Vec3 &c) {
  return std::max(std::abs(c[0]), std::max(std::abs(c[1]), std::abs(c[2])));
}

static double LargestCoordinate(const LeafSolution &solution) {
  double largest = 0.0;
  for (const Vec3 &c : solution.c) {
    largest = std::max(largest, LargestCoordinate(c));
  }
  return largest;
}

// The vertex with the longest vector.
static int LongestVector(const LeafSolution &solution) {
  int longest = 0;
  for (int s = 1; s < (int)solution.c.size(); s++) {
    if (Dot(solution.c[s], solution.c[s]) >
        Dot(solution.c[longest], solution.c[longest])) {
      longest = s;
    }
  }
  return longest;
}

void LeafSearch::RoundSimply(const LeafSolution &solution, Best *best) {
  const double largest_contact = LargestCoordinate(solution);
  double largest = 0.0;
  for (double m : solution.multipliers) {
    largest = std::max(largest, std::abs(m));
  }
  // If there are no contacts, the box is outside of the cell.
  const bool has_contacts =
    largest_contact > 1e-6 * (largest_contact + largest);
  if (has_contacts) largest = std::max(largest, largest_contact);
  const VertexSet support = has_contacts ? lp.RelevantVertices() : 0;
  const int balance =
    has_contacts ? LongestVector(solution) : solid.NumVertices() - 1;

  for (int e = 2; e <= 14; e++) {
    for (double factor : {1.0, 1.45}) {
      const std::optional<Witness> witness =
        Round(solution, support, balance, factor * (1 << e) / largest);
      if (witness.has_value() && Test(witness.value())) {
        Consider(witness.value(), best);
        return;
      }
    }
  }
}

static VertexSet UsedVertices(const LeafSolution &solution) {
  VertexSet used = 0;
  for (int s = 0; s < (int)solution.c.size(); s++) {
    if (solution.c[s] != Vec3{0.0, 0.0, 0.0}) used |= SingleVertex(s);
  }
  return used;
}

void LeafSearch::RemoveVertices(bool with_multipliers,
                                const LeafSolution &start, Best *best) {
  LeafSolution solution = start;
  VertexSet support = UsedVertices(solution);

  for (;;) {
    const double largest = LargestCoordinate(solution);
    if (largest < 1e-7) return;

    // Find the least scale that works, assuming that all larger ones work.
    const int balance = LongestVector(solution);
    int fails = MIN_SCALE - 1, works = MAX_SCALE + 1;
    std::optional<Witness> smallest;
    while (works - fails > 1) {
      const int middle = (fails + works) / 2;
      std::optional<Witness> witness =
        Round(solution, support, balance, ScaleValue(middle) / largest);
      if (witness.has_value() && !witness->contacts.empty() &&
          Test(witness.value())) {
        works = middle;
        smallest = std::move(witness);
      } else {
        fails = middle;
      }
    }
    if (smallest.has_value()) Consider(smallest.value(), best);

    // Remove the vertex that is needed least.
    if (NumVerticesIn(support) <= 2) return;
    std::vector<int> candidates;
    for (int s = 0; s < solid.NumVertices(); s++) {
      if (support >> s & 1) candidates.push_back(s);
    }
    const bool take_first = candidates.size() > LARGE_SUPPORT;
    if (take_first) {
      std::stable_sort(candidates.begin(), candidates.end(),
                       [&](int a, int b) {
        return Dot(solution.c[a], solution.c[a]) <
          Dot(solution.c[b], solution.c[b]);
      });
    }

    LeafSolution next{.margin = MIN_MARGIN};
    VertexSet next_support = 0;
    for (int s : candidates) {
      if (take_first && next_support != 0) break;
      const VertexSet without = support & ~SingleVertex(s);
      LeafSolution candidate;
      if (lp.Solve(without, with_multipliers, next.margin, &candidate) &&
          candidate.margin < MAX_MARGIN) {
        next = std::move(candidate);
        next_support = without;
      }
    }
    if (next_support == 0) return;
    support = next_support;
    solution = std::move(next);
  }
}

// By the true margin, if it is positive.
static bool IsBetter(const LeafSolution &a, const LeafSolution &b) {
  const double ma = std::max(a.true_margin, 0.0);
  const double mb = std::max(b.true_margin, 0.0);
  return ma > mb || (ma == mb && a.margin > b.margin);
}

std::optional<Witness> LeafSearch::TryHard(bool with_multipliers) {
  static constexpr int NUM_SCALES = 3000;
  SetBox(Box{box});
  for (bool all_lists : {false, true}) {
    if (all_lists) {
      if (solid.other_lists.empty()) break;
      lp.UseAllLists();
    }

    // With all vertices at once, the program converges slowly.
    VertexSet support = lp.RelevantVertices();
    LeafSolution start;
    lp.SetLargestCoordinate(0.5);
    if (lp.SolveRelevant(with_multipliers, MIN_MARGIN, &start) &&
        start.true_margin > 0.0) {
      support = UsedVertices(start);
      // The first step removes a vertex.
      const VertexSet others = lp.RelevantVertices() & ~support;
      if (others != 0) support |= others & -others;
    }
    while (NumVerticesIn(support) > 2) {
      LeafSolution best;
      VertexSet best_support = 0;
      for (int s = 0; s < solid.NumVertices(); s++) {
        if (!HasVertex(support, s)) continue;
        const VertexSet without = support & ~SingleVertex(s);
        LeafSolution solution;
        for (double largest : {0.5, 0.1}) {
          lp.SetLargestCoordinate(largest);
          if (lp.Solve(without, with_multipliers, MIN_MARGIN, &solution)) {
            if (solution.margin < MAX_MARGIN &&
                (best_support == 0 || IsBetter(solution, best))) {
              best = std::move(solution);
              best_support = without;
            }
            break;
          }
        }
      }
      if (best_support == 0) break;
      support = best_support;
      if (NumVerticesIn(support) > MAX_STORED_CONTACTS + 1) continue;

      const double largest = LargestCoordinate(best);
      for (int i = 0; i < NUM_SCALES; i++) {
        const double scale = MAX_CONTACT / largest * std::exp2(-i / 1500.0);
        for (int s = 0; s < solid.NumVertices(); s++) {
          if (!HasVertex(support, s)) continue;
          std::optional<Witness> witness = Round(best, support, s, scale);
          if (witness.has_value() && Test(witness.value())) return witness;
        }
      }
    }
  }
  return std::nullopt;
}

LeafSearch::Result LeafSearch::Close(const Box &new_box, bool only_close) {
  Result result = TryClose(new_box, only_close);
  if (!result.witness.has_value() && !CanBeSplit(box)) {
    result.witness = TryHard(false);
    if (!result.witness.has_value() && lp.HasMultipliers()) {
      result.witness = TryHard(true);
    }
  }
  return result;
}

LeafSearch::Result LeafSearch::TryClose(const Box &new_box, bool only_close) {
  SetBox(new_box);
  Result result;

  const bool multipliers = lp.HasMultipliers();
  LeafSolution solution;
  if (!lp.SolveRelevant(multipliers, -1e9, &solution)) {
    // With bounds for the coordinates, there are fewer numerical problems.
    lp.SetLargestCoordinate(0.5);
    if (!lp.SolveRelevant(multipliers, -1e9, &solution)) {
      result.solver_failed = true;
      result.margin = -1.0;
      return result;
    }
  }
  result.margin = solution.margin;
  result.true_margin = solution.true_margin;
  result.solver_failed = !solution.optimal;
  if (!(solution.margin > MIN_MARGIN && solution.margin < MAX_MARGIN)) {
    return result;
  }

  Best best;
  RoundSimply(solution, &best);
  for (double largest : {0.5, 0.1}) {
    if (best.witness.has_value()) break;
    lp.SetLargestCoordinate(largest);
    LeafSolution smaller;
    if (!lp.SolveRelevant(multipliers, MIN_MARGIN, &smaller)) {
      break;
    }
    solution = std::move(smaller);
    RoundSimply(solution, &best);
  }
  // Perhaps the witness was only wrong for the other lists of vertices. They
  // are close together, so this only happens in small boxes.
  if (!best.witness.has_value() && !solid.other_lists.empty() &&
      IsSmall(box)) {
    lp.UseAllLists();
    for (double largest : {LeafLP::LARGEST_COORDINATE, 0.5, 0.1}) {
      lp.SetLargestCoordinate(largest);
      LeafSolution all;
      if (!lp.SolveRelevant(multipliers, MIN_MARGIN, &all) ||
          !(all.margin < MAX_MARGIN)) {
        continue;
      }
      solution = std::move(all);
      RoundSimply(solution, &best);
      if (best.witness.has_value()) break;
    }
  }
  // Without contacts, nothing is smaller.
  if (best.witness.has_value() &&
      (only_close || best.witness->contacts.empty())) {
    result.witness = best.witness;
    return result;
  }

  Best small;
  if (multipliers) {
    LeafSolution without;
    if (lp.SolveRelevant(false, MIN_MARGIN, &without) &&
        without.margin < MAX_MARGIN) {
      RemoveVertices(false, without, &small);
    }
  }
  if (!small.witness.has_value()) {
    RemoveVertices(multipliers, solution, &small);
  }
  if (small.witness.has_value()) Consider(small.witness.value(), &best);
  result.witness = best.witness;
  return result;
}

void LeafSearch::TryScales(const LeafSolution &solution, VertexSet support,
                           Best *best) {
  const double largest = LargestCoordinate(solution);
  if (largest < 1e-7) return;

  for (int balance = 0; balance < solid.NumVertices(); balance++) {
    if (!(support >> balance & 1)) continue;
    for (int i = MIN_SCALE; i <= MAX_SCALE; i++) {
      const std::optional<Witness> witness =
        Round(solution, support, balance, ScaleValue(i) / largest);
      if (!witness.has_value() || witness->contacts.empty()) continue;
      const int size = LeafSize(solid, witness.value());
      // A larger scale can give a smaller leaf, if a multiplier is rounded
      // down to a power of 2; but not much smaller.
      if (size > best->size + 30) break;
      if (size < best->size && Test(witness.value())) {
        Consider(witness.value(), best);
        break;
      }
    }
  }
}

void LeafSearch::TryAllSupports(bool with_multipliers, Best *best) {
  const int num = solid.NumVertices();
  const uint32_t all = (uint32_t{1} << num) - 1;
  // A set can only work if the larger ones do.
  std::vector<bool> works(all + 1, false);
  for (int size = num; size >= 2; size--) {
    for (uint32_t support = 0; support <= all; support++) {
      if (NumVerticesIn(support) != size) continue;
      bool possible = support == all;
      for (int s = 0; s < num && !possible; s++) {
        possible = !(support >> s & 1) && works[support | uint32_t{1} << s];
      }
      LeafSolution solution;
      if (!possible ||
          !lp.Solve(support, with_multipliers, MIN_MARGIN, &solution) ||
          !(solution.margin < MAX_MARGIN)) {
        continue;
      }
      works[support] = true;
      TryScales(solution, support, best);
    }
  }
}

void LeafSearch::TrySmallSupports(bool with_multipliers, Best *best) {
  LeafSolution solution;
  if (!lp.SolveRelevant(with_multipliers, MIN_MARGIN,
                &solution)) {
    return;
  }

  // Prefer the vertices with the longest vectors in the best solution.
  std::vector<int> candidates;
  for (int s = 0; s < solid.NumVertices(); s++) {
    if (lp.RelevantVertices() >> s & 1) candidates.push_back(s);
  }
  std::stable_sort(candidates.begin(), candidates.end(), [&](int a, int b) {
    return Dot(solution.c[a], solution.c[a]) >
      Dot(solution.c[b], solution.c[b]);
  });
  if (candidates.size() > MAX_CANDIDATES) candidates.resize(MAX_CANDIDATES);

  const uint32_t all = (uint32_t{1} << candidates.size()) - 1;
  for (int size = 2; size <= SMALL_SUPPORT; size++) {
    for (uint32_t subset = 0; subset <= all; subset++) {
      if (std::popcount(subset) != size) continue;
      VertexSet support = 0;
      for (int i = 0; i < (int)candidates.size(); i++) {
        if (subset >> i & 1) support |= SingleVertex(candidates[i]);
      }
      LeafSolution small;
      if (lp.Solve(support, with_multipliers, MIN_MARGIN, &small) &&
          small.margin < MAX_MARGIN) {
        TryScales(small, support, best);
      }
    }
  }
}

Witness LeafSearch::Improve(const Box &new_box, const Witness &witness) {
  if (witness.contacts.empty()) return witness;

  SetBox(new_box);
  Best best;
  Consider(witness, &best);
  for (bool with_multipliers : {false, true}) {
    if (with_multipliers && !lp.HasMultipliers()) continue;
    if (solid.NumVertices() <= FEW_VERTICES) {
      TryAllSupports(with_multipliers, &best);
    } else {
      TrySmallSupports(with_multipliers, &best);
    }
  }
  return best.witness.value();
}
