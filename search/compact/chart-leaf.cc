#include "chart-leaf.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <format>
#include <map>
#include <numeric>
#include <optional>
#include <vector>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "chart-certificate.h"
#include "chart-poly.h"
#include "chart.h"
#include "max-margin.h"
#include "vec3.h"

// Boxes with a smaller margin aren't closed.
static constexpr double MIN_MARGIN = 1e-8;
// Coefficients below this count as 0 in the linear program.
static constexpr double TINY = 1e-9;
// Parts of a solution below this fraction of the largest one are left out.
static constexpr double NEGLIGIBLE = 1e-6;
// For the exact solution: a margin above this means that all remaining
// inequalities can be strict.
static constexpr double STRICT_MARGIN = 2e-6;
static constexpr double DUAL_TOLERANCE = 1e-6;
static constexpr double EXACT_PERTURBATION = 1e-8;
static constexpr int MAX_REDUCTIONS = 40;
// The scales for rounding are 2^(i / 4). After the first one that works, some
// more are tried.
static constexpr int NUM_SCALES = 89;
static constexpr int MORE_SCALES = 8;
// Dropping a contact may make a witness larger by so much, if dropping more of
// them could pay.
static constexpr int COST_SLACK = 60;
static constexpr int CONTACT_COST = 16;

using FloatRow = std::vector<double>;
using RatRow = std::vector<BigRat>;

int WitnessCost(const Chart &chart, const ChartWitness &witness) {
  int cost = 0;
  for (const ChartContact &contact : witness.contacts) {
    cost += CONTACT_COST;
    for (int64_t x : contact.c) cost += (int)std::format("{}", x).size();
  }
  for (size_t g = 0; g < chart.multipliers.size(); g++) {
    cost += (int)std::format("{}", witness.multipliers[g]).size();
  }
  return cost;
}

// Two vectors for the same power of s aren't parallel. Then some direction
// isn't 0.
static bool Nontrivial(const ChartWitness &witness) {
  for (const ChartContact &x : witness.contacts) {
    for (const ChartContact &y : witness.contacts) {
      if (x.pair.power != y.pair.power) continue;
      for (int i = 0; i < 3; i++) {
        const int j = (i + 1) % 3;
        if (BigInt(x.c[i]) * y.c[j] != BigInt(x.c[j]) * y.c[i]) return true;
      }
    }
  }
  return false;
}

static double MaxAbs(const std::vector<double> &row) {
  double largest = 0.0;
  for (double x : row) largest = std::max(largest, std::abs(x));
  return largest;
}

static bool IsZeroRow(const RatRow &row) {
  for (const BigRat &x : row) {
    if (!BigRat::IsZero(x)) return false;
  }
  return true;
}

static std::vector<int> AllForces(const Chart &chart) {
  std::vector<int> all(chart.forces.size());
  std::iota(all.begin(), all.end(), 0);
  return all;
}

ChartLeafSearch::ChartLeafSearch(const Chart &chart, bool strict)
    : chart(chart), strict(strict) {
  for (const Poly &g : chart.multipliers) subtracted.push_back(Poly() - g);
  if (strict) subtracted.push_back(Poly() - chart.turn);
}

// The mean over eight views of the box of (v_j x n).c, plus the multipliers:
// about the size of the support function of the directions.
std::vector<double> ChartLeafSearch::Norm(const ChartBox &box,
                                          const Subset &subset) const {
  const double upper = box.lo[VAR_S] == 0.0 ? box.hi[VAR_S] : 1.0;
  std::vector<double> norm(3 * subset.size() + NumMultipliers(), 0.0);
  std::array<Vec3, 8> views;
  for (int corner = 0; corner < 8; corner++) {
    std::array<double, NUM_VARIABLES> x;
    for (int i = 0; i < NUM_VARIABLES; i++) {
      x[i] = (box.lo[i] + box.hi[i]) / 2.0;
    }
    x[VAR_S] = corner & 4 ? box.hi[VAR_S] : box.lo[VAR_S];
    x[VAR_X1] = corner & 1 ? box.hi[VAR_X1] : box.lo[VAR_X1];
    x[VAR_X2] = corner & 2 ? box.hi[VAR_X2] : box.lo[VAR_X2];
    for (int i = 0; i < 3; i++) views[corner][i] = chart.view[i].Eval(x);
  }

  for (int k = 0; k < (int)subset.size(); k++) {
    const Vec<BigRat> &v = chart.vertices[chart.forces[subset[k]].pair.outer];
    const Vec3 outer = {v[0].ToDouble(), v[1].ToDouble(), v[2].ToDouble()};
    for (int corner = 0; corner < 8; corner++) {
      const Vec3 y = Cross(outer, views[corner]);
      const double weight = (corner & 4 ? 0.25 / upper : 0.25) / 20.0;
      for (int i = 0; i < 3; i++) norm[3 * k + i] += weight * y[i];
    }
  }
  for (int g = 0; g < NumMultipliers(); g++) norm[3 * subset.size() + g] = 1.0;
  return norm;
}

// For each power of s and each coordinate, the sum of the vectors: which
// variables are in it. `forces` are indices, and `width` is the length of a
// row.
template<class T>
static std::vector<std::vector<T>> BalanceRows(
    const Chart &chart, const std::vector<int> &forces, size_t width) {
  std::vector<std::vector<T>> rows;
  for (int power = 0; power <= MAX_POWER; power++) {
    for (int i = 0; i < 3; i++) {
      std::vector<T> row(width, T(0));
      bool any = false;
      for (size_t k = 0; k < forces.size(); k++) {
        if (chart.forces[forces[k]].pair.power != power) continue;
        row[3 * k + i] = T(1);
        any = true;
      }
      if (any) rows.push_back(row);
    }
  }
  return rows;
}

bool ChartLeafSearch::SolveFloat(const ChartBox &box, const Subset &subset,
                                 MarginSolution *solution) {
  const int num_forces = (int)subset.size();
  const int num_z = 3 * num_forces + NumMultipliers();
  MarginProgram program;
  program.num_free = 3 * num_forces;

  // The coefficients of f. For each variable z_i, one value for each
  // coefficient.
  std::vector<std::vector<double>> value(num_z);
  for (int k = 0; k < num_forces; k++) {
    for (int i = 0; i < 3; i++) {
      Bernstein(chart.forces[subset[k]].value[i], chart.degree, box,
                &value[3 * k + i]);
    }
  }
  for (int g = 0; g < NumMultipliers(); g++) {
    Bernstein(subtracted[g], chart.degree, box, &value[3 * num_forces + g]);
  }
  const size_t num_coefficients = NumCoefficients(chart.degree);
  for (size_t index = 0; index < num_coefficients; index++) {
    FloatRow row(num_z);
    for (int i = 0; i < num_z; i++) row[i] = value[i][index];
    if (MaxAbs(row) < TINY) continue;
    for (double &x : row) {
      if (std::abs(x) < TINY) x = 0.0;
    }

    // Coefficients that have to vanish can't be positive.
    const Exponents e = CoefficientExponents(chart.degree, index);
    bool low = false;
    for (int i = 0; i < NUM_VARIABLES; i++) {
      if (box.lo[i] == 0.0 && e[i] < chart.vanishing[i]) low = true;
    }
    program.inequalities.push_back(row);
    program.weights.push_back(low ? 0.0 : 1.0);
  }

  // The supports.
  const size_t num_support = NumCoefficients(chart.support_degree);
  std::array<std::vector<double>, 3> support;
  for (int k = 0; k < num_forces; k++) {
    const Chart::Force &force = chart.forces[subset[k]];
    for (int j = 0; j < (int)chart.vertices.size(); j++) {
      if (j == force.pair.outer) continue;
      for (int i = 0; i < 3; i++) {
        Bernstein(force.support[j][i], chart.support_degree, box, &support[i]);
      }
      for (size_t index = 0; index < num_support; index++) {
        FloatRow row(num_z, 0.0);
        for (int i = 0; i < 3; i++) row[3 * k + i] = support[i][index];
        if (MaxAbs(row) < TINY) continue;
        for (double &x : row) {
          if (std::abs(x) < TINY) x = 0.0;
        }

        bool repeated = false;
        const int num_rows = (int)program.inequalities.size();
        for (int r = std::max(0, num_rows - (int)num_support); r < num_rows;
             r++) {
          if (program.weights[r] == 0.0 && program.inequalities[r] == row) {
            repeated = true;
          }
        }
        if (repeated) continue;
        program.inequalities.push_back(row);
        program.weights.push_back(0.0);
      }
    }
  }

  // |u|^2 needs a positive coefficient.
  if (strict) {
    FloatRow row(num_z, 0.0);
    row.back() = 1.0;
    program.inequalities.push_back(row);
    program.weights.push_back(1.0);
  }

  program.equalities = BalanceRows<double>(chart, subset, num_z);
  program.norm = Norm(box, subset);
  num_programs++;
  return solver.Solve(program, solution);
}

namespace {
// The inequalities and equalities for z with exact coefficients.
struct ExactProgram {
  int num_free = 0;
  int num_z = 0;
  std::vector<RatRow> inequalities;
  std::vector<RatRow> equalities;
  std::vector<double> norm;
};

// The equalities, solved for some of the z_i.
struct SolvedEqualities {
  // Fully reduced: row i has 1 at pivots[i], and the others have 0 there.
  std::vector<RatRow> rows;
  std::vector<int> pivots;

  explicit SolvedEqualities(const std::vector<RatRow> &equalities);

  // Replaces the values at the pivots by what the equalities demand.
  void Complete(RatRow *z) const;
};

// Gaussian elimination with floating point, for finding out which rows depend
// on the others.
struct FloatSpan {
  std::vector<FloatRow> rows;
  std::vector<int> pivots;

  void Reduce(FloatRow *row) const {
    for (size_t i = 0; i < rows.size(); i++) {
      const double f = (*row)[pivots[i]];
      if (f == 0.0) continue;
      for (size_t j = 0; j < row->size(); j++) (*row)[j] -= f * rows[i][j];
    }
  }

  void Add(FloatRow row) {
    Reduce(&row);
    int pivot = 0;
    for (int j = 0; j < (int)row.size(); j++) {
      if (std::abs(row[j]) > std::abs(row[pivot])) pivot = j;
    }
    if (std::abs(row[pivot]) < TINY) return;
    const double factor = 1.0 / row[pivot];
    for (double &x : row) x *= factor;
    for (FloatRow &other : rows) {
      const double f = other[pivot];
      if (f == 0.0) continue;
      for (size_t j = 0; j < row.size(); j++) other[j] -= f * row[j];
    }
    rows.push_back(row);
    pivots.push_back(pivot);
  }
};
}  // namespace

// Finds which inequalities of the program are equalities for all solutions,
// and moves them (also z_i >= 0). Then all the others can be strict, and
// `z` is a solution for which they are, by a margin.
static bool FindEqualities(ExactProgram *program, MaxMargin *solver,
                           int64_t *num_programs, std::vector<double> *z) {
  const int num_rows = (int)program->inequalities.size();
  const int num_bounds = program->num_z - program->num_free;

  // With numbers of similar size.
  std::vector<FloatRow> rows;
  for (const RatRow &exact : program->inequalities) {
    FloatRow row;
    for (const BigRat &x : exact) row.push_back(x.ToDouble());
    const double largest = MaxAbs(row);
    for (double &x : row) x /= largest;
    rows.push_back(row);
  }
  std::vector<FloatRow> balance;
  for (const RatRow &exact : program->equalities) {
    FloatRow row;
    for (const BigRat &x : exact) row.push_back(x.ToDouble());
    balance.push_back(row);
  }
  auto UnitRow = [&](int bound) {
    FloatRow row(program->num_z, 0.0);
    row[program->num_free + bound] = 1.0;
    return row;
  };

  std::vector<bool> is_equality(num_rows, false);
  std::vector<bool> is_zero(num_bounds, false);
  bool done = false;
  for (int round = 0; round < MAX_REDUCTIONS && !done; round++) {
    FloatSpan span;
    for (const FloatRow &row : balance) span.Add(row);
    for (int r = 0; r < num_rows; r++) {
      if (is_equality[r]) span.Add(rows[r]);
    }
    for (int g = 0; g < num_bounds; g++) {
      if (is_zero[g]) span.Add(UnitRow(g));
    }

    MarginProgram reduced;
    reduced.num_free = program->num_free;
    reduced.norm = program->norm;
    reduced.perturbation = EXACT_PERTURBATION;
    reduced.equalities = span.rows;
    std::vector<int> ids;
    for (int r = 0; r < num_rows; r++) {
      if (is_equality[r]) continue;
      // An inequality that follows from the equalities is one of them.
      FloatRow rest = rows[r];
      span.Reduce(&rest);
      if (MaxAbs(rest) < TINY) {
        is_equality[r] = true;
        continue;
      }
      reduced.inequalities.push_back(rows[r]);
      reduced.weights.push_back(1.0);
      ids.push_back(r);
    }

    MarginSolution solution;
    (*num_programs)++;
    if (!solver->Solve(reduced, &solution)) return false;
    if (solution.margin > STRICT_MARGIN) {
      *z = solution.z;
      done = true;
      break;
    }
    if (solution.margin < -DUAL_TOLERANCE) return false;

    // The margin is 0, and the dual solution proves it: the inequalities where
    // it is positive are equalities.
    bool progress = false;
    for (size_t i = 0; i < ids.size(); i++) {
      if (solution.dual[i] > DUAL_TOLERANCE) {
        is_equality[ids[i]] = true;
        progress = true;
      }
    }
    for (int g = 0; g < num_bounds; g++) {
      if (solution.dual[ids.size() + g] > DUAL_TOLERANCE && !is_zero[g]) {
        is_zero[g] = true;
        progress = true;
      }
    }
    if (!progress) return false;
  }
  if (!done) return false;

  for (int r = 0; r < num_rows; r++) {
    if (is_equality[r]) {
      program->equalities.push_back(program->inequalities[r]);
    }
  }
  for (int g = 0; g < num_bounds; g++) {
    if (!is_zero[g]) continue;
    RatRow row(program->num_z);
    row[program->num_free + g] = BigRat(1);
    program->equalities.push_back(row);
  }
  return true;
}

SolvedEqualities::SolvedEqualities(const std::vector<RatRow> &equalities) {
  // x -= f y
  auto Subtract = [](const BigRat &f, const RatRow &y, RatRow *x) {
    for (size_t j = 0; j < y.size(); j++) {
      if (!BigRat::IsZero(y[j])) (*x)[j] = (*x)[j] - f * y[j];
    }
  };

  for (RatRow row : equalities) {
    for (size_t i = 0; i < rows.size(); i++) {
      const BigRat f = row[pivots[i]];
      if (!BigRat::IsZero(f)) Subtract(f, rows[i], &row);
    }
    // The last entry, so that the first contacts are the free ones.
    int pivot = (int)row.size() - 1;
    while (pivot >= 0 && BigRat::IsZero(row[pivot])) pivot--;
    if (pivot < 0) continue;

    const BigRat factor = BigRat(1) / row[pivot];
    for (BigRat &x : row) x = x * factor;
    for (RatRow &other : rows) {
      const BigRat f = other[pivot];
      if (!BigRat::IsZero(f)) Subtract(f, row, &other);
    }
    rows.push_back(row);
    pivots.push_back(pivot);
  }
}

void SolvedEqualities::Complete(RatRow *z) const {
  for (int pivot : pivots) (*z)[pivot] = BigRat(0);
  std::vector<BigRat> values;
  for (const RatRow &row : rows) {
    BigRat sum;
    for (size_t j = 0; j < row.size(); j++) {
      if (BigRat::IsZero(row[j]) || BigRat::IsZero((*z)[j])) continue;
      sum = sum - row[j] * (*z)[j];
    }
    values.push_back(sum);
  }
  for (size_t i = 0; i < pivots.size(); i++) (*z)[pivots[i]] = values[i];
}

// Multiplies the numbers by a positive rational, so that they are integers
// without a common factor. Returns the factor.
static BigRat MakePrimitive(RatRow *row) {
  BigInt denominator(1), divisor(0);
  for (const BigRat &x : *row) {
    denominator = BigInt::LCM(denominator, x.Denominator());
  }
  for (BigRat &x : *row) {
    x = x * BigRat(denominator);
    divisor = BigInt::GCD(divisor, x.Numerator());
  }
  CHECK(BigInt::Sign(divisor) != 0) << "All numbers are 0.";
  for (BigRat &x : *row) x = x / BigRat(divisor);
  return BigRat(denominator, divisor);
}

namespace {
// Decides whether all inequalities hold for some z. They are multiplied by
// positive numbers first, so that they have small integers.
class InequalityTest {
 public:
  explicit InequalityTest(const std::vector<RatRow> &inequalities) {
    for (RatRow exact : inequalities) {
      MakePrimitive(&exact);
      Row &row = rows.emplace_back();
      for (int i = 0; i < (int)exact.size(); i++) {
        if (BigRat::IsZero(exact[i])) continue;
        row.terms.push_back({i, exact[i].Numerator(), exact[i].ToDouble()});
      }
    }
  }

  bool Satisfied(RatRow z) const {
    if (IsZeroRow(z)) return true;
    MakePrimitive(&z);
    std::vector<BigInt> integers;
    std::vector<double> approximate;
    for (const BigRat &x : z) {
      integers.push_back(x.Numerator());
      approximate.push_back(x.ToDouble());
    }

    // Most candidates are wrong by much.
    for (const Row &row : rows) {
      double sum = 0.0, size = 0.0;
      for (const Term &term : row.terms) {
        const double product = term.approximate * approximate[term.index];
        sum += product;
        size += std::abs(product);
      }
      if (sum < -1e-9 * size) return false;
    }
    for (const Row &row : rows) {
      BigInt sum(0);
      for (const Term &term : row.terms) {
        sum += term.coefficient * integers[term.index];
      }
      if (BigInt::Sign(sum) < 0) return false;
    }
    return true;
  }

 private:
  struct Term {
    int index = 0;
    BigInt coefficient;
    double approximate = 0.0;
  };
  struct Row {
    std::vector<Term> terms;
  };
  std::vector<Row> rows;
};
}  // namespace

std::optional<ChartWitness> ChartLeafSearch::Round(
    const ChartBox &box, const Subset &subset, const MarginSolution &solution,
    bool keep_all) {
  const double negligible = NEGLIGIBLE * MaxAbs(solution.z);
  std::vector<int> positions;
  std::vector<int> forces;
  for (int k = 0; k < (int)subset.size(); k++) {
    double largest = 0.0;
    for (int i = 0; i < 3; i++) {
      largest = std::max(largest, std::abs(solution.z[3 * k + i]));
    }
    if (keep_all || largest > negligible) {
      positions.push_back(k);
      forces.push_back(subset[k]);
    }
  }
  std::vector<int> used_multipliers;
  for (int g = 0; g < NumMultipliers(); g++) {
    const bool is_turn = strict && g + 1 == NumMultipliers();
    if (keep_all || is_turn ||
        solution.z[3 * subset.size() + g] > negligible) {
      used_multipliers.push_back(g);
    }
  }
  const int num_forces = (int)forces.size();
  const int num_z = 3 * num_forces + (int)used_multipliers.size();

  // The same program as in SolveFloat, but exact.
  ExactProgram program;
  program.num_free = 3 * num_forces;
  program.num_z = num_z;
  std::vector<std::vector<BigRat>> value;
  for (int k : forces) {
    for (const Poly &p : chart.forces[k].value) {
      value.push_back(BernsteinExact(p, chart.degree, box));
    }
  }
  for (int g : used_multipliers) {
    value.push_back(BernsteinExact(subtracted[g], chart.degree, box));
  }
  const size_t num_coefficients = NumCoefficients(chart.degree);
  for (size_t index = 0; index < num_coefficients; index++) {
    RatRow row;
    for (const std::vector<BigRat> &v : value) row.push_back(v[index]);
    if (!IsZeroRow(row)) program.inequalities.push_back(row);
  }
  const size_t num_support = NumCoefficients(chart.support_degree);
  for (int k = 0; k < num_forces; k++) {
    const Chart::Force &force = chart.forces[forces[k]];
    for (int j = 0; j < (int)chart.vertices.size(); j++) {
      if (j == force.pair.outer) continue;
      std::array<std::vector<BigRat>, 3> support;
      for (int i = 0; i < 3; i++) {
        support[i] =
          BernsteinExact(force.support[j][i], chart.support_degree, box);
      }
      std::vector<RatRow> rows;
      for (size_t index = 0; index < num_support; index++) {
        RatRow row(num_z);
        for (int i = 0; i < 3; i++) row[3 * k + i] = support[i][index];
        if (IsZeroRow(row)) continue;
        if (std::find(rows.begin(), rows.end(), row) != rows.end()) continue;
        rows.push_back(row);
      }
      program.inequalities.insert(program.inequalities.end(), rows.begin(),
                                  rows.end());
    }
  }
  if (strict) {
    RatRow row(num_z);
    row.back() = BigRat(1);
    program.inequalities.push_back(row);
  }
  program.equalities = BalanceRows<BigRat>(chart, forces, num_z);

  const std::vector<double> norm = Norm(box, subset);
  for (int k : positions) {
    for (int i = 0; i < 3; i++) program.norm.push_back(norm[3 * k + i]);
  }
  for (size_t g = 0; g < used_multipliers.size(); g++) {
    program.norm.push_back(1.0);
  }

  std::vector<double> z;
  if (!FindEqualities(&program, &solver, &num_programs, &z)) {
    return std::nullopt;
  }
  const SolvedEqualities solved(program.equalities);
  const InequalityTest test(program.inequalities);
  std::vector<bool> is_pivot(num_z, false);
  for (int pivot : solved.pivots) is_pivot[pivot] = true;
  const double largest = MaxAbs(z);

  std::optional<ChartWitness> best;
  int best_cost = 0, last_scale = NUM_SCALES;
  for (int i = 0; i < std::min(NUM_SCALES, last_scale); i++) {
    const double scale = std::exp2(i / 4.0);
    RatRow rounded(num_z);
    for (int j = 0; j < num_z; j++) {
      if (is_pivot[j]) continue;
      rounded[j] = BigRat((int64_t)std::llround(z[j] / largest * scale));
    }
    if (IsZeroRow(rounded)) continue;
    solved.Complete(&rounded);
    bool nonnegative = true;
    for (int j = program.num_free; j < num_z; j++) {
      if (BigRat::Sign(rounded[j]) < 0) nonnegative = false;
    }
    if (!nonnegative || !test.Satisfied(rounded)) continue;

    // The coefficient of |u|^2 isn't a part of the witness.
    BigRat turn;
    if (strict) {
      turn = rounded.back();
      rounded.pop_back();
    }
    // The multipliers for the true vertices.
    const BigRat unit = chart.unit;
    for (int j = program.num_free; j < (int)rounded.size(); j++) {
      rounded[j] = rounded[j] * unit;
    }
    if (IsZeroRow(rounded)) continue;
    const BigRat factor = MakePrimitive(&rounded);
    if (strict) {
      // It has to be at least 1, and then the inequality has to be true with
      // exactly 1. (It is, unless |u|^2 has a negative coefficient.)
      if (turn * factor * unit < 1) continue;
      RatRow exact = rounded;
      for (int j = program.num_free; j < (int)rounded.size(); j++) {
        exact[j] = exact[j] / unit;
      }
      exact.push_back(BigRat(1) / unit);
      if (!test.Satisfied(exact)) continue;
    }

    ChartWitness witness;
    bool fits = true;
    auto ToInt = [&fits](const BigRat &x) {
      const std::optional<int64_t> integer = x.Numerator().ToInt();
      if (!integer.has_value()) fits = false;
      return integer.value_or(0);
    };
    for (int k = 0; k < num_forces; k++) {
      ChartContact contact = {.pair = chart.forces[forces[k]].pair};
      for (int j = 0; j < 3; j++) contact.c[j] = ToInt(rounded[3 * k + j]);
      if (contact.c != Int3{0, 0, 0}) witness.contacts.push_back(contact);
    }
    for (size_t g = 0; g < used_multipliers.size(); g++) {
      if (used_multipliers[g] < (int)chart.multipliers.size()) {
        witness.multipliers[used_multipliers[g]] =
          ToInt(rounded[program.num_free + g]);
      }
    }
    if (!fits || !Nontrivial(witness)) continue;

    const int cost = WitnessCost(chart, witness);
    if (!best.has_value()) last_scale = i + MORE_SCALES + 1;
    if (!best.has_value() || cost < best_cost) {
      best = witness;
      best_cost = cost;
    }
  }
  return best;
}

ChartLeafSearch::Result ChartLeafSearch::CloseWith(const ChartBox &box,
                                                   const Subset &subset) {
  MarginSolution solution;
  if (!SolveFloat(box, subset, &solution)) return {.margin = -1e9};
  Result result = {.margin = solution.margin};
  if (!(solution.margin > MIN_MARGIN)) return result;

  double size = 0.0;
  for (size_t i = 0; i < 3 * subset.size(); i++) {
    size += solution.z[i] * solution.z[i];
  }
  if (!(size > 1e-14)) return result;

  result.witness = Round(box, subset, solution, false);
  if (!result.witness.has_value()) {
    result.witness = Round(box, subset, solution, true);
  }
  return result;
}

ChartLeafSearch::Result ChartLeafSearch::Close(const ChartBox &box) {
  return CloseWith(box, AllForces(chart));
}

ChartWitness ChartLeafSearch::Shorten(const ChartBox &box,
                                      const ChartWitness &witness) {
  auto Support = [this](const ChartWitness &w) {
    Subset subset;
    for (int k = 0; k < (int)chart.forces.size(); k++) {
      for (const ChartContact &contact : w.contacts) {
        if (contact.pair == chart.forces[k].pair) subset.push_back(k);
      }
    }
    return subset;
  };

  // Start with the given witness, and with the best ones for all contacts, for
  // those with weight 1, and for those of a vertex with itself.
  std::vector<ChartWitness> starts = {witness};
  Subset upright, own;
  for (int k = 0; k < (int)chart.forces.size(); k++) {
    const ForcePair &pair = chart.forces[k].pair;
    if (pair.power == 0) upright.push_back(k);
    if (pair.inner == pair.outer) own.push_back(k);
  }
  for (const Subset &subset : {AllForces(chart), upright, own}) {
    const std::optional<ChartWitness> start =
      CloseWith(box, subset).witness;
    if (start.has_value()) starts.push_back(start.value());
  }

  ChartWitness best = witness;
  int best_cost = WitnessCost(chart, witness);
  for (const ChartWitness &start : starts) {
    ChartWitness current = start;
    int current_cost = WitnessCost(chart, current);
    for (;;) {
      const Subset support = Support(current);
      if (support.size() <= 2) break;

      // Leave out the contact that makes the witness the smallest.
      std::optional<ChartWitness> next;
      int next_cost = 0;
      for (size_t i = 0; i < support.size(); i++) {
        Subset smaller = support;
        smaller.erase(smaller.begin() + i);
        const std::optional<ChartWitness> candidate =
          CloseWith(box, smaller).witness;
        if (!candidate.has_value()) continue;
        const int cost = WitnessCost(chart, candidate.value());
        if (!next.has_value() || cost < next_cost) {
          next = candidate;
          next_cost = cost;
        }
      }
      if (!next.has_value()) break;
      current = next.value();
      if (next_cost < best_cost) {
        best_cost = next_cost;
        best = current;
      }
      if (next_cost > current_cost + COST_SLACK) break;
      current_cost = next_cost;
    }
    if (WitnessCost(chart, start) < best_cost) {
      best_cost = WitnessCost(chart, start);
      best = start;
    }
  }
  return best;
}

bool TestChartLeaf(const Chart &chart, const ChartBox &box,
                   const ChartWitness &witness, bool strict) {
  if (!Nontrivial(witness)) return false;
  std::map<int, Vec<BigInt>> sums;
  for (const ChartContact &contact : witness.contacts) {
    auto [it, fresh] = sums.try_emplace(
        contact.pair.power, Vec<BigInt>{BigInt(0), BigInt(0), BigInt(0)});
    for (int i = 0; i < 3; i++) it->second[i] += contact.c[i];
  }
  for (const auto &[power, sum] : sums) {
    for (const BigInt &x : sum) {
      if (x != 0) return false;
    }
  }

  auto Nonnegative = [&box](const Poly &p, const Exponents &degree) {
    for (const BigRat &x : BernsteinExact(p, degree, box)) {
      if (BigRat::Sign(x) < 0) return false;
    }
    return true;
  };

  Poly difference;
  for (const ChartContact &contact : witness.contacts) {
    const Chart::Force *force = nullptr;
    for (const Chart::Force &f : chart.forces) {
      if (f.pair == contact.pair) force = &f;
    }
    if (force == nullptr) return false;
    const PolyVec c = ToPoly(contact.c);
    difference = difference + Dot(c, force->value);
    for (const PolyVec &support : force->support) {
      if (!Nonnegative(Dot(c, support), chart.support_degree)) return false;
    }
  }
  for (size_t g = 0; g < witness.multipliers.size(); g++) {
    const int64_t multiplier = witness.multipliers[g];
    if (multiplier == 0) continue;
    if (multiplier < 0 || g >= chart.multipliers.size()) return false;
    difference = difference -
      Poly(BigRat(multiplier) / chart.unit) * chart.multipliers[g];
  }
  if (strict) {
    difference = difference - Poly(BigRat(1) / chart.unit) * chart.turn;
  }
  return Nonnegative(difference, chart.degree);
}
