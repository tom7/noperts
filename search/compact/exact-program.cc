#include "exact-program.h"

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <set>
#include <vector>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "max-margin.h"

// Coefficients below this count as 0.
static constexpr double TINY = 1e-9;
// A sum below this fraction of its terms counts as 0.
static constexpr double CANCELLED = 1e-12;
static constexpr double DUAL_TOLERANCE = 1e-6;
static constexpr int MAX_REDUCTIONS = 40;

using FloatRow = std::vector<double>;

double MaxAbs(const std::vector<double> &row) {
  double largest = 0.0;
  for (double x : row) largest = std::max(largest, std::abs(x));
  return largest;
}

bool IsZeroRow(const RatRow &row) {
  for (const BigRat &x : row) {
    if (!BigRat::IsZero(x)) return false;
  }
  return true;
}

static FloatRow ToFloat(const RatRow &exact) {
  FloatRow row;
  for (const BigRat &x : exact) row.push_back(x.ToDouble());
  return row;
}

// The row must not be 0.
static FloatRow Normalized(FloatRow row) {
  const double largest = MaxAbs(row);
  for (double &x : row) x /= largest;
  return row;
}

// Whether all rows are multiples of the first one.
static bool AreParallel(const std::vector<FloatRow> &rows) {
  auto Product = [](const FloatRow &x, const FloatRow &y) {
    double sum = 0.0;
    for (size_t j = 0; j < x.size(); j++) sum += x[j] * y[j];
    return sum;
  };
  for (const FloatRow &row : rows) {
    const double xy = Product(rows[0], row);
    const double xxyy = Product(rows[0], rows[0]) * Product(row, row);
    if (xy * xy < (1.0 - TINY) * xxyy) return false;
  }
  return true;
}

BigRat MakePrimitive(RatRow *row) {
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

bool FindEqualities(ExactProgram *program, MaxMargin *solver,
                    int64_t *num_programs, std::vector<double> *z,
                    std::set<std::set<int>> *irrational) {
  const int num_bounds = program->num_z - program->num_free;

  // With numbers of similar size. `parts` has the equations that hold if the
  // inequality is an equality.
  std::vector<FloatRow> rows;
  std::vector<std::vector<FloatRow>> parts;
  for (const RatRow &exact : program->inequalities) {
    rows.push_back(Normalized(ToFloat(exact)));
    parts.push_back({rows.back()});
  }
  for (const std::vector<RatRow> &exact : program->field_inequalities) {
    std::vector<FloatRow> &part = parts.emplace_back();
    FloatRow sum(program->num_z, 0.0), size(program->num_z, 0.0);
    double power = 1.0;
    for (const RatRow &row : exact) {
      const FloatRow x = ToFloat(row);
      for (int j = 0; j < program->num_z; j++) {
        sum[j] += power * x[j];
        size[j] += std::abs(power * x[j]);
      }
      if (!IsZeroRow(row)) part.push_back(Normalized(x));
      power *= program->theta;
    }
    // Without the errors from cancellation.
    for (int j = 0; j < program->num_z; j++) {
      if (std::abs(sum[j]) < CANCELLED * size[j]) sum[j] = 0.0;
    }
    rows.push_back(Normalized(sum));
  }
  const int num_rows = (int)rows.size();
  std::vector<FloatRow> balance;
  for (const RatRow &exact : program->equalities) {
    balance.push_back(Normalized(ToFloat(exact)));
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
      if (!is_equality[r]) continue;
      for (const FloatRow &row : parts[r]) span.Add(row);
    }
    for (int g = 0; g < num_bounds; g++) {
      if (is_zero[g]) span.Add(UnitRow(g));
    }

    MarginProgram reduced;
    reduced.num_free = program->num_free;
    reduced.norm = program->norm;
    reduced.perturbation = program->perturbation;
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
    if (solution.margin > program->strict_margin) {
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
        if (irrational != nullptr && !AreParallel(parts[ids[i]])) {
          std::set<int> variables;
          for (const FloatRow &row : parts[ids[i]]) {
            for (int j = 0; j < program->num_free; j++) {
              if (row[j] != 0.0) variables.insert(j);
            }
          }
          irrational->insert(variables);
        }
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

  const int num_rational = (int)program->inequalities.size();
  for (int r = 0; r < num_rows; r++) {
    if (!is_equality[r]) continue;
    if (r < num_rational) {
      program->equalities.push_back(program->inequalities[r]);
      continue;
    }
    for (const RatRow &row : program->field_inequalities[r - num_rational]) {
      if (!IsZeroRow(row)) program->equalities.push_back(row);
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

InequalityTest::InequalityTest(
    const std::vector<RatRow> &inequalities) {
  for (RatRow exact : inequalities) {
    MakePrimitive(&exact);
    Row &row = rows.emplace_back();
    for (int i = 0; i < (int)exact.size(); i++) {
      if (BigRat::IsZero(exact[i])) continue;
      row.terms.push_back({i, exact[i].Numerator(), exact[i].ToDouble()});
    }
  }
}

bool InequalityTest::Satisfied(RatRow z) const {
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
