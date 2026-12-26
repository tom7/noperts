#include "exact-leaf.h"

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <vector>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "chart.h"
#include "formulas.h"

// As in the Lean file: the constants of the polynomials have fewer digits.
static constexpr int BOUND_DIGITS = 16;

void SetDigits(Leaf *leaf) {
  uint64_t constant = 0, slope = 0;
  for (const auto &number : leaf->a) {
    for (int i = 0; i < NUM_LINEAR; i++) {
      // The range of n digits is [-2^(n - 1), 2^(n - 1)).
      const int64_t x = number[i];
      uint64_t &largest = i == 0 ? constant : slope;
      largest = std::max(largest, (uint64_t)(x < 0 ? -x - 1 : x));
    }
  }
  leaf->slope_digits = std::bit_width(slope) + 1;
  leaf->constant_digits =
    std::max(std::bit_width(constant) + 1, leaf->slope_digits + 1);
}

namespace {

// The weights 2^k (1 + y).
using Weights = std::array<BigInt, NUM_PARAMETERS>;

// The value of a polynomial times the powers of the weights for its degree.
struct Exact {
  Degree degree = {};
  BigInt value;
  // Null for a constant.
  const Weights *weights = nullptr;

  explicit Exact(int64_t constant) : value(constant) {}
  Exact(const Degree &degree, const BigInt &value, const Weights *weights) :
    degree(degree), value(value), weights(weights) {}

  BigInt Lifted(const Degree &to, const Weights *w) const {
    BigInt lifted = value;
    for (int i = 0; i < NUM_PARAMETERS; i++) {
      for (int j = degree[i]; j < to[i]; j++) lifted = lifted * (*w)[i];
    }
    return lifted;
  }

  template <class F>
  static Exact Combine(const Exact &a, const Exact &b, const F &f) {
    const Weights *w = a.weights != nullptr ? a.weights : b.weights;
    Degree degree;
    for (int i = 0; i < NUM_PARAMETERS; i++) {
      degree[i] = std::max(a.degree[i], b.degree[i]);
    }
    return Exact(degree, f(a.Lifted(degree, w), b.Lifted(degree, w)), w);
  }

  friend Exact operator+(const Exact &a, const Exact &b) {
    return Combine(a, b, [](const BigInt &x, const BigInt &y) {
      return x + y;
    });
  }
  friend Exact operator-(const Exact &a, const Exact &b) {
    return Combine(a, b, [](const BigInt &x, const BigInt &y) {
      return x - y;
    });
  }
  friend Exact operator*(const Exact &a, const Exact &b) {
    Degree degree;
    for (int i = 0; i < NUM_PARAMETERS; i++) {
      degree[i] = a.degree[i] + b.degree[i];
    }
    return Exact(degree, a.value * b.value,
                 a.weights != nullptr ? a.weights : b.weights);
  }
};

BigInt PowerOfTwo(int64_t exponent) {
  return BigInt::LeftShift(BigInt(1), exponent);
}

}  // namespace

bool LeafIsCorrect(const Chart &chart, const Box &box, const Leaf &leaf) {
  CHECK(leaf.slope_digits < leaf.constant_digits);
  int digit_bits = BOUND_DIGITS + 2 * leaf.constant_digits + 6;
  for (int i = 0; i < NUM_PARAMETERS; i++) {
    digit_bits += (box.level[i] + 1) * chart.degree[i];
  }

  // The digits for the different monomials are at different places.
  std::array<BigInt, NUM_PARAMETERS> y;
  int64_t num_digits = 1;
  for (int i = 0; i < NUM_PARAMETERS; i++) {
    y[i] = PowerOfTwo(digit_bits * num_digits);
    num_digits *= chart.degree[i] + 1;
  }

  Weights weights;
  // Twice the parameter in the box, from -1 to 1, times the weight.
  std::array<BigInt, NUM_PARAMETERS> tau;
  std::vector<Exact> x;
  for (int i = 0; i < NUM_PARAMETERS; i++) {
    const BigInt power = PowerOfTwo(box.level[i]);
    weights[i] = power * (y[i] + BigInt(1));
    tau[i] = power * (y[i] - BigInt(1));
    Degree degree = {};
    degree[i] = 1;
    const BigInt low(box.place[i]), high(box.place[i] + 1);
    x.emplace_back(degree, low + high * y[i], &weights);
  }

  std::vector<Exact> numbers;
  for (const auto &a : leaf.a) {
    BigInt sum(0);
    for (int term = 0; term < NUM_LINEAR; term++) {
      BigInt product(a[term]);
      for (int i = 0; i < NUM_PARAMETERS; i++) {
        product = product * (i + 1 == term ? tau[i] : weights[i]);
      }
      sum = sum + product;
    }
    numbers.emplace_back(Degree{1, 1, 1, 1}, sum, &weights);
  }

  const Four<Exact> parameters = {x[0], x[1], x[2], x[3]};
  const std::array<Exact, NUM_WITNESS> witness = {
    numbers[0], numbers[1], numbers[2], numbers[3], numbers[4],
    numbers[5], numbers[6], numbers[7], numbers[8]};

  // The leading binary digit of each digit.
  const BigInt mask = PowerOfTwo(digit_bits - 1) *
    BigInt::DivExact(PowerOfTwo(digit_bits * num_digits) - BigInt(1),
                     PowerOfTwo(digit_bits) - BigInt(1));
  // The coefficients must be at least those of this product.
  BigInt ones(1);
  for (int i = 0; i < NUM_PARAMETERS; i++) {
    for (int j = 0; j < chart.degree[i]; j++) ones = ones * (y[i] + BigInt(1));
  }
  const SevenFaces<Exact> solid(chart.family, parameters);
  for (const Inequality &inequality : chart.kinds[leaf.kind].inequalities) {
    const BigInt left =
      LeftSide(solid, parameters[3], witness, inequality).Lifted(chart.degree,
                                                                 &weights);
    const BigInt shifted = left - ones + mask;
    if (shifted < BigInt(0)) return false;
    if (BigInt::BitwiseAnd(shifted, mask) != mask) return false;
  }
  return true;
}
