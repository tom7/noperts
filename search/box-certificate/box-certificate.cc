#include "box-certificate.h"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <format>
#include <limits>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "util.h"

// A leaf needs sum lambda_i g_i >= MARGIN * p with multipliers of sum 1, for
// g_i scaled so that the largest Bernstein coefficient is 1.
static constexpr double MARGIN = 1e-3;

// Errors of the floating-point arithmetic. Lean makes the exact test.
static constexpr double EPSILON = 1e-9;
static constexpr double ROUNDING = 1e-12;

// The estimate of the number of leaves of a box that isn't one: at least 2,
// and more if it is far from being one.
static constexpr double FAR_WEIGHT = 20.0;
static constexpr double FAR_MAX = 0.3;

// Of the Lean file.
static constexpr int LINE_LENGTH = 150;

Poly::Poly(int64_t constant) {
  if (constant != 0) terms[Exponents{}] = constant;
}

Poly Poly::Var(int i) {
  Exponents e = {};
  e[i] = 1;
  Poly p;
  p.terms[e] = 1;
  return p;
}

Poly operator+(const Poly &a, const Poly &b) {
  Poly sum = a;
  for (const auto &[e, c] : b.terms) {
    sum.terms[e] += c;
    if (sum.terms[e] == 0) sum.terms.erase(e);
  }
  return sum;
}

Poly operator*(const Poly &a, const Poly &b) {
  Poly product;
  for (const auto &[ea, ca] : a.terms) {
    for (const auto &[eb, cb] : b.terms) {
      Exponents e = {};
      for (int i = 0; i < NUM_VARS; i++) e[i] = ea[i] + eb[i];
      product.terms[e] += ca * cb;
      if (product.terms[e] == 0) product.terms.erase(e);
    }
  }
  return product;
}

Poly operator-(const Poly &a, const Poly &b) {
  return a + Poly(-1) * b;
}

namespace {

// Bernstein coefficients of a polynomial on a box.
using Tensor = std::vector<double>;

struct LeafTest {
  // The largest m with sum lambda_i g_i - MARGIN * p >= m. A leaf if m >= 0.
  double value = 0.0;
  std::vector<double> lambda;
};

struct Search {
  // The degree of each polynomial, and the largest one.
  std::vector<Exponents> degrees;
  Exponents degree = {};
  // The distance of coefficients that differ by 1 in the exponent.
  Exponents stride = {};
  int size = 1;

  explicit Search(const std::vector<Poly> &polys) {
    for (const Poly &p : polys) {
      Exponents d = {};
      for (const auto &[e, c] : p.terms) {
        for (int i = 0; i < NUM_VARS; i++) d[i] = std::max(d[i], e[i]);
      }
      for (int i = 0; i < NUM_VARS; i++) degree[i] = std::max(degree[i], d[i]);
      degrees.push_back(d);
    }
    for (int i = 0; i < NUM_VARS; i++) {
      stride[i] = size;
      size *= degree[i] + 1;
    }
  }

  // Calls f(start, stride, degree) for each line of the tensor along var.
  template<class F>
  void ForLines(int var, const F &f) const {
    const int n = degree[var];
    for (int i = 0; i < size; i++) {
      if ((i / stride[var]) % (n + 1) == 0) f(i, stride[var], n);
    }
  }

  // On the box [0, 1]^5.
  Tensor Bernstein(const Poly &p) const {
    Tensor t(size, 0.0);
    for (const auto &[e, c] : p.terms) {
      int index = 0;
      for (int i = 0; i < NUM_VARS; i++) index += e[i] * stride[i];
      t[index] = (double)c;
    }

    for (int var = 0; var < NUM_VARS; var++) {
      ForLines(var, [&t](int start, int step, int n) {
        std::vector<double> power(n + 1, 0.0);
        for (int j = 0; j <= n; j++) power[j] = t[start + j * step];
        for (int j = 0; j <= n; j++) {
          // binomial(j, l) / binomial(n, l)
          double ratio = 1.0;
          double sum = 0.0;
          for (int l = 0; l <= j; l++) {
            sum += ratio * power[l];
            if (l < n) ratio *= (double)(j - l) / (n - l);
          }
          t[start + j * step] = sum;
        }
      });
    }
    return t;
  }

  // De Casteljau's algorithm.
  std::pair<Tensor, Tensor> Split(const Tensor &t, int var) const {
    Tensor left = t, right = t;
    ForLines(var, [&](int start, int step, int n) {
      std::vector<double> c(n + 1, 0.0);
      for (int j = 0; j <= n; j++) c[j] = t[start + j * step];
      for (int l = 0; l <= n; l++) {
        left[start + l * step] = c[0];
        right[start + (n - l) * step] = c[n - l];
        for (int j = 0; j < n - l; j++) c[j] = (c[j] + c[j + 1]) / 2.0;
      }
    });
    return std::make_pair(std::move(left), std::move(right));
  }

  // The Bernstein coefficients of the same polynomial in the lower degree d.
  // The others stay in the tensor.
  void LowerDegree(const Exponents &d, Tensor *t) const {
    for (int var = 0; var < NUM_VARS; var++) {
      ForLines(var, [&](int start, int step, int n) {
        for (int k = n; k > d[var]; k--) {
          for (int j = 1; j < k; j++) {
            double &c = (*t)[start + j * step];
            c = (k * c - j * (*t)[start + (j - 1) * step]) / (k - j);
          }
          (*t)[start + k * step] = 0.0;
        }
      });
    }
  }
};

// The tensors of g_1, ..., g_n and p on a box.
using Box = std::vector<Tensor>;

std::pair<Box, Box> SplitBox(const Search &search, const Box &box, int var) {
  Box left, right;
  for (const Tensor &t : box) {
    auto [l, r] = search.Split(t, var);
    left.push_back(std::move(l));
    right.push_back(std::move(r));
  }
  return std::make_pair(std::move(left), std::move(right));
}

double MaxAbs(const Tensor &t) {
  double m = 0.0;
  for (double x : t) m = std::max(m, std::abs(x));
  return m;
}

// Solves the matrix game with the simplex algorithm: the row player chooses the
// multipliers, the column player a Bernstein coefficient.
LeafTest TestLeaf(const Box &box) {
  const int rows = (int)box.size() - 1;
  const int columns = (int)box[0].size();
  const Tensor &p = box.back();

  std::vector<Tensor> payoff;
  std::vector<double> scale;
  double shift = 1.0;
  for (int i = 0; i < rows; i++) {
    const double max_abs = MaxAbs(box[i]);
    scale.push_back(max_abs > 0.0 ? 1.0 / max_abs : 1.0);
    Tensor row = box[i];
    for (int j = 0; j < columns; j++) {
      row[j] = row[j] * scale[i] - MARGIN * p[j];
      shift = std::max(shift, 1.0 - row[j]);
    }
    payoff.push_back(std::move(row));
  }

  // Maximize sum q_j with sum_j (payoff[i][j] + shift) q_j <= 1.
  const int width = columns + rows + 1;
  std::vector<std::vector<double>> tableau(rows + 1,
                                           std::vector<double>(width, 0.0));
  for (int i = 0; i < rows; i++) {
    for (int j = 0; j < columns; j++) tableau[i][j] = payoff[i][j] + shift;
    tableau[i][columns + i] = 1.0;
    tableau[i][width - 1] = 1.0;
  }
  std::vector<double> &objective = tableau[rows];
  for (int j = 0; j < columns; j++) objective[j] = -1.0;

  static constexpr int MAX_PIVOTS = 1000;
  for (int iter = 0; iter < MAX_PIVOTS; iter++) {
    int column = 0;
    for (int j = 0; j < width - 1; j++) {
      if (objective[j] < objective[column]) column = j;
    }
    if (objective[column] >= -EPSILON) break;

    int pivot = -1;
    double best = std::numeric_limits<double>::infinity();
    for (int i = 0; i < rows; i++) {
      if (tableau[i][column] > EPSILON) {
        const double ratio = tableau[i][width - 1] / tableau[i][column];
        if (ratio < best) {
          best = ratio;
          pivot = i;
        }
      }
    }
    CHECK(pivot >= 0) << "All the entries are positive at the start.";

    const double divisor = tableau[pivot][column];
    for (double &x : tableau[pivot]) x /= divisor;
    for (int i = 0; i <= rows; i++) {
      if (i == pivot) continue;
      const double factor = tableau[i][column];
      if (factor == 0.0) continue;
      for (int j = 0; j < width; j++) {
        tableau[i][j] -= factor * tableau[pivot][j];
      }
    }
  }

  LeafTest test;
  double sum = 0.0;
  for (int i = 0; i < rows; i++) {
    test.lambda.push_back(std::max(0.0, objective[columns + i]));
    sum += test.lambda.back();
  }
  for (double &x : test.lambda) x /= sum;

  test.value = std::numeric_limits<double>::infinity();
  for (int j = 0; j < columns; j++) {
    double x = 0.0;
    for (int i = 0; i < rows; i++) x += test.lambda[i] * payoff[i][j];
    test.value = std::min(test.value, x);
  }
  for (int i = 0; i < rows; i++) test.lambda[i] *= scale[i];
  return test;
}

// The smallest integers in about the ratio lambda with sum lambda_i g_i >= p.
// Lean tests this with the Bernstein coefficients for the degree of the
// polynomials with lambda_i > 0, so it can help to use all of them.
std::optional<std::vector<int64_t>> RoundMultipliers(
    const Search &search, const Box &box,
    const std::vector<double> &lambda) {
  const int rows = (int)lambda.size();
  const Tensor &p = box.back();
  for (double factor = 1.0; factor < 1e7; factor *= 1.1) {
    for (const int64_t at_least : {0, 1}) {
      std::vector<int64_t> rounded;
      Exponents degree = search.degrees.back();
      Tensor sum(p.size(), 0.0);
      for (int j = 0; j < (int)p.size(); j++) sum[j] = -p[j];
      for (int i = 0; i < rows; i++) {
        const int64_t x =
          std::max(at_least, (int64_t)std::llround(lambda[i] * factor));
        rounded.push_back(x);
        if (x == 0) continue;
        for (int j = 0; j < (int)p.size(); j++) sum[j] += x * box[i][j];
        for (int v = 0; v < NUM_VARS; v++) {
          degree[v] = std::max(degree[v], search.degrees[i][v]);
        }
      }
      const double tolerance = ROUNDING * MaxAbs(sum);
      search.LowerDegree(degree, &sum);

      bool ok = true;
      for (double x : sum) ok = ok && x >= -tolerance;
      if (ok) return {std::move(rounded)};
    }
  }
  return std::nullopt;
}

double EstimateBox(const Box &box) {
  const double value = TestLeaf(box).value;
  if (value >= -EPSILON) return 1.0;
  return 2.0 + FAR_WEIGHT * std::min(FAR_MAX, -value);
}

// The estimate for the best split of the box.
double EstimateSplit(const Search &search, const Box &box) {
  if (TestLeaf(box).value >= -EPSILON) return 1.0;
  double best = std::numeric_limits<double>::infinity();
  for (int var = 0; var < NUM_VARS; var++) {
    const auto &[left, right] = SplitBox(search, box, var);
    best = std::min(best, EstimateBox(left) + EstimateBox(right));
  }
  return best;
}

std::optional<Tree> FindTree(const Search &search, const Box &box,
                             int max_depth) {
  const LeafTest test = TestLeaf(box);
  if (test.value >= -EPSILON) {
    std::optional<std::vector<int64_t>> multipliers =
      RoundMultipliers(search, box, test.lambda);
    if (multipliers.has_value()) {
      Tree leaf;
      leaf.multipliers = std::move(multipliers.value());
      return {std::move(leaf)};
    }
  }
  if (max_depth == 0) return std::nullopt;

  int best_var = 0;
  double best = std::numeric_limits<double>::infinity();
  for (int var = 0; var < NUM_VARS; var++) {
    const auto &[left, right] = SplitBox(search, box, var);
    const double estimate =
      EstimateSplit(search, left) + EstimateSplit(search, right);
    if (estimate < best - EPSILON) {
      best = estimate;
      best_var = var;
    }
  }

  const auto &[left, right] = SplitBox(search, box, best_var);
  std::optional<Tree> left_tree = FindTree(search, left, max_depth - 1);
  if (!left_tree.has_value()) return std::nullopt;
  std::optional<Tree> right_tree = FindTree(search, right, max_depth - 1);
  if (!right_tree.has_value()) return std::nullopt;

  Tree tree;
  tree.split_var = best_var;
  tree.left = std::make_unique<Tree>(std::move(left_tree.value()));
  tree.right = std::make_unique<Tree>(std::move(right_tree.value()));
  return {std::move(tree)};
}

}  // namespace

std::optional<Tree> FindCertificate(const std::vector<Poly> &g, const Poly &p,
                                    int max_depth) {
  std::vector<Poly> polys = g;
  polys.push_back(p);
  const Search search(polys);
  Box box;
  for (const Poly &poly : polys) box.push_back(search.Bernstein(poly));
  return FindTree(search, box, max_depth);
}

static std::string OneLine(const Tree &tree) {
  if (tree.left.get() == nullptr) {
    std::string out = ".leaf [";
    for (int i = 0; i < (int)tree.multipliers.size(); i++) {
      if (i > 0) out += ", ";
      out += std::format("{}", tree.multipliers[i]);
    }
    return out + "]";
  }
  return std::format(".split {} ({}) ({})", tree.split_var,
                     OneLine(*tree.left), OneLine(*tree.right));
}

std::string LeanTree(const Tree &tree) {
  // Lines are broken at spaces.
  std::string out;
  std::string line = " ";
  for (const std::string &word : Util::Split(OneLine(tree), ' ')) {
    if (line.size() + 1 + word.size() > LINE_LENGTH) {
      out += line + "\n";
      line = "   ";
    }
    line += " " + word;
  }
  return out + line;
}
