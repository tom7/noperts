#include "fit.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <optional>
#include <utility>
#include <vector>

#include "cone.h"
#include "family.h"
#include "motion-lp.h"
#include "rule.h"

namespace family {

namespace {

// The unknowns: the constant part of the map.
constexpr int N = 36;
constexpr int At(int i, int q) { return 6 * i + q; }

// The velocity of a contact is an affine function of the unknowns.
struct Speed {
  std::array<double, N> factor;
  double constant = 0.0;
};

struct Best {
  std::array<double, N> x;
  double least = -1e300;
  // The weights of the velocities; large for those near the minimum.
  std::vector<double> weight;
};

// The x for which the smallest velocity is as large as possible: Newton's
// method for the smoothed minimum -tau log sum exp(-speed / tau), with a small
// penalty for large x.
Best Maximize(const std::vector<Speed> &speeds,
              const std::array<double, N> &start) {
  constexpr double PENALTY = 3e-5, FIRST_TAU = 0.1, LAST_TAU = 1e-4;
  constexpr int STEPS = 12;
  const int n = speeds.size();
  Best best = {.x = start};
  std::array<double, N> x = start;
  std::vector<double> value(n), weight(n);
  // Sets the weights. The smoothed minimum and the minimum.
  auto Evaluate = [&](const std::array<double, N> &at, double tau) {
    double least = 1e300;
    for (int r = 0; r < n; r++) {
      value[r] = speeds[r].constant;
      for (int k = 0; k < N; k++) value[r] += speeds[r].factor[k] * at[k];
      least = std::min(least, value[r]);
    }
    double sum = 0, square = 0;
    for (int r = 0; r < n; r++) {
      weight[r] = std::exp((least - value[r]) / tau);
      sum += weight[r];
    }
    for (double &w : weight) w /= sum;
    for (double z : at) square += z * z;
    return std::make_pair(least - tau * std::log(sum) - PENALTY * square / 2,
                          least);
  };

  std::vector<std::array<double, N>> hessian(N);
  for (double tau = FIRST_TAU; tau > LAST_TAU; tau *= 0.35) {
    auto [smooth, least] = Evaluate(x, tau);
    for (int step = 0; step < STEPS; step++) {
      if (least > best.least) {
        best.least = least;
        best.x = x;
      }
      std::array<double, N> gradient = {};
      for (auto &row : hessian) row.fill(0);
      for (int r = 0; r < n; r++) {
        if (weight[r] < 1e-9) continue;
        const std::array<double, N> &f = speeds[r].factor;
        for (int i = 0; i < N; i++) {
          const double z = weight[r] * f[i];
          gradient[i] += z;
          for (int j = 0; j <= i; j++) hessian[i][j] += z * f[j];
        }
      }
      double trace = 0;
      for (int i = 0; i < N; i++) {
        for (int j = 0; j <= i; j++)
          hessian[i][j] = (hessian[i][j] - gradient[i] * gradient[j]) / tau;
        trace += hessian[i][i];
      }
      for (int i = 0; i < N; i++) {
        hessian[i][i] += PENALTY + 1e-12 * trace;
        gradient[i] -= PENALTY * x[i];
      }

      // Cholesky decomposition.
      for (int i = 0; i < N; i++) {
        for (int j = 0; j <= i; j++) {
          double z = hessian[i][j];
          for (int k = 0; k < j; k++) z -= hessian[i][k] * hessian[j][k];
          hessian[i][j] =
            i == j ? std::sqrt(std::max(z, 1e-300)) : z / hessian[j][j];
        }
      }
      std::array<double, N> dir = gradient;
      for (int i = 0; i < N; i++) {
        for (int k = 0; k < i; k++) dir[i] -= hessian[i][k] * dir[k];
        dir[i] /= hessian[i][i];
      }
      for (int i = N - 1; i >= 0; i--) {
        for (int k = i + 1; k < N; k++) dir[i] -= hessian[k][i] * dir[k];
        dir[i] /= hessian[i][i];
      }

      double slope = 0;
      for (int i = 0; i < N; i++) slope += dir[i] * gradient[i];
      if (!(slope > tau * 1e-3)) break;
      bool better = false;
      for (double size = 1; size > 1e-6 && !better; size /= 2) {
        std::array<double, N> next = x;
        for (int i = 0; i < N; i++) next[i] += size * dir[i];
        const auto [next_smooth, next_least] = Evaluate(next, tau);
        if (next_smooth >= smooth + 0.05 * size * slope) {
          x = next;
          smooth = next_smooth;
          least = next_least;
          better = true;
        }
      }
      if (!better) break;
    }
  }
  best.least = std::max(best.least, Evaluate(best.x, LAST_TAU).second);
  best.weight = weight;
  return best;
}

// The velocity of a contact, for one of the sample solids: `own` is the factor
// of the displacement, `motion` that of the angular velocity and the velocity.
struct Factors {
  int sample = 0;
  Vec6 own = {}, motion = {};
};

std::vector<Factors> GetFactors(const Contacts &contacts) {
  std::vector<Factors> out;
  const int per_sample = contacts.contacts.size() / 9;
  for (const Contact &c : contacts.contacts) {
    Factors f;
    f.sample = (int)out.size() / per_sample;
    for (int q = 0; q < 6; q++) {
      Vec6 y = {};
      y[q] = 1;
      const auto d = Displacement(y, c.vertex);
      f.own[q] =
        c.normal.x * d[0] + c.normal.y * d[1] + c.normal.z * d[2];
    }
    f.motion = {c.coeff[2], c.coeff[3], c.coeff[4],
                c.normal.x, c.normal.y, c.normal.z};
    out.push_back(f);
  }
  return out;
}

using Matrix = std::array<Vec6, 6>;

// For a constant map L, the coefficients of t in an affine map that keeps the
// velocities of the contacts as constant as possible (weighted least squares):
// L_j = own[j] + motion[j] L.
struct Slopes {
  std::array<Matrix, 3> own = {}, motion = {};
};

Slopes GetSlopes(const std::vector<Factors> &factors,
                 const std::vector<double> &weight) {
  const int n = factors.size() / 9;
  // The inverse of the normal matrix.
  double m[6][12] = {};
  double trace = 0;
  for (int i = 0; i < n; i++)
    for (int a = 0; a < 6; a++)
      for (int b = 0; b < 6; b++)
        m[a][b] += weight[i] * factors[i].motion[a] * factors[i].motion[b];
  for (int a = 0; a < 6; a++) trace += m[a][a];
  for (int a = 0; a < 6; a++) {
    // The velocity in the direction of the view does nothing.
    m[a][a] += 1e-7 * trace;
    m[a][6 + a] = 1;
  }
  for (int c = 0; c < 6; c++) {
    int p = c;
    for (int i = c; i < 6; i++)
      if (std::abs(m[i][c]) > std::abs(m[p][c])) p = i;
    std::swap(m[p], m[c]);
    const double pivot = m[c][c];
    for (double &z : m[c]) z /= pivot;
    for (int i = 0; i < 6; i++) {
      if (i == c) continue;
      const double f = m[i][c];
      for (int k = 0; k < 12; k++) m[i][k] -= f * m[c][k];
    }
  }

  Slopes out;
  for (int j = 0; j < 3; j++) {
    for (int i = 0; i < n; i++) {
      Vec6 own = {}, motion = {}, reply = {};
      for (int s = 1; s < 9; s++) {
        const Factors &f = factors[s * n + i];
        for (int k = 0; k < 6; k++) {
          own[k] += SampleAt(s, j) / 8 * f.own[k];
          motion[k] += SampleAt(s, j) / 8 * f.motion[k];
        }
      }
      for (int a = 0; a < 6; a++)
        for (int b = 0; b < 6; b++)
          reply[a] += weight[i] * m[a][6 + b] * factors[i].motion[b];
      for (int a = 0; a < 6; a++)
        for (int b = 0; b < 6; b++) {
          out.own[j][a][b] -= reply[a] * own[b];
          out.motion[j][a][b] -= reply[a] * motion[b];
        }
    }
  }
  return out;
}

// The rule with as few digits as possible.
std::optional<FittedRule> Shorten(const Solids &solids, const View &view,
                                  const RealMap &map,
                                  const std::vector<Ray> &rays) {
  std::vector<Rule> rules;
  for (int a = 0; a <= 12; a++)
    for (int g = 0; g <= 12; g++)
      if (std::optional<Rule> rule = RoundMap(view, map, a, g))
        rules.push_back(rule.value());
  std::stable_sort(rules.begin(), rules.end(),
                   [](const Rule &a, const Rule &b) {
                     return NumBits(a) < NumBits(b);
                   });
  // Fine enough for the constant part, but not for the coefficients of t: then
  // coarser ones are not better.
  std::array<int, 16> too_coarse;
  too_coarse.fill(100);
  for (const Rule &rule : rules) {
    bool skip = false;
    for (int a = rule.a; a < 16; a++)
      skip = skip || rule.g - rule.a >= too_coarse[a] - a;
    if (skip) continue;
    std::optional<RuleTest> test = RuleTest::Make(solids, rule);
    if (test.has_value() && test->Serves(rays))
      return FittedRule{rule, std::move(test.value())};
    too_coarse[rule.a] = std::min(too_coarse[rule.a], rule.g);
  }
  return std::nullopt;
}

}  // namespace

std::optional<FittedRule> FitRule(const Solids &solids, const View &view,
                                  const Contacts &contacts,
                                  const std::vector<Ray> &rays) {
  // With fine digits.
  constexpr int FINE = 10;
  constexpr double HOPELESS = -0.01;
  const std::vector<Factors> factors = GetFactors(contacts);
  const int n = factors.size() / 9;
  std::vector<Vec6> ys;
  for (const Ray &ray : rays) ys.push_back(Normalize(ray));
  auto Works = [&](const RealMap &map) {
    const std::optional<Rule> rule = RoundMap(view, map, FINE, 0);
    if (!rule.has_value()) return false;
    const std::optional<RuleTest> test = RuleTest::Make(solids, rule.value());
    return test.has_value() && test->Serves(rays);
  };

  // The constant part of the map determines the rest.
  std::vector<double> weight(n, 1.0);
  std::array<double, N> constant = {};
  for (int round = 0; round < 4; round++) {
    const Slopes slopes = GetSlopes(factors, weight);
    std::vector<Speed> speeds;
    for (const Factors &f : factors) {
      Vec6 own = f.own, motion = f.motion;
      for (int j = 0; j < 3; j++)
        for (int a = 0; a < 6; a++)
          for (int b = 0; b < 6; b++) {
            const double z = SampleAt(f.sample, j) * f.motion[a];
            own[b] += z * slopes.own[j][a][b];
            motion[b] += z * slopes.motion[j][a][b];
          }
      for (const Vec6 &y : ys) {
        Speed speed;
        for (int q = 0; q < 6; q++) {
          speed.constant += own[q] * y[q];
          for (int i = 0; i < 6; i++)
            speed.factor[At(i, q)] = motion[i] * y[q];
        }
        speeds.push_back(speed);
      }
    }
    const Best best = Maximize(speeds, constant);
    if (best.least < HOPELESS) return std::nullopt;
    constant = best.x;
    RealMap map;
    for (int i = 0; i < 6; i++)
      for (int q = 0; q < 6; q++) {
        map[q][i][0] = constant[At(i, q)];
        for (int j = 0; j < 3; j++) {
          double z = slopes.own[j][i][q];
          for (int k = 0; k < 6; k++)
            z += slopes.motion[j][i][k] * constant[At(k, q)];
          map[q][i][1 + j] = z;
        }
      }
    if (Works(map)) return Shorten(solids, view, map, rays);

    // More weight for the contacts that matter.
    weight.assign(n, 0.0);
    for (size_t r = 0; r < speeds.size(); r++)
      weight[r / ys.size() % n] += best.weight[r];
    const double most = *std::max_element(weight.begin(), weight.end());
    for (double &w : weight) w = std::max(w / most, 0.01);
  }
  return std::nullopt;
}

}  // namespace family
