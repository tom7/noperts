#include "rule.h"

#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <format>
#include <optional>
#include <string>
#include <vector>

#include "base/logging.h"
#include "family.h"

namespace family {

namespace {

using Uint = unsigned __int128;
using Wide = _BitInt(256);

// The constants of the test in Lean: bounds for the length of a view, for the
// distance of a vertex from 0, and from its place in the center of the box.
constexpr int64_t MIN_VIEW = 9950, MAX_VIEW = 10050;
constexpr int64_t RADIUS = 140000000, SPREAD = 2300000;
// The displacement (y1, y4) is shorter than this.
constexpr int64_t LENGTH = 3 * MOVE;

int Log2(Uint n) {
  const uint64_t high = n >> 64;
  return high ? 127 - std::countl_zero(high) :
    63 - std::countl_zero((uint64_t)n | 1);
}

// The function sqrtUp of the test in Lean: a number whose square is at least
// n, by Newton's method.
Uint SqrtUp(Uint n) {
  Uint g = Uint(1) << (Log2(n) / 2 + 1);
  for (int k = 0; k < 3; k++) g = (g + n / g) / 2 + 1;
  return g;
}

Uint Square(Int x) {
  const Uint a = x < 0 ? -x : x;
  return a * a;
}

// A polynomial of degree at most N in each of the three parameters, by the
// coefficients of p_0^i m_0^(N-i) p_1^j m_1^(N-j) p_2^k m_2^(N-k), where
// p = (1 + t) / 2 and m = (1 - t) / 2. (These are the Bernstein coefficients
// times binomial coefficients.)
template <int N>
using Poly = std::array<Int, (N + 1) * (N + 1) * (N + 1)>;

template <int N, int M>
void AddProduct(const Poly<N> &u, const Poly<M> &v, Poly<N + M> *out) {
  constexpr int A = N + 1, B = M + 1, C = N + M + 1;
  for (int i = 0; i < A; i++)
    for (int j = 0; j < A; j++)
      for (int k = 0; k < A; k++) {
        const Int x = u[i + A * (j + A * k)];
        if (x == 0) continue;
        for (int p = 0; p < B; p++)
          for (int q = 0; q < B; q++)
            for (int r = 0; r < B; r++)
              (*out)[i + p + C * (j + q + C * (k + r))] +=
                x * v[p + B * (q + B * r)];
      }
}

Poly<1> ToPoly(const Affine &u) {
  Poly<1> out;
  for (int c = 0; c < 8; c++) {
    out[c] = u[0];
    for (int j = 0; j < 3; j++) out[c] += c >> j & 1 ? u[1 + j] : -u[1 + j];
  }
  return out;
}

template <int N>
Poly<N> One() {
  if constexpr (N == 1) {
    return ToPoly({1, 0, 0, 0});
  } else {
    Poly<N> out = {};
    AddProduct<1, N - 1>(One<1>(), One<N - 1>(), &out);
    return out;
  }
}

using Poly3 = std::array<Poly<1>, 3>;
Poly3 ToPoly3(const Affine3 &u) {
  return {ToPoly(u[0]), ToPoly(u[1]), ToPoly(u[2])};
}

// The entry i of the map for the coordinate q, in full.
Affine Entry(const Rule &rule, int q, int i) {
  if (i == 3 + rule.skip) return {0, 0, 0, 0};
  if (i > 3 + rule.skip) i--;
  const auto &m = rule.map[q][i];
  const Int unit = Int(1) << rule.g;
  return {m[0], m[1] * unit, m[2] * unit, m[3] * unit};
}

// The digits for a signed number.
int NumDigits(int64_t x) {
  return 65 - std::countl_zero((uint64_t)(x < 0 ? ~x : x));
}

}  // namespace

double L1(const Vec6 &y) {
  double s = 0;
  for (double x : y) s += std::abs(x);
  return s;
}

std::optional<Rule> RoundMap(const View &view, const RealMap &map, int a,
                             int g) {
  Rule rule;
  rule.dir = view.dir;
  rule.outline = view.outline;
  for (int k = 1; k < 3; k++)
    if (std::abs(view.dir[k]) > std::abs(view.dir[rule.skip])) rule.skip = k;
  rule.a = a;
  rule.g = g;
  rule.b = 1;
  rule.d = 1;
  for (int q = 0; q < 6; q++) {
    for (int i = 0, at = 0; i < 6; i++) {
      if (i == 3 + rule.skip) continue;
      for (int t = 0; t < 4; t++) {
        double x = map[q][i][t];
        if (i < 3) {
          x *= 0x1p27 / DIAMETER;
        } else {
          x -= map[q][3 + rule.skip][t] * (double)view.dir[i - 3] /
            (double)view.dir[rule.skip];
        }
        x = std::ldexp(x, t == 0 ? a : a - g);
        if (std::abs(x) > 30000) return std::nullopt;
        const int64_t n = std::llround(x);
        rule.map[q][at][t] = n;
        int &digits = t == 0 ? rule.b : rule.d;
        digits = std::max(digits, NumDigits(n));
      }
      at++;
    }
  }
  if (a > 15 || g > 15 || rule.b > 15 || rule.d > 15 || rule.d + g > 17)
    return std::nullopt;
  return rule;
}

int NumBits(const Rule &rule) { return 71 + 30 * (rule.b + 3 * rule.d); }

std::string LeanNumber(const Rule &rule, int outline_index) {
  std::vector<bool> bits;
  auto Put = [&bits](int64_t x, int n) {
    CHECK(x >= 0 && x < int64_t(1) << n);
    for (int i = 0; i < n; i++) bits.push_back(x >> i & 1);
  };
  Put(outline_index, 8);
  for (int64_t x : rule.dir) Put(x + 16384, 15);
  Put(rule.skip, 2);
  Put(rule.a, 4);
  Put(rule.b, 4);
  Put(rule.d, 4);
  Put(rule.g, 4);
  for (const auto &column : rule.map)
    for (const auto &entry : column)
      for (int t = 0; t < 4; t++) {
        const int n = t == 0 ? rule.b : rule.d;
        Put(entry[t] + (int64_t(1) << (n - 1)), n);
      }
  CHECK((int)bits.size() == NumBits(rule));

  std::string hex;
  bits.resize((bits.size() + 3) / 4 * 4);
  for (int i = (int)bits.size() / 4 - 1; i >= 0; i--) {
    int digit = 0;
    for (int k = 0; k < 4; k++) digit |= bits[4 * i + k] << k;
    if (digit == 0 && hex.empty()) continue;
    hex += std::format("{:x}", digit);
  }
  return "0x" + hex;
}

std::optional<RuleTest> RuleTest::Make(const Solids &solids,
                                       const Rule &rule) {
  Int view2 = 0;
  for (int64_t x : rule.dir) view2 += x * x;
  if (view2 < MIN_VIEW * MIN_VIEW || view2 > MAX_VIEW * MAX_VIEW)
    return std::nullopt;

  Affine map[6][6];
  Uint sum[2][2] = {};
  for (int q = 0; q < 6; q++)
    for (int i = 0; i < 6; i++) {
      map[q][i] = Entry(rule, q, i);
      for (int t = 0; t < 4; t++) sum[i / 3][t > 0] += Square(map[q][i][t]);
    }
  const Uint omega0 = SqrtUp(sum[0][0]), omega1 = SqrtUp(3 * sum[0][1]);
  const Uint omega = omega0 + omega1, tau1 = SqrtUp(3 * sum[1][1]);
  const Int scale = Int(1) << (27 + rule.a), scale_t = Int(1) << 27;
  if (omega * (LENGTH * 2048) > (Uint)scale) return std::nullopt;

  // The velocities in the center of the box.
  std::array<Uint, 7> speed;
  for (int c = 0; c < 7; c++) {
    Uint s = 0;
    for (int q = 0; q < 6; q++) {
      std::array<Int, 6> y = {};
      y[q] = scale;
      const std::array<Int, 3> move = Displacement(y, c);
      Affine3 v = {};
      for (int k = 0; k < 3; k++) {
        const int i = (k + 1) % 3, j = (k + 2) % 3;
        v[k][0] = move[k] + map[q][i][0] * solids.x[c][j][0] -
          map[q][j][0] * solids.x[c][i][0] + scale_t * map[q][3 + k][0];
      }
      for (const Affine &x : Cross(rule.dir, v)) {
        // So that the squares don't overflow.
        if ((x[0] < 0 ? -x[0] : x[0]) >> 60) return std::nullopt;
        s += Square(x[0]);
      }
    }
    speed[c] = SqrtUp(s);
  }
  const Uint change =
    (omega1 * RADIUS + omega0 * SPREAD + tau1 * (Uint)scale_t) * MAX_VIEW;
  for (Uint &v : speed) v += change;
  const Uint v = *std::max_element(speed.begin(), speed.end());
  const Uint drift = v * (LENGTH / 2) / ((Uint)scale * MIN_VIEW) +
    2 * (MOVE + 3) + 2;

  RuleTest test;
  const Int least = drift * (drift + 2 * RADIUS) * (4 * MAX_VIEW) + 1;
  const Poly<2> one2 = One<2>();
  for (const Side &side : Lefts(rule.outline)) {
    const Poly3 n = ToPoly3(Cross(rule.dir, Edge(solids, side.a, side.b)));
    const Poly3 e = ToPoly3(Edge(solids, side.a, side.c));
    Poly<2> det = {};
    for (int k = 0; k < 3; k++) AddProduct<1, 1>(n[k], e[k], &det);
    for (size_t i = 0; i < det.size(); i++)
      if (det[i] < least * one2[i]) return std::nullopt;
  }

  std::array<std::array<Poly<1>, 6>, 6> maps;
  for (int q = 0; q < 6; q++)
    for (int i = 0; i < 6; i++) maps[q][i] = ToPoly(map[q][i]);
  const Poly<3> one3 = One<3>();
  for (const Side &side : Moves(rule.outline)) {
    const Affine3 normal = Cross(rule.dir, Edge(solids, side.a, side.b));
    Uint length2 = 0;
    for (const Affine &x : normal) length2 += Square(x[0]);
    const Uint length = SqrtUp(length2) + 2 * SPREAD * MAX_VIEW;
    const Int kappa =
      omega * (MOVE + 3) * (length + MAX_VIEW * drift) +
      drift * speed[side.c] + 1;
    const Poly3 n = ToPoly3(normal);
    const Poly3 x = ToPoly3(solids.x[side.c]);
    // The factors of the angular velocity and of the velocity.
    std::array<Poly<2>, 3> r = {}, m = {};
    for (int k = 0; k < 3; k++) {
      const int i = (k + 1) % 3, j = (k + 2) % 3;
      Poly<1> minus = n[i];
      for (Int &c : minus) c = -c;
      AddProduct<1, 1>(x[i], n[j], &r[k]);
      AddProduct<1, 1>(x[j], minus, &r[k]);
      AddProduct<1, 1>(n[k], ToPoly({scale_t, 0, 0, 0}), &m[k]);
    }
    std::array<Poly<3>, 6> out;
    for (int q = 0; q < 6; q++) {
      out[q].fill(0);
      std::array<Int, 6> y = {};
      y[q] = scale;
      const std::array<Int, 3> move = Displacement(y, side.c);
      for (int k = 0; k < 3; k++) {
        if (move[k] != 0) {
          Poly<2> c = one2;
          for (Int &z : c) z *= move[k];
          AddProduct<1, 2>(n[k], c, &out[q]);
        }
        AddProduct<1, 2>(maps[q][k], r[k], &out[q]);
        AddProduct<1, 2>(maps[q][3 + k], m[k], &out[q]);
      }
    }
    for (size_t i = 0; i < one3.size(); i++) {
      test.speeds.emplace_back();
      for (int q = 0; q < 6; q++) test.speeds.back()[q] = out[q][i];
      test.ones.push_back((int)one3[i]);
      test.kappas.push_back(kappa);
    }
  }

  const double unit = 1.0 / ((double)scale * DIAMETER * 1e4);
  for (Int kappa : test.kappas)
    test.losses.push_back((float)((double)kappa * unit));
  for (int q = 0; q < 6; q++)
    for (size_t i = 0; i < test.speeds.size(); i++)
      test.real_speeds[q].push_back(
          (float)((double)test.speeds[i][q] * unit / test.ones[i]));
  return test;
}

bool RuleTest::Serves(const Ray &y) const {
  Int sum = 0;
  for (Int x : y) sum += x < 0 ? -x : x;
  for (size_t i = 0; i < speeds.size(); i++) {
    Wide value = -(Wide)kappas[i] * (Wide)sum * ones[i];
    for (int q = 0; q < 6; q++) value += (Wide)speeds[i][q] * (Wide)y[q];
    if (value < 0) return false;
  }
  return true;
}

bool RuleTest::Serves(const std::vector<Ray> &rays) const {
  // The approximate test is faster.
  for (const Ray &ray : rays) {
    double length = 0;
    for (Int x : ray) length += (double)x * (double)x;
    Vec6 y;
    for (int q = 0; q < 6; q++) y[q] = (double)ray[q] / std::sqrt(length);
    if (Rate(y) < -1e-5) return false;
  }
  for (const Ray &ray : rays)
    if (!Serves(ray)) return false;
  return true;
}

double RuleTest::Rate(const Vec6 &y) const {
  const float size = (float)L1(y);
  float least = 1e9;
  const size_t n = speeds.size();
  for (size_t start = 0; start < n; start += 64) {
    float value[64];
    for (int i = 0; i < 64; i++) value[i] = -losses[start + i] * size;
    for (int q = 0; q < 6; q++) {
      const float yq = (float)y[q];
      const float *speed = real_speeds[q].data() + start;
      for (int i = 0; i < 64; i++) value[i] += speed[i] * yq;
    }
    for (int i = 0; i < 64; i++) least = std::min(least, value[i]);
  }
  return least;
}

RuleTest::Form RuleTest::WorstForm(const Vec6 &y) const {
  Form worst;
  double least = 1e9;
  for (size_t i = 0; i < speeds.size(); i++) {
    double s = -losses[i] * L1(y);
    for (int q = 0; q < 6; q++) s += real_speeds[q][i] * y[q];
    if (s >= least) continue;
    least = s;
    worst.loss = losses[i];
    for (int q = 0; q < 6; q++) worst.value[q] = real_speeds[q][i];
  }
  return worst;
}

}  // namespace family
