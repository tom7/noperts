#include "chart-poly.h"

#include <array>
#include <cmath>
#include <cstddef>
#include <vector>

#include "ansi.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "randutil.h"

static void TestArithmetic() {
  const Poly x = Poly::Variable(0), y = Poly::Variable(1);
  const Poly square = (x + y) * (x + y);
  CHECK(square.terms.size() == 3);
  CHECK((square - x * x - y * y - Poly(2) * x * y).terms.empty());
  CHECK((x - x).terms.empty());
  CHECK(Poly(int64_t{0}).terms.empty());
  CHECK(square.Eval({3, 4, 0, 0, 0}) == 49.0);

  Exponents degree = {0, 3, 0, 0, 0};
  RaiseDegree(square, &degree);
  CHECK(degree == (Exponents{2, 3, 0, 0, 0}));
  CHECK(NumCoefficients(degree) == 12);
  CHECK(CoefficientExponents(degree, 5) == (Exponents{2, 1, 0, 0, 0}));
}

static void TestBox() {
  const ChartBox box = {.lo = {0, -1, 0, 0, 0}, .hi = {1, 1, 1, 1, 1}};
  const auto &[low, high] = box.Halves(1);
  CHECK(low.lo[1] == -1.0 && low.hi[1] == 0.0);
  CHECK(high.lo[1] == 0.0 && high.hi[1] == 1.0);
  CHECK(low.hi[0] == 1.0 && high.lo[0] == 0.0);
}

static Poly RandomPoly(ArcFour *rc, const Exponents &degree) {
  Poly p;
  for (size_t i = 0; i < NumCoefficients(degree); i++) {
    Poly term(BigRat((int64_t)RandTo(rc, 21) - 10, RandTo(rc, 5) + 1));
    const Exponents e = CoefficientExponents(degree, i);
    for (int v = 0; v < NUM_VARIABLES; v++) {
      for (int j = 0; j < e[v]; j++) term = term * Poly::Variable(v);
    }
    p = p + term;
  }
  return p;
}

static double Binomial(int n, int k) {
  double b = 1.0;
  for (int i = 0; i < k; i++) b = b * (n - i) / (i + 1);
  return b;
}

// The coefficients give the polynomial back.
static void TestBernstein() {
  ArcFour rc("chart-poly");
  const Exponents degree = {2, 1, 3, 1, 2};
  const ChartBox box = {.lo = {0.0, -0.5, 0.25, 0.0, -1.0},
                        .hi = {0.125, 0.5, 0.5, 1.0, -0.75}};
  for (int trial = 0; trial < 20; trial++) {
    const Poly p = RandomPoly(&rc, degree);
    const std::vector<BigRat> exact = BernsteinExact(p, degree, box);
    std::vector<double> approximate;
    Bernstein(p, degree, box, &approximate);
    CHECK(exact.size() == NumCoefficients(degree));
    CHECK(approximate.size() == exact.size());

    std::array<double, NUM_VARIABLES> x, t;
    for (int v = 0; v < NUM_VARIABLES; v++) {
      t[v] = RandDouble(&rc);
      x[v] = box.lo[v] + t[v] * box.Width(v);
    }
    double sum = 0.0;
    for (size_t i = 0; i < exact.size(); i++) {
      const Exponents e = CoefficientExponents(degree, i);
      double weight = 1.0, scale = 1.0;
      for (int v = 0; v < NUM_VARIABLES; v++) {
        weight *= Binomial(degree[v], e[v]) * std::pow(t[v], e[v]) *
          std::pow(1.0 - t[v], degree[v] - e[v]);
        if (box.lo[v] == 0.0) scale *= std::pow(box.Width(v), e[v]);
      }
      // Only the signs matter for the exact ones, and they can have the same
      // factors.
      CHECK(BigRat::Sign(exact[i]) == 0 ||
            (exact[i].ToDouble() > 0.0) == (approximate[i] > 0.0) ||
            std::abs(approximate[i]) < 1e-9);
      sum += weight * scale * approximate[i];
    }
    CHECK(std::abs(sum - p.Eval(x)) < 1e-9 * 1000.0) << sum << " " <<
      p.Eval(x);
  }
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestArithmetic();
  TestBox();
  TestBernstein();

  Print("OK\n");
  return 0;
}
