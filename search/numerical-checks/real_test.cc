#include "real.h"

#include <cmath>
#include <numbers>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"

// Equal up to rounding.
#define CHECK_CLOSE(a, b) \
  CHECK(Abs((a) - (b)) < PowerOf10(-90)) \
    << (a).ToDouble() << " vs " << (b).ToDouble()

static void TestArithmetic() {
  const Real third = Real(1) / Real(3);
  CHECK_CLOSE(third + third + third, Real(1));
  CHECK_CLOSE(third * Real(-6), Real(-2));
  CHECK_CLOSE(Real(-1) / Real(4), Real::FromDecimal("-0.25"));
  CHECK_CLOSE(Real(-7) / Real(4), Real::FromDecimal("-1.75"));
  CHECK((-third).ToDouble() == -1.0 / 3.0);
  CHECK(Real(2) > third && -third < 0 && Abs(-third) == third);
}

static void TestRoots() {
  for (int i = 0; i < 50; i++) {
    const Real x = Real(i) / Real(7);
    const Real root = Sqrt(x), cube_root = Cbrt(x);
    CHECK_CLOSE(root * root, x);
    CHECK_CLOSE(cube_root * cube_root * cube_root, x);
    CHECK_CLOSE(Cbrt(-x), -cube_root);
  }
}

static void TestCosSin() {
  for (int i = -20; i <= 20; i++) {
    const auto &[c, s] = CosSin(Real(i) / Real(5));
    CHECK_CLOSE(c * c + s * s, Real(1));
    CHECK(std::abs(c.ToDouble() - std::cos(i / 5.0)) < 1e-14);
    CHECK(std::abs(s.ToDouble() - std::sin(i / 5.0)) < 1e-14);

    const auto &[c2, s2] = CosSin(Real(2 * i) / Real(5));
    CHECK_CLOSE(c2, c * c - s * s);
    CHECK_CLOSE(s2, Real(2) * s * c);
  }
}

static void TestVectors() {
  const RealVec a = {1, 2, 2}, b = {Real(-3), 5, 1};
  CHECK(Norm(a) == 3);
  CHECK(Dot(Cross(a, b), a) == 0 && Dot(Cross(a, b), b) == 0);
  CHECK_CLOSE(Norm(Unit(b)), Real(1));
}

int main(int argc, char **argv) {
  ANSI::Init();
  TestArithmetic();
  TestRoots();
  TestCosSin();
  TestVectors();

  Print("OK\n");
  return 0;
}
