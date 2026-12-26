#include "field-poly.h"

#include <cmath>
#include <cstdint>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "bignum/big.h"
#include "chart-poly.h"

static BigRat Ratio(int64_t a, int64_t b) {
  return BigRat(BigInt(a), BigInt(b));
}

// The golden ratio.
static Field Golden() {
  Field field;
  field.rule = {BigRat(1), BigRat(1)};
  field.corners = {{BigRat(1), Ratio(8, 5)}, {BigRat(1), Ratio(13, 8)}};
  field.theta = 1.6180339887498949;
  return field;
}

static FieldPoly X(int i) { return FieldPoly::Variable(i); }

static void TestArithmetic() {
  const FieldPoly theta = FieldPoly::Theta(), one(1);
  const FieldPoly p = (X(0) + theta) * (X(0) - theta);
  CHECK(p == X(0) * X(0) - theta * theta);
  CHECK((p - p).IsZero());
  CHECK((p * FieldPoly(0)).IsZero());
  CHECK((FieldPoly(3) * X(1)).IsRationalMonomial());
  CHECK(!(FieldPoly(3) * X(1)).IsRational());
  CHECK(FieldPoly(3).IsRational());
  CHECK(!theta.IsRational());
  CHECK(!(X(0) + one).IsRationalMonomial());
  CHECK(DivideByMonomial(FieldPoly(6) * X(0) * X(0) * X(3) * theta,
                         FieldPoly(4) * X(0)) ==
        FieldPoly(Ratio(3, 2)) * X(0) * X(3) * theta);
}

static void TestReduce() {
  const Field field = Golden();
  field.Check();
  const FieldPoly theta = FieldPoly::Theta(), one(1);
  CHECK(Reduce(field, theta * theta) == theta + one);
  // theta^5 = 5 theta + 3
  CHECK(Reduce(field, theta * theta * theta * theta * theta * X(2)) ==
        (FieldPoly(5) * theta + FieldPoly(3)) * X(2));
  // 1 / theta = theta - 1
  CHECK(Reduce(field, theta * (theta - one)) == one);
  CHECK(Reduce(field, theta * theta - theta - one).IsZero());
}

static void TestParts() {
  const Field field = Golden();
  const FieldPoly theta = FieldPoly::Theta();
  const FieldPoly p = theta * theta * X(1) + FieldPoly(3) * X(2);
  const std::vector<Poly> parts = Parts(field, p);
  CHECK(parts.size() == 2);
  const std::array<double, NUM_VARIABLES> x = {2.0, 5.0, 7.0, 1.0, 1.0};
  CHECK(parts[0].Eval(x) == 26.0);
  CHECK(parts[1].Eval(x) == 5.0);
}

static void TestDenominator() {
  const FieldPoly theta = FieldPoly::Theta();
  CHECK(CommonDenominator(FieldPoly()) == 1);
  CHECK(CommonDenominator(FieldPoly(Ratio(1, 6)) * X(0) +
                          FieldPoly(Ratio(3, 4)) * theta) == 12);
}

static void TestSigns() {
  const Field field = Golden();
  const FieldPoly theta = FieldPoly::Theta();
  ChartBox box;
  box.lo = {0.5, -1.0, -1.0, -1.0, -1.0};
  box.hi = {1.0, 1.0, 1.0, 1.0, 1.0};
  auto Nonnegative = [&](const FieldPoly &p) {
    return IsNonnegative(AtCorners(field, p), box);
  };
  auto Positive = [&](const FieldPoly &p) {
    return IsPositive(AtCorners(field, p), box);
  };

  CHECK(Nonnegative(theta - FieldPoly(Ratio(8, 5))));
  CHECK(!Nonnegative(theta - FieldPoly(Ratio(17, 10))));
  CHECK(!Nonnegative(FieldPoly(Ratio(3, 2)) - theta));
  // Exactly 0.
  CHECK(Nonnegative(theta * theta - theta - FieldPoly(1)));
  CHECK(!Positive(theta * theta - theta - FieldPoly(1)));

  // Only positive above the lower end of x0.
  const FieldPoly above = X(0) - FieldPoly(Ratio(1, 2));
  CHECK(Positive(above));
  CHECK(Positive(above * (theta + X(1))));
  CHECK(!Positive(above - FieldPoly(Ratio(1, 100))));
  CHECK(Nonnegative(FieldPoly(1) + X(1)));
  // This is 0 for x1 = -1, wherever x0 is.
  CHECK(!Positive(FieldPoly(1) + X(1)));
  CHECK(!Nonnegative(X(4)));
}

static void TestTheta() {
  const Field field = Golden();
  const FieldPoly p = FieldPoly::Theta() * X(1) + FieldPoly(2);
  const double value = AtTheta(field, p).Eval({0.0, 2.0, 0.0, 0.0, 0.0});
  CHECK(std::abs(value - 5.2360679774997898) < 1e-12) << value;
  Exponents degree = {1, 0, 0, 0, 0};
  RaiseDegree(p * p, &degree);
  CHECK(degree == (Exponents{1, 2, 0, 0, 0}));
}

int main(int argc, char **argv) {
  ANSI::Init();

  TestArithmetic();
  TestReduce();
  TestParts();
  TestDenominator();
  TestSigns();
  TestTheta();

  Print("OK\n");
  return 0;
}
