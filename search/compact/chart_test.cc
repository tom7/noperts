#include "chart.h"

#include <array>
#include <cmath>
#include <optional>
#include <string>
#include <vector>

#include "ansi.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "chart-poly.h"
#include "chart-spec.h"
#include "randutil.h"
#include "solid.h"
#include "vec3.h"

using Point = std::array<double, NUM_VARIABLES>;

static Vec3 EvalVec(const PolyVec &v, const Point &x) {
  return {v[0].Eval(x), v[1].Eval(x), v[2].Eval(x)};
}

static bool Near(double a, double b) {
  return std::abs(a - b) <= 1e-9 * (1.0 + std::abs(a) + std::abs(b));
}

// |Q|^2 times the rotation of v, by the formula with cross products.
static Vec3 Rotate(double q, const Vec3 &u, const Vec3 &v) {
  const double uu = Dot(u, u);
  Vec3 out = Scale(v, q * q - uu);
  out = Add(out, Scale(u, 2.0 * Dot(u, v)));
  return Add(out, Scale(Cross(u, v), 2.0 * q));
}

// The polynomials of all charts at random points.
static void CheckPolynomials(const std::string &name) {
  ArcFour rc(name);
  const Solid solid = ReadSolid("solids/" + name + ".txt");
  for (const ChartFamily &family :
       ReadChartFamilies("charts/" + name + ".txt")) {
    for (const ChartFace &face : family.Faces()) {
      const Chart chart = MakeChart(solid, family, face);
      CHECK(chart.multipliers.size() ==
            (!family.mirror.has_value() ? 0 : face.region == 1 ? 1 : 2));

      Point x;
      for (int i = 0; i < NUM_VARIABLES; i++) {
        x[i] = chart.root.lo[i] + RandDouble(&rc) * chart.root.Width(i);
      }
      const Vec3 n = EvalVec(chart.view, x);
      const Vec3 u = EvalVec(chart.rotation, x);
      const double q = (double)chart.scalar;
      const double norm = q * q + Dot(u, u);
      CHECK(Near(chart.turn.Eval(x), Dot(u, u)));
      auto Vertex = [&](int i) {
        const Vec<BigRat> &v = chart.vertices[i];
        return Vec3{v[0].ToDouble(), v[1].ToDouble(), v[2].ToDouble()};
      };

      for (const Chart::Force &force : chart.forces) {
        const Vec3 c = {RandDouble(&rc), RandDouble(&rc), RandDouble(&rc)};
        const Vec3 y = Cross(n, c);
        const Vec3 outer = Vertex(force.pair.outer);
        const Vec3 turned = Rotate(q, u, Vertex(force.pair.inner));
        const double expected = std::pow(x[VAR_S], force.pair.power) *
          (Dot(y, turned) - norm * Dot(y, outer));
        CHECK(Near(Dot(c, EvalVec(force.value, x)), expected)) << chart.name;
        CHECK(force.support.size() == solid.vertices.size());
        for (int k = 0; k < (int)force.support.size(); k++) {
          CHECK(Near(Dot(c, EvalVec(force.support[k], x)),
                     Dot(y, outer) - Dot(y, Vertex(k)))) << chart.name;
        }
      }

      // g >= 0 says that the pose isn't farther from the identity than its
      // product with the symmetry.
      if (!family.mirror.has_value()) continue;
      const auto &[m0, m1, m2, m3] = family.mirror.value();
      const Vec3 m = {(double)m1, (double)m2, (double)m3};
      const double inner = q * Dot(n, m) +
        Dot(u, Add(Scale(n, (double)m0), Cross(m, n)));
      const double g = 2.0 * q * q * Dot(n, n) - inner * inner;
      CHECK(Near(chart.multipliers[0].Eval(x), g)) << chart.name;
      if (face.region == 2) {
        CHECK(Near(chart.multipliers[1].Eval(x), x[VAR_X2] * g));
      }
    }
  }
}

static void TestOutside() {
  const Solid solid = ReadSolid("solids/septopert.txt");
  const ChartFamily family =
    GetChartFamily(ReadChartFamilies("charts/septopert.txt"), "M");
  // The chamber is x2 >= 0.
  const Chart chart = MakeChart(solid, family, {.region = 1});
  CHECK(!Outside(chart, chart.root).has_value());
  const auto &[low, high] = chart.root.Halves(VAR_X2);
  CHECK(!Outside(chart, high).has_value());
  const std::optional<OutsideReason> reason = Outside(chart, low);
  CHECK(reason.has_value());
  CHECK(reason.value().inequality == 0);
  CHECK(reason.value().variable == VAR_X2);
}

int main(int argc, char **argv) {
  ANSI::Init();

  CheckPolynomials("septopert");
  CheckPolynomials("tetoct");
  CheckPolynomials("triakis");
  TestOutside();

  Print("OK\n");
  return 0;
}
