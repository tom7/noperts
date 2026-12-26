#include "chart.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <format>
#include <optional>
#include <vector>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "chart-poly.h"
#include "chart-spec.h"
#include "solid.h"
#include "vec3.h"

static Poly Power(const Poly &p, int exponent) {
  Poly power(1);
  for (int i = 0; i < exponent; i++) power = power * p;
  return power;
}

static Poly Sign(int face) { return Poly(face % 2 == 0 ? 1 : -1); }

// Sets the view and the chamber. Returns r.
static Poly SetView(const ChartFamily &family, Chart *chart) {
  const Poly s = Poly::Variable(VAR_S);
  const Poly x1 = Poly::Variable(VAR_X1), x2 = Poly::Variable(VAR_X2);
  const bool first = chart->face.region == 1;
  const Poly sign = Sign(chart->face.view_face);

  // The view is e + c1 b1 + c2 b2. The chamber has the inequalities
  // A t1 + B t2 >= 0.
  Poly c1, c2, t1, t2;
  if (family.curve) {
    c1 = s * (first ? x2 : sign);
    c2 = x1;
    t1 = c2;
    t2 = c1;

  } else {
    if (first) {
      t1 = x1;
      t2 = x2;

    } else if (chart->face.view_face < 2) {
      t1 = sign;
      t2 = x1;

    } else {
      t1 = x1;
      t2 = sign;
    }
    c1 = s * t1;
    c2 = s * t2;
  }

  chart->view = Add(ToPoly(family.e), Add(Scale(ToPoly(family.b1), c1),
                                          Scale(ToPoly(family.b2), c2)));
  for (Poly &p : chart->view) p = Poly(BigRat(1, family.view_scale)) * p;
  for (const auto &[a, b] : family.chamber) {
    chart->chamber.push_back(Poly(a) * t1 + Poly(b) * t2);
  }
  return first ? Poly(1) : x2;
}

static void SetRotation(const ChartFamily &family, const Poly &r,
                        Chart *chart) {
  const Poly s = Poly::Variable(VAR_S);
  const int fixed_axis = chart->face.rotation_face / 2;
  int next = VAR_A;
  PolyVec u;
  for (int i = 0; i < 3; i++) {
    Poly coordinate = i == fixed_axis ? Sign(chart->face.rotation_face) :
      Poly::Variable(next++);
    if (i == 2) {
      coordinate =
        coordinate * Poly(family.spin_factor) * Power(s, family.spin_power);
    }
    u = Add(u, Scale(ToPoly(family.w[i]), coordinate));
  }
  chart->rotation = Scale(u, s * r);
  chart->scalar = family.scalar;
  chart->turn = Dot(chart->rotation, chart->rotation);
}

// 2 q^2 |n|^2 - (q (n.m) + u.(m0 n + m x n))^2, for the quaternion (q, u). See
// cell_reflections in solid.h.
static Poly CellInequality(const Chart &chart,
                           const std::array<int64_t, 4> &mirror) {
  const PolyVec m = ToPoly({mirror[1], mirror[2], mirror[3]});
  const PolyVec &n = chart.view;
  const Poly q = Poly(chart.scalar);
  const PolyVec v = Add(Scale(n, Poly(mirror[0])), Cross(m, n));
  const Poly trace = q * Dot(n, m) + Dot(chart.rotation, v);
  return Poly(2) * q * q * Dot(n, n) - trace * trace;
}

static PolyVec ToPoly(const Vec<BigRat> &v) {
  return {Poly(v[0]), Poly(v[1]), Poly(v[2])};
}

static Chart::Force MakeForce(const Chart &chart, const ForcePair &pair) {
  const PolyVec &n = chart.view, &u = chart.rotation;
  const Poly q = Poly(chart.scalar);
  const PolyVec inner = ToPoly(chart.vertices[pair.inner]);
  const PolyVec outer = ToPoly(chart.vertices[pair.outer]);

  // N v = (q^2 - |u|^2) v + 2 (u.v) u + 2 q (u x v).
  const PolyVec image =
    Add(Scale(inner, q * q - chart.turn),
        Add(Scale(u, Poly(2) * Dot(u, inner)),
            Scale(Cross(u, inner), Poly(2) * q)));
  const PolyVec gap = image - Scale(outer, q * q + chart.turn);

  // (n x c).y = c.(y x n)
  Chart::Force force = {.pair = pair};
  force.value = Scale(Cross(gap, n), Power(Poly::Variable(VAR_S), pair.power));
  for (const Vec<BigRat> &v : chart.vertices) {
    force.support.push_back(Cross(outer - ToPoly(v), n));
  }
  return force;
}

Chart MakeChart(const Solid &solid, const ChartFamily &family,
                const ChartFace &face) {
  CHECK(face.region == 1 || face.region == 2);
  Chart chart;
  chart.name = std::format("{} {} {} {}", family.name, face.region,
                           face.view_face, face.rotation_face);
  chart.face = face;
  chart.unit = BigRat(solid.multiplier_unit);
  chart.turn_weight = BigRat(1) / (chart.unit * family.view_scale);
  for (const Int3 &v : solid.vertices) {
    Vec<BigRat> scaled;
    for (int i = 0; i < 3; i++) scaled[i] = BigRat(v[i], solid.multiplier_unit);
    chart.vertices.push_back(scaled);
  }

  const Poly r = SetView(family, &chart);
  SetRotation(family, r, &chart);
  if (family.mirror.has_value()) {
    const Poly g = CellInequality(chart, family.mirror.value());
    chart.multipliers.push_back(g);
    if (face.region == 2) chart.multipliers.push_back(r * g);
  }

  const double size = family.size.ToDouble();
  const double low = family.wedge ? 0.0 : -1.0;
  chart.root.lo = {0.0, low, face.region == 2 ? 0.0 : low, -1.0, -1.0};
  chart.root.hi = {size, 1.0, 1.0, 1.0, 1.0};
  chart.denominators[VAR_S] = family.size.Denominator().ToInt().value();
  if (family.curve) {
    chart.root.lo[VAR_X1] = family.curve_low.ToDouble();
    chart.root.hi[VAR_X1] = family.curve_high.ToDouble();
    chart.weight[VAR_X1] =
      1.0 / (chart.root.hi[VAR_X1] - chart.root.lo[VAR_X1]);
    chart.denominators[VAR_X1] = family.curve_denominator;
  }
  for (int i = 0; i < 3; i++) {
    const BigRat ends[2] = {
      i == VAR_X1 && family.curve ? family.curve_low : BigRat(0),
      i == VAR_X1 && family.curve ? family.curve_high : family.size};
    for (const BigRat &x : ends) {
      CHECK(BigRat::FromDouble(x.ToDouble()) == x) << family.name <<
        ": the ranges have to be dyadic.";
    }
  }

  if (face.region == 2) chart.vanishing[VAR_X2] = 1;

  auto AddForce = [&chart](const ForcePair &pair) {
    const int num_vertices = (int)chart.vertices.size();
    CHECK(pair.inner >= 0 && pair.inner < num_vertices && pair.outer >= 0 &&
          pair.outer < num_vertices) << "There is no such vertex.";
    chart.forces.push_back(MakeForce(chart, pair));
  };
  for (int i = 0; i < solid.NumVertices(); i++) {
    if (std::find(family.unused.begin(), family.unused.end(), i) !=
        family.unused.end()) continue;
    for (int power = 0; power <= MAX_POWER; power++) AddForce({i, i, power});
  }
  for (const auto &[i, j] : family.loose) {
    for (int power = 1; power <= MAX_POWER; power++) AddForce({i, j, power});
  }

  for (const Chart::Force &force : chart.forces) {
    for (const Poly &p : force.value) RaiseDegree(p, &chart.degree);
    for (const PolyVec &support : force.support) {
      for (const Poly &p : support) RaiseDegree(p, &chart.support_degree);
    }
  }
  for (const Poly &p : chart.multipliers) RaiseDegree(p, &chart.degree);
  return chart;
}

bool Chart::CanHalve(const ChartBox &box, int axis) const {
  if (axis == VAR_S) return false;
  const double middle =
    (box.lo[axis] + box.hi[axis]) / 2.0 * (double)denominators[axis];
  return middle == std::floor(middle);
}

std::optional<OutsideReason> Outside(const Chart &chart, const ChartBox &box) {
  for (int k = 0; k < (int)chart.chamber.size(); k++) {
    const Poly &p = chart.chamber[k];

    // It is affine in each variable, so its maximum is at a corner.
    bool never_positive = true;
    for (int corner = 0; corner < 1 << VAR_A; corner++) {
      std::array<double, NUM_VARIABLES> x = box.lo;
      for (int i = 0; i < VAR_A; i++) {
        if (corner >> i & 1) x[i] = box.hi[i];
      }
      if (p.Eval(x) > 0.0) never_positive = false;
    }
    if (!never_positive) continue;

    // A variable that is only in a term c x_i with c > 0. If p = 0 at some
    // view of the box, then x_i is at the upper end there.
    for (int i = 0; i < VAR_A; i++) {
      if (box.hi[i] == chart.root.hi[i]) continue;
      bool found = false, linear = true;
      for (const auto &[e, coefficient] : p.terms) {
        if (e[i] == 0) continue;
        int total = 0;
        for (int exponent : e) total += exponent;
        if (total != 1 || BigRat::Sign(coefficient) < 0) linear = false;
        found = true;
      }
      if (found && linear) return OutsideReason{k, i};
    }
  }
  return std::nullopt;
}
