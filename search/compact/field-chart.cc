#include "field-chart.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <map>
#include <optional>
#include <vector>

#include "base/logging.h"
#include "bignum/big-overloads.h"
#include "bignum/big.h"
#include "chart-poly.h"
#include "field-poly.h"
#include "vec3.h"

int FieldTree::Count(Kind which) const {
  int count = kind == which ? 1 : 0;
  for (const FieldTree &half : halves) count += half.Count(which);
  return count;
}

FieldPolyVec FieldCharts::InBasis(const Int3 &c) const {
  FieldPolyVec sum;
  for (int i = 0; i < 3; i++) {
    sum = Add(sum, Scale(basis[i], FieldPoly(c[i])));
  }
  return sum;
}

std::vector<std::vector<FieldPolyVec>> FieldCharts::AllVertices() const {
  std::vector<std::vector<FieldPolyVec>> solids = {vertices};
  solids.insert(solids.end(), more_vertices.begin(), more_vertices.end());
  return solids;
}

BigInt ParameterScale(const std::vector<FieldParameter> &parameters,
                      bool of_view) {
  BigInt scale(1);
  for (const FieldParameter &parameter : parameters) {
    if (parameter.of_view != of_view) continue;
    scale = BigInt::LCM(scale, CommonDenominator(parameter.value));
  }
  return scale;
}

FieldPoly NormSquared(const FieldChart &chart) {
  return chart.scalar * chart.scalar + Dot(chart.rotation, chart.rotation);
}

FieldPolyVec Turn(const FieldChart &chart, const FieldPolyVec &v) {
  const FieldPolyVec &u = chart.rotation;
  const FieldPoly two(2);
  const FieldPoly keep = chart.scalar * chart.scalar - Dot(u, u);
  return Add(Scale(v, keep),
             Add(Scale(u, two * Dot(u, v)),
                 Scale(Cross(u, v), two * chart.scalar)));
}

FieldPoly CellInequality(const FieldChart &chart) {
  CHECK(chart.mirror.has_value()) << chart.name << " has no mirror.";
  const FieldPolyVec &m = chart.mirror.value();
  const FieldPolyVec &n = chart.view;
  const FieldPoly t = chart.scalar * Dot(n, m) +
    Dot(chart.rotation, Cross(m, n));
  return Dot(m, m) * chart.scalar * chart.scalar * Dot(n, n) - t * t;
}

std::optional<FieldDirection> FindDirection(const FieldCharts &charts,
                                            const FieldChart &chart,
                                            const ChartBox &box,
                                            const FieldWitness &witness) {
  int power = MAX_FIELD_POWER;
  for (const FieldContact &contact : witness.contacts) {
    power = std::min(power, contact.power);
  }
  for (int k = 0; k < (int)witness.contacts.size(); k++) {
    const FieldContact &contact = witness.contacts[k];
    if (contact.power != power) continue;
    const FieldPolyVec direction =
      Cross(chart.view, charts.InBasis(contact.c));
    for (int i = 0; i < 3; i++) {
      const FieldPoly p = Dot(direction, charts.basis[i]);
      for (int sign : {1, -1}) {
        const CornerPoly values =
          AtCorners(charts.field, FieldPoly(sign) * p);
        if (IsPositive(values, box)) return FieldDirection{k, i, sign};
      }
    }
  }
  return std::nullopt;
}

std::optional<int> FindRegion(const Field &field, const FieldChart &chart,
                              const ChartBox &box) {
  for (int r = 0; r < (int)chart.regions.size(); r++) {
    bool inside = true;
    for (const FieldPoly &p : chart.regions[r].inequalities) {
      inside = inside && IsNonnegative(AtCorners(field, p), box);
    }
    if (inside) return r;
  }
  return std::nullopt;
}

// The conditions that depend on the vertices.
static bool TestSolid(const FieldCharts &charts, const FieldChart &chart,
                      const std::vector<FieldPolyVec> &vertices,
                      const ChartBox &box, const FieldWitness &witness) {
  auto Nonnegative = [&](const FieldPoly &p) {
    return IsNonnegative(AtCorners(charts.field, p), box);
  };

  FieldPoly total;
  const FieldPoly norm = NormSquared(chart);
  for (const FieldContact &contact : witness.contacts) {
    const FieldPolyVec direction =
      Cross(chart.view, charts.InBasis(contact.c));
    const FieldPolyVec &outer = vertices[contact.outer];
    for (const FieldPolyVec &v : vertices) {
      if (!Nonnegative(Dot(direction, outer - v))) return false;
    }
    FieldPoly value = Dot(direction,
                          Turn(chart, vertices[contact.inner]) -
                          Scale(outer, norm));
    if (contact.power == 1) value = value * FieldPoly::Variable(0);
    total = total + value;
  }

  const auto &[l0, l1] = witness.multipliers;
  if (l0 != 0 || l1 != 0) {
    const int k = chart.multiplier_variable;
    if (l0 < 0 || l1 < 0 || box.lo[k] < 0.0) return false;
    if (!chart.mirror.has_value()) return false;
    total = total - (FieldPoly(l0) + FieldPoly(l1) * FieldPoly::Variable(k)) *
      CellInequality(chart);
  }
  return Nonnegative(total);
}

bool TestFieldLeaf(const FieldCharts &charts, const FieldChart &chart,
                   const ChartBox &box, const FieldWitness &witness) {
  std::map<int, Vec<BigInt>> sums;
  for (const FieldContact &contact : witness.contacts) {
    if (contact.power < 0 || contact.power > MAX_FIELD_POWER) return false;
    auto [it, fresh] = sums.try_emplace(
        contact.power, Vec<BigInt>{BigInt(0), BigInt(0), BigInt(0)});
    for (int i = 0; i < 3; i++) it->second[i] += contact.c[i];
  }
  for (const auto &[power, sum] : sums) {
    for (const BigInt &x : sum) {
      if (x != 0) return false;
    }
  }
  for (const std::vector<FieldPolyVec> &vertices : charts.AllVertices()) {
    if (!TestSolid(charts, chart, vertices, box, witness)) return false;
  }
  return FindDirection(charts, chart, box, witness).has_value();
}
