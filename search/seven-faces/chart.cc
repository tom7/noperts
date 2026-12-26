#include "chart.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <initializer_list>
#include <string_view>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "formulas.h"

double Box::Half(int i) const { return std::ldexp(0.5, -level[i]); }

Point Box::Center() const {
  Point center;
  for (int i = 0; i < NUM_PARAMETERS; i++) {
    center[i] = std::ldexp((double)place[i] + 0.5, -level[i]);
  }
  return center;
}

std::pair<Box, Box> Box::Halves(int axis) const {
  Box low = *this;
  low.level[axis]++;
  low.place[axis] *= 2;
  Box high = low;
  high.place[axis]++;
  return {low, high};
}

bool Chart::IsSmall(const Box &box) const {
  if (family != Family::TRIANGLE) return false;
  // x_0 + x_1 (1 + x_2) <= 3/8 at the upper end. This is exact for all boxes
  // that are large enough for the search.
  Point end = box.Center();
  for (int i = 0; i < NUM_PARAMETERS; i++) end[i] += box.Half(i);
  return end[0] + end[1] * (1 + end[2]) <= 0.375;
}

namespace {

// Computes only the degree.
struct DegreeOnly {
  Degree degree = {};

  explicit DegreeOnly(int) {}
  explicit DegreeOnly(const Degree &degree) : degree(degree) {}

  friend DegreeOnly operator+(const DegreeOnly &a, const DegreeOnly &b) {
    DegreeOnly sum(0);
    for (int i = 0; i < NUM_PARAMETERS; i++) {
      sum.degree[i] = std::max(a.degree[i], b.degree[i]);
    }
    return sum;
  }
  friend DegreeOnly operator-(const DegreeOnly &a, const DegreeOnly &b) {
    return a + b;
  }
  friend DegreeOnly operator*(const DegreeOnly &a, const DegreeOnly &b) {
    DegreeOnly product(0);
    for (int i = 0; i < NUM_PARAMETERS; i++) {
      product.degree[i] = a.degree[i] + b.degree[i];
    }
    return product;
  }
};

Degree DegreeOf(Family family, const Inequality &inequality) {
  Four<DegreeOnly> x = {DegreeOnly(0), DegreeOnly(0), DegreeOnly(0),
                        DegreeOnly(0)};
  for (int i = 0; i < NUM_PARAMETERS; i++) x[i].degree[i] = 1;
  // The numbers of the witness are linear in the parameters.
  const DegreeOnly number(Degree{1, 1, 1, 1});
  const std::array<DegreeOnly, NUM_WITNESS> witness = {
    number, number, number, number, number, number, number, number, number};
  return LeftSide(SevenFaces<DegreeOnly>(family, x), x[3], witness,
                  inequality).degree;
}

Kind MakeKind(Family family, std::initializer_list<int> front) {
  Kind kind;
  for (int f : front) kind.front |= 1 << f;
  auto IsFront = [&](int f) { return ((kind.front >> f) & 1) != 0; };

  for (int v = 0; v < NUM_VERTICES; v++) {
    for (int f : VertexFaces(family)[v]) {
      for (int g : VertexFaces(family)[v]) {
        if (IsFront(f) && !IsFront(g)) {
          kind.inequalities.push_back({.v = v, .f = f, .g = g});
        }
      }
    }
  }
  for (int f = 0; f < NUM_FACES; f++) {
    kind.inequalities.push_back(IsFront(f) ? Inequality{.f = f} :
                                Inequality{.g = f});
  }
  return kind;
}

Chart MakeChart(std::string_view name, Family family,
                std::initializer_list<std::initializer_list<int>> kinds,
                const std::vector<Box> &roots) {
  Chart chart{.name = name, .family = family, .roots = roots};
  for (const auto &front : kinds) {
    chart.kinds.push_back(MakeKind(family, front));
    for (const Inequality &inequality : chart.kinds.back().inequalities) {
      const Degree degree = DegreeOf(family, inequality);
      for (int i = 0; i < NUM_PARAMETERS; i++) {
        chart.degree[i] = std::max(chart.degree[i], degree[i]);
      }
    }
  }
  return chart;
}

}  // namespace

const Chart &GetChart(std::string_view name) {
  static const std::vector<Chart> *charts = new std::vector<Chart>{
    MakeChart("triangle", Family::TRIANGLE,
              {{3, 6}, {0, 5}, {0, 1, 3}, {0, 1, 2}, {3, 4, 6}}, {Box{}}),
    // The first parameter is in [0, 1/4] or in [1/4, 3/8].
    MakeChart("small-triangle", Family::SMALL_TRIANGLE,
              {{3, 6}, {0, 5}, {0, 1, 3}, {0, 1, 2}, {3, 4, 6}},
              {Box{.level = {2, 0, 0, 0}},
               Box{.level = {3, 0, 0, 0}, .place = {2, 0, 0, 0}}}),
    MakeChart("hexagon", Family::HEXAGON,
              {{1, 2, 3, 4, 6}, {1, 3, 4, 6}, {1, 3, 4}, {0, 1, 2},
               {0, 1, 2, 3, 4}, {0, 1, 3, 6}, {1, 3}, {0, 1, 3}, {3, 4, 6},
               {0, 3, 4, 5, 6}}, {Box{}}),
  };
  for (const Chart &chart : *charts) {
    if (chart.name == name) return chart;
  }
  LOG(FATAL) << "Unknown chart: " << name;
}
