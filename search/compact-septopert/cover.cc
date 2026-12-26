// Tests with random poses that the local charts (cert/*.txt) cover the
// neighbourhoods of the special views that the main cover leaves to them (the
// LOCAL_REGIONS of the solid). Each pose has to be in a leaf of a chart, and
// the polynomials of that chart have to give the pose. Floating point; not part
// of the proof.
//
// A view is n = (1, p, q) with -1 <= q <= p <= 1; a rotation is the vector part
// w of a quaternion with scalar part 1. The coordinates in a chart are computed
// here from the definition of the charts, not from the polynomials.

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdlib>
#include <format>
#include <map>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include "ansi.h"
#include "arcfour.h"
#include "base/logging.h"
#include "base/print.h"
#include "bignum/big.h"
#include "bignum/polynomial.h"
#include "local-cert.h"
#include "randutil.h"

#ifndef SOLID
#define SOLID "solid-septopert.h"
#endif
#include SOLID

static constexpr int NUM_SAMPLES = 20000;
static constexpr double EPSILON = 1e-9;

using Vec3 = std::array<double, 3>;

static double Dot3(const Vec3 &a, const Vec3 &b) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

static Vec3 Cross3(const Vec3 &a, const Vec3 &b) {
  return {a[1] * b[2] - a[2] * b[1],
          a[2] * b[0] - a[0] * b[2],
          a[0] * b[1] - a[1] * b[0]};
}

static double MaxAbs(const Vec3 &a) {
  return std::max({std::abs(a[0]), std::abs(a[1]), std::abs(a[2])});
}

// The numbers y with v = y0 r0 + y1 r1 + y2 r2.
static Vec3 Coordinates(const std::array<Vec3, 3> &r, const Vec3 &v) {
  const double det = Dot3(r[0], Cross3(r[1], r[2]));
  return {Dot3(v, Cross3(r[1], r[2])) / det,
          Dot3(v, Cross3(r[2], r[0])) / det,
          Dot3(v, Cross3(r[0], r[1])) / det};
}

// The kinds of special views, as in inLoc in far.cc.
enum RegionKind {
  MIRROR = 0,
  AXIS = 1,
  ARC = 2,
  STRIP = 3,
  EDGE = 4,
};

struct LocalRegion {
  int kind = 0;
  // The largest view offset.
  double offset = 0.0;
  // The largest components of the rotation: the first two, and the third.
  double tilt = 0.0, spin = 0.0;
  // For a curve of special views, the range of its parameter.
  double t0 = 0.0, t1 = 0.0;
};

static const LocalRegion LOCAL[] = {LOCAL_REGIONS};

// The geometry of a family of charts. The view is e + s (t1 b1 + t2 b2), or
// e + t b2 + s x b1 for a curve; the rotation is
// scale s r (u0 w0 + u1 w1 + u2 w2), where u2 also has the factor
// `spin_factor` s if that isn't 0.
struct ChartFamily {
  bool curve = false;
  Vec3 e, b1, b2;
  std::array<Vec3, 3> w;
  double scale = 1.0;
  double spin_factor = 0.0;
};

static constexpr std::array<Vec3, 3> UNIT_AXES = {{
  {1, 0, 0}, {0, 1, 0}, {0, 0, 1}}};
static constexpr std::array<Vec3, 3> TRIAD_AXES = {{
  {1, -1, 0}, {1, 1, -2}, {1, 1, 1}}};

static const std::map<std::string, ChartFamily> FAMILIES = {
  {"M", {.e = {1, 0, -1}, .b1 = {0, 1, 0}, .b2 = {0, 0, 1},
         .w = {{{0, 1, 0}, {1, 0, 1}, {1, 0, -1}}},
         .scale = 0.5, .spin_factor = 4}},
  {"A1", {.e = {1, 1, 1}, .b1 = {1, 1, -2}, .b2 = {2, 0, -2},
          .w = TRIAD_AXES}},
  {"A2", {.e = {1, 1, 1}, .b1 = {2, 0, -2}, .b2 = {1.5, -0.75, -0.75},
          .w = TRIAD_AXES}},
  {"U", {.e = {1, 0, 0}, .b1 = {0, 1, 0}, .b2 = {0, 0, 1},
         .w = {{{0, 1, 0}, {0, 0, 1}, {1, 0, 0}}},
         .scale = 0.5, .spin_factor = 8}},
  {"G", {.e = {11, 4, -3}, .b1 = {0, 11, 0}, .b2 = {0, 0, 11},
         .w = UNIT_AXES, .scale = 0.5}},
  {"R", {.curve = true, .e = {1, 0, 0}, .b1 = {0, 1, 0}, .b2 = {0, 0, -1},
         .w = UNIT_AXES, .scale = 0.5}},
  {"P", {.curve = true, .e = {2, 1, 0}, .b1 = {1, -2, 1}, .b2 = {-1, 2, 5},
         .w = UNIT_AXES}},
};

// Region, view face and rotation face.
using ChartKey = std::tuple<int, int, int>;

struct ChartPoint {
  ChartKey key;
  // s, x1, x2, a, b.
  std::array<double, 5> x = {0, 0, 0, 0, 0};
};

// The chart of the family that has the pose, and the pose in its coordinates.
static ChartPoint Locate(const ChartFamily &family, const Vec3 &n,
                         const Vec3 &w) {
  const Vec3 y = Coordinates({family.e, family.b1, family.b2}, n);
  // The view offset.
  const double c1 = y[1] / y[0], c2 = y[2] / y[0];

  // The rotation in the family's directions, for a given s.
  Vec3 u = Coordinates(family.w, w);
  for (double &z : u) z /= family.scale;
  auto Weighted = [&](double s) -> Vec3 {
    const double spin =
      family.spin_factor > 0 ? s * family.spin_factor : 1.0;
    return {u[0] / s, u[1] / s, u[2] / (s * spin)};
  };

  // Which of c1 and c2 are the offset that s measures.
  const double view_size =
    family.curve ? std::abs(c1) : std::max(std::abs(c1), std::abs(c2));

  ChartPoint point;
  auto SetRotation = [&point](const Vec3 &z, int region, int view_face) {
    int axis = 0;
    for (int i = 1; i < 3; i++) {
      if (std::abs(z[i]) > std::abs(z[axis])) axis = i;
    }
    const double size = MaxAbs(z);
    int next = 3;
    for (int i = 0; i < 3; i++) {
      if (i != axis) point.x[next++] = size > 0 ? z[i] / size : 0.0;
    }
    point.key = {region, view_face, 2 * axis + (z[axis] < 0 ? 1 : 0)};
  };

  // Region 2: s is the size of the view offset, and the rotation is smaller.
  if (view_size > 0) {
    const Vec3 z = Weighted(view_size);
    const double r = MaxAbs(z);
    if (r <= 1) {
      int view_face = 0;
      double x1 = 0.0;
      if (family.curve) {
        view_face = c1 < 0 ? 1 : 0;
        x1 = c2;

      } else if (std::abs(c1) == view_size) {
        view_face = c1 < 0 ? 1 : 0;
        x1 = c2 / view_size;

      } else {
        view_face = c2 < 0 ? 3 : 2;
        x1 = c1 / view_size;
      }
      point.x[0] = view_size;
      point.x[1] = x1;
      point.x[2] = r;
      SetRotation(z, 2, view_face);
      return point;
    }
  }

  // Region 1: s is the size of the rotation.
  const double spin_size = family.spin_factor > 0 ?
    std::sqrt(std::abs(u[2]) / family.spin_factor) : std::abs(u[2]);
  const double s = std::max({std::abs(u[0]), std::abs(u[1]), spin_size});
  point.x[0] = s;
  point.x[1] = family.curve ? c2 : c1 / s;
  point.x[2] = family.curve ? c1 / s : c2 / s;
  SetRotation(Weighted(s), 1, 0);
  return point;
}

// A polynomial for evaluation.
struct FloatPoly {
  explicit FloatPoly(const Polynomial &p) {
    for (const auto &[term, coefficient] : p.sum) {
      Monomial &m = monomials.emplace_back();
      m.coefficient = coefficient.ToDouble();
      for (int i = 0; i < 5; i++) {
        auto it = term.product.find(CHART_VARIABLES[i]);
        if (it != term.product.end()) m.exponents[i] = it->second;
      }
    }
  }

  double Eval(const std::array<double, 5> &x) const {
    double sum = 0.0;
    for (const Monomial &m : monomials) {
      double value = m.coefficient;
      for (int i = 0; i < 5; i++) value *= std::pow(x[i], m.exponents[i]);
      sum += value;
    }
    return sum;
  }

 private:
  struct Monomial {
    double coefficient = 0.0;
    std::array<int, 5> exponents = {0, 0, 0, 0, 0};
  };
  std::vector<Monomial> monomials;
};

struct FloatChart {
  struct Box {
    std::array<double, 5> lo = {}, hi = {};
    bool outside = false;
  };

  explicit FloatChart(const LocalChart &chart) {
    for (int i = 0; i < 3; i++) {
      view.emplace_back(chart.view[i]);
      rotation.emplace_back(chart.rotation[i]);
    }
    AddBoxes(chart.tree, chart.root);
  }

  std::vector<FloatPoly> view, rotation;
  // The leaves of the tree.
  std::vector<Box> boxes;

 private:
  void AddBoxes(const ChartTree &tree, const ChartBox &box) {
    if (tree.kind == ChartTree::Kind::SPLIT) {
      const auto &[low, high] = SplitBox(box, tree.axis);
      AddBoxes(*tree.low, low);
      AddBoxes(*tree.high, high);
      return;
    }

    Box &leaf = boxes.emplace_back();
    leaf.outside = tree.kind == ChartTree::Kind::OUTSIDE;
    for (int i = 0; i < 5; i++) {
      leaf.lo[i] = box[i].lo.ToDouble();
      leaf.hi[i] = box[i].hi.ToDouble();
    }
  }
};

struct ChartSet {
  explicit ChartSet(const std::string &dir) {
    for (const char *file : {"A1", "A2", "P", "R", "R0", "G", "M", "U"}) {
      for (const LocalChart &chart :
             ReadLocalCharts(std::format("{}/{}.txt", dir, file))) {
        const ChartKey key = {
          chart.region, chart.view_face, chart.rotation_face};
        CHECK(charts[file].emplace(key, FloatChart(chart)).second) <<
          chart.name << " appears twice in " << file;
      }
    }
  }

  // "ok" if a leaf of the file's charts contains the pose.
  std::string Look(const std::string &file, const Vec3 &n,
                   const Vec3 &w) const {
    // R0 has more charts for the family R.
    const ChartPoint point =
      Locate(FAMILIES.at(file == "R0" ? "R" : file), n, w);
    const auto &[region, view_face, rotation_face] = point.key;
    const std::string where =
      std::format("{}{}{}{}", file, region, view_face, rotation_face);

    const std::map<ChartKey, FloatChart> &file_charts = charts.at(file);
    auto it = file_charts.find(point.key);
    if (it == file_charts.end()) return "no chart " + where;
    const FloatChart &chart = it->second;

    Vec3 chart_n = {0, 0, 0}, chart_w = {0, 0, 0};
    for (int i = 0; i < 3; i++) {
      chart_n[i] = chart.view[i].Eval(point.x);
      chart_w[i] = chart.rotation[i].Eval(point.x);
      CHECK(std::abs(chart_w[i] - w[i]) < EPSILON) << where <<
        " has another rotation than the definition.";
    }
    CHECK(MaxAbs(Cross3(chart_n, n)) < EPSILON && Dot3(chart_n, n) > 0) <<
      where << " has another view than the definition.";

    for (const FloatChart::Box &box : chart.boxes) {
      bool inside = true;
      for (int i = 0; i < 5; i++) {
        if (point.x[i] < box.lo[i] - EPSILON ||
            point.x[i] > box.hi[i] + EPSILON) inside = false;
      }
      if (inside) return box.outside ? "marked as outside " + where : "ok";
    }
    return "not in the root box " + where;
  }

 private:
  std::map<std::string, std::map<ChartKey, FloatChart>> charts;
};

// A random pose in the region. The view may be outside of the chamber.
static std::pair<Vec3, Vec3> RandomPose(ArcFour *rc,
                                        const LocalRegion &region) {
  auto Uniform = [rc](double lo, double hi) {
    return lo + (hi - lo) * RandDouble(rc);
  };
  // In [0.001, 1], and small numbers are as likely as large ones.
  auto RandomSize = [&]() { return std::pow(10.0, Uniform(-3, 0)); };

  // Either both offsets are small, or only that of the view.
  const double view_size = RandomSize();
  const double rotation_size = RandDouble(rc) < 0.7 ? RandomSize() : 1.0;

  const double offset = region.offset * view_size;
  const double z0 = Uniform(-1, 1) * region.tilt * rotation_size;
  const double z1 = Uniform(-1, 1) * region.tilt * rotation_size;
  const double z2 = Uniform(-1, 1) * region.spin * rotation_size;

  Vec3 n = {0, 0, 0};
  // This is for the views that have no other axis.
  Vec3 w = {z2, z0, z1};
  switch (region.kind) {
  case MIRROR:
    n = {1, Uniform(-1, 1) * offset, -1 + Uniform(0, 1) * offset};
    w = {z1 + z2, z0, z1 - z2};
    break;

  case AXIS: {
    const double t1 = Uniform(0, 1) * offset;
    const double t2 = Uniform(0, 1) * offset;
    n = {1 + t1 + t2, 1 - t1 + t2, 1 - 2 * t2};
    w = {z0 + z1 + z2, -z0 + z1 + z2, -2 * z1 + z2};
    break;
  }

  case ARC: {
    // From (1, 0, offset) along the arc (1, 0, -t).
    double q = Uniform(-region.t1, region.offset);
    if (RandDouble(rc) < 0.5) q *= view_size;
    n = {1, Uniform(-1, 1) * offset, q};
    break;
  }

  case STRIP: {
    const double t = Uniform(region.t0, region.t1);
    const double x = Uniform(-1, 1) * offset;
    n = {2 - t + x, 1 + 2 * t - 2 * x, 5 * t + x};
    break;
  }

  case EDGE:
    n = {1, 4.0 / 11 + Uniform(-1, 1) * offset,
         -3.0 / 11 + Uniform(-1, 1) * offset};
    break;

  default:
    LOG(FATAL) << "Unknown region " << region.kind;
  }
  return {{1, n[1] / n[0], n[2] / n[0]}, w};
}

// The result of looking up the pose in the charts for the region.
static std::string LookInRegion(const ChartSet &charts,
                                const LocalRegion &region,
                                const Vec3 &n, const Vec3 &w) {
  const double p = n[1], q = n[2];
  switch (region.kind) {
  case MIRROR:
    return charts.Look("M", n, w);

  case AXIS:
    // Two wedges, on both sides of the plane 2 n1 = n0 + n2.
    return charts.Look(2 * p >= 1 + q ? "A1" : "A2", n, w);

  case ARC: {
    // The arc begins at the view (1, 0, 0), which has its own charts. One of
    // their rotation faces is covered by the arc's.
    if (q < -region.offset) return charts.Look("R", n, w);
    const ChartKey gap = {2, 3, 3};
    if (Locate(FAMILIES.at("U"), n, w).key == gap) {
      return charts.Look("R0", n, w);
    }
    return charts.Look("U", n, w);
  }

  case STRIP:
    return charts.Look("P", n, w);

  case EDGE:
    return charts.Look("G", n, w);

  default:
    LOG(FATAL) << "Unknown region " << region.kind;
  }
}

int main(int argc, char **argv) {
  ANSI::Init();
  CHECK(argc == 2) << "Usage: ./cover.exe cert";
  const ChartSet charts(argv[1]);
  ArcFour rc("cover");
  rc.Discard(1024);

  bool all_ok = true;
  for (const LocalRegion &region : LOCAL) {
    std::map<std::string, int> counts;
    int in_chamber = 0;
    for (int i = 0; i < NUM_SAMPLES; i++) {
      const auto &[n, w] = RandomPose(&rc, region);
      if (!(-1 <= n[2] && n[2] <= n[1] && n[1] <= 1)) continue;
      in_chamber++;
      counts[LookInRegion(charts, region, n, w)]++;
    }

    Print("region {}: {} poses\n", region.kind, in_chamber);
    CHECK(in_chamber > 0) << "The samples don't test region " << region.kind;
    for (const auto &[outcome, count] : counts) {
      Print("  {} {}\n", count, outcome);
      if (outcome != "ok") all_ok = false;
    }
  }

  if (!all_ok) {
    Print(ARED("Some poses aren't covered.") "\n");
    return 1;
  }
  Print(AGREEN("OK") "\n");
  return 0;
}
