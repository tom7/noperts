// The deltoidal hexecontahedron is a limit of Rupert polyhedra: if
// its twelve 5-fold vertices move outward by the factor 1 + eta, the
// solid is Rupert, at least for the small eta > 0 that this tries. It
// keeps its icosahedral symmetry, and its kites fold slightly. So
// there is no neighborhood of the solid that contains only noperts.
//
// The passages are next to a tie. Let x be normal to a plane through
// two opposite 5-fold vertices and two opposite 2-fold vertices, and
// let u be a view from a wedge around x. The product of the
// half-turns around x and u takes the solid to one whose shadow along
// u is inside that of the solid, and touches it, so its clearance is
// exactly 0. This computes the tie for one u.
//
// For eta = 1/1000 a search found the pose PASSAGE below. For another
// eta we take the pose between the tie and this one, in proportion to
// eta. Its clearance is about 0.0695 eta.
//
// This is a numerical check, not a part of the proof. If the vertices
// move inward, this tie has a negative clearance; we don't know
// whether these solids are Rupert.

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iterator>
#include <optional>
#include <string_view>
#include <utility>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "real.h"

using RealVec2 = std::array<Real, 2>;

// The vertices with 5, 3 and 4 edges, which are on the 5-fold, 3-fold and
// 2-fold axes.
struct Hexecontahedron {
  std::vector<RealVec> fold5, fold3, fold2;
};

static bool Close(const Real &a, const Real &b) {
  static const Real TOLERANCE = PowerOf10(-80);
  return Abs(a - b) < TOLERANCE;
}

// David McCooey's coordinates: all signs and cyclic shifts of five points.
static Hexecontahedron McCooey() {
  const Real r = Sqrt(5);
  const std::array<RealVec, 5> points = {
    RealVec{0, 0, r},
    RealVec{0, (Real(15) + r) / 22, (Real(25) + Real(9) * r) / 22},
    RealVec{(Real(5) + r) / 6, 0, (Real(5) + Real(3) * r) / 6},
    RealVec{(Real(5) - r) / 4, r / 2, (Real(5) + r) / 4},
    RealVec{(Real(5) + Real(4) * r) / 11, (Real(5) + Real(4) * r) / 11,
            (Real(5) + Real(4) * r) / 11}};

  std::vector<RealVec> vertices;
  for (const RealVec &point : points) {
    for (int signs = 0; signs < 8; signs++) {
      RealVec v = point;
      for (int i = 0; i < 3; i++) {
        if (signs >> i & 1) v[i] = -v[i];
      }
      for (int shift = 0; shift < 3; shift++) {
        if (std::find(vertices.begin(), vertices.end(), v) == vertices.end()) {
          vertices.push_back(v);
        }
        v = {v[2], v[0], v[1]};
      }
    }
  }
  CHECK(vertices.size() == 62) << vertices.size();

  Hexecontahedron solid;
  const Real norm5 = Norm(points[2]), norm2 = Norm(points[0]);
  for (const RealVec &v : vertices) {
    const Real norm = Norm(v);
    std::vector<RealVec> *kind = Close(norm, norm5) ? &solid.fold5 :
      Close(norm, norm2) ? &solid.fold2 : &solid.fold3;
    kind->push_back(v);
  }
  CHECK(solid.fold5.size() == 12 && solid.fold2.size() == 30);
  return solid;
}

static RealVec InFrame(const std::array<RealVec, 3> &frame, const RealVec &v) {
  return {Dot(frame[0], v), Dot(frame[1], v), Dot(frame[2], v)};
}

// The largest norm is 1 - 10^-9. The z axis is a 5-fold axis, the x axis is a
// 2-fold one, and there is a 5-fold vertex with x = 0, y < 0 and z > 0. (For
// half of the 2-fold axes it has y > 0.) The numbers below are for this
// position.
static Hexecontahedron Solid() {
  const Hexecontahedron solid = McCooey();
  const RealVec z = Unit(solid.fold5[0]);

  std::optional<std::array<RealVec, 3>> frame;
  for (const RealVec &v : solid.fold2) {
    if (!Close(Dot(v, z), 0)) continue;
    const RealVec x = Unit(v);
    const std::array<RealVec, 3> candidate = {x, Cross(z, x), z};
    for (const RealVec &w : solid.fold5) {
      const RealVec image = InFrame(candidate, w);
      if (Close(image[0], 0) && image[1] < 0 && !Close(image[1], 0) &&
          image[2] > 0) {
        frame = candidate;
      }
    }
  }
  CHECK(frame.has_value());

  const Real scale = (Real(1) - PowerOf10(-9)) / Norm(solid.fold5[0]);
  Hexecontahedron turned;
  for (const auto &[from, to] : {
      std::make_pair(&solid.fold5, &turned.fold5),
      std::make_pair(&solid.fold3, &turned.fold3),
      std::make_pair(&solid.fold2, &turned.fold2)}) {
    for (const RealVec &v : *from) {
      to->push_back(scale * InFrame(frame.value(), v));
    }
  }
  return turned;
}

// A rotation vector is the axis times the angle.
static RealVec Rotate(const RealVec &rotation, const RealVec &v) {
  const Real angle = Norm(rotation);
  const RealVec axis = Unit(rotation);
  const auto &[c, s] = CosSin(angle);
  return c * v + s * Cross(axis, v) + (Dot(axis, v) * (Real(1) - c)) * axis;
}

static RealVec DecimalVec(const std::array<std::string_view, 3> &decimals) {
  return {Real::FromDecimal(decimals[0]), Real::FromDecimal(decimals[1]),
          Real::FromDecimal(decimals[2])};
}

// The view along which both shadows are taken.
static RealVec View() {
  return Unit(DecimalVec(
      {"0.550514665573163", "0.240411776415775", "0.799459680502700"}));
}

// The rotation of the inner solid for eta = 1/1000.
static constexpr int64_t PASSAGE_INVERSE_ETA = 1000;
static RealVec Passage() {
  return Real::FromDecimal("0.29777989521899473") * Unit(DecimalVec(
      {"0.780519048871", "-0.489211602134", "-0.389181220882"}));
}

// The rotation of the tie that is closest to the passage.
static RealVec Tie(const Hexecontahedron &solid) {
  const RealVec view = View(), passage = Passage();
  std::optional<RealVec> best;
  Real best_distance = 0;
  for (const RealVec &a : solid.fold5) {
    for (const RealVec &b : solid.fold2) {
      const RealVec normal = Cross(a, b);
      if (Close(Norm(normal), 0)) continue;
      // The product of the half-turns is the rotation by twice the angle
      // between the axes. The opposite normal is the case of -a.
      const RealVec x = Unit(normal);
      const Real cosine = Dot(view, x);
      const RealVec product = Cross(x, view);
      Real angle = Real::FromRat(
          BigRat::FromDouble(std::acos(cosine.ToDouble())));
      for (int i = 0; i < 8; i++) {
        const auto &[c, s] = CosSin(angle);
        angle = angle + (c - cosine) / s;
      }

      for (int sign : {1, -1}) {
        const RealVec rotation = (Real(2 * sign) * angle) * Unit(product);
        const Real distance = Norm(rotation - passage);
        if (!best.has_value() || distance < best_distance) {
          best = rotation;
          best_distance = distance;
        }
      }
    }
  }
  CHECK(best_distance < PowerOf10(-2));
  return best.value();
}

// Twice the area of a triangle, positive if it is counterclockwise.
static Real Area(const RealVec2 &a, const RealVec2 &b, const RealVec2 &c) {
  return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
}

// Counterclockwise.
static std::vector<RealVec2> ConvexHull(std::vector<RealVec2> points) {
  std::sort(points.begin(), points.end());
  std::vector<RealVec2> hull;
  for (int side = 0; side < 2; side++) {
    std::vector<RealVec2> chain;
    for (const RealVec2 &p : points) {
      while (chain.size() >= 2 &&
             Area(chain[chain.size() - 2], chain.back(), p) <= 0) {
        chain.pop_back();
      }
      chain.push_back(p);
    }
    // The last point is the first one of the other side.
    hull.insert(hull.end(), chain.begin(), std::prev(chain.end()));
    std::reverse(points.begin(), points.end());
  }
  return hull;
}

// The distance from the border of the outer shadow to the closest vertex of the
// inner one; negative if a vertex is outside.
static Real Clearance(const Hexecontahedron &solid, const Real &eta,
                      const RealVec &rotation) {
  const RealVec view = View();
  const RealVec e1 = Unit(Cross(view, {0, 0, 1}));
  const RealVec e2 = Cross(view, e1);
  std::vector<RealVec2> outer, inner;
  auto AddVertices = [&](const std::vector<RealVec> &vertices,
                         const Real &factor) {
    for (const RealVec &vertex : vertices) {
      const RealVec v = factor * vertex;
      const RealVec image = Rotate(rotation, v);
      outer.push_back({Dot(v, e1), Dot(v, e2)});
      inner.push_back({Dot(image, e1), Dot(image, e2)});
    }
  };
  AddVertices(solid.fold5, Real(1) + eta);
  AddVertices(solid.fold3, 1);
  AddVertices(solid.fold2, 1);

  const std::vector<RealVec2> hull = ConvexHull(outer);
  std::optional<Real> least;
  for (size_t i = 0; i < hull.size(); i++) {
    const RealVec2 &a = hull[i], &b = hull[(i + 1) % hull.size()];
    const Real x = b[0] - a[0], y = b[1] - a[1];
    const Real length = Sqrt(x * x + y * y);
    for (const RealVec2 &p : inner) {
      const Real distance = Area(a, b, p) / length;
      if (!least.has_value() || distance < least.value()) least = distance;
    }
  }
  return least.value();
}

int main(int argc, char **argv) {
  ANSI::Init();
  CHECK(argc == 1) << "This takes no arguments.";
  const Hexecontahedron solid = Solid();
  const RealVec tie = Tie(solid);
  const RealVec passage = Passage();

  const Real tie_clearance = Clearance(solid, 0, tie);
  Print("tie, eta = 0: clearance {:.3e} (0 up to rounding)\n",
        tie_clearance.ToDouble());
  bool ok = Close(tie_clearance, 0);

  for (int digits : {3, 4, 6, 9, 12, 18}) {
    const Real eta = PowerOf10(-digits);
    const RealVec rotation =
      tie + (eta * Real(PASSAGE_INVERSE_ETA)) * (passage - tie);
    const Real clearance = Clearance(solid, eta, rotation);
    const bool is_passage = clearance > 0 && !Close(clearance, 0);
    Print("eta = 1e-{}: clearance {:.6e} = {:.5f} eta: {}\n", digits,
          clearance.ToDouble(), (clearance / eta).ToDouble(),
          is_passage ? "Rupert (strict passage)" : "no passage at this pose");
    if (!is_passage) ok = false;
  }

  Print("{}\n", ok ? "OK" : "FAILED");
  return ok ? 0 : EXIT_FAILURE;
}
