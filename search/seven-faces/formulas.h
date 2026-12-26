// The solids with seven faces and a symmetry of order three, and the
// inequalities for a view and a motion. These are the formulas of
// proof/MinimalityExtra/ThreefoldBoxes.lean and ThreefoldHexagon.lean.
//
// They are templates: R can be double, or a type that computes only the degree
// of the polynomials, or one for exact polynomials (see exact-leaf.cc).

#ifndef _SEVEN_FACES_FORMULAS_H
#define _SEVEN_FACES_FORMULAS_H

#include <array>
#include <utility>

#include "base/logging.h"

enum class Family {
  // A triangle on the axis; the second chart is for small solids.
  TRIANGLE,
  SMALL_TRIANGLE,
  // A hexagon on the axis.
  HEXAGON,
};

inline constexpr int NUM_FACES = 7;
inline constexpr int NUM_VERTICES = 10;

template <class R>
using Three = std::array<R, 3>;
template <class R>
using Four = std::array<R, 4>;

// The three faces of each vertex.
inline constexpr std::array<std::array<int, 3>, NUM_VERTICES>
TRIANGLE_VERTEX_FACES = {{
  {0, 1, 2}, {3, 4, 6}, {4, 5, 6}, {5, 3, 6}, {3, 4, 1},
  {4, 5, 2}, {5, 3, 0}, {0, 1, 3}, {1, 2, 4}, {2, 0, 5},
}};

inline constexpr std::array<std::array<int, 3>, NUM_VERTICES>
HEXAGON_VERTEX_FACES = {{
  {0, 1, 2}, {0, 3, 6}, {1, 4, 6}, {2, 5, 6}, {1, 3, 6},
  {2, 4, 6}, {0, 5, 6}, {0, 1, 3}, {1, 2, 4}, {2, 0, 5},
}};

inline constexpr const std::array<std::array<int, 3>, NUM_VERTICES> &
VertexFaces(Family family) {
  return family == Family::HEXAGON ? HEXAGON_VERTEX_FACES :
    TRIANGLE_VERTEX_FACES;
}

template <class R>
R Twice(const R &x) { return x + x; }

template <class R>
struct SevenFaces {
  // The parameters are x[0], x[1], x[2]. (The fourth one is for the motion.)
  SevenFaces(Family family_in, const Four<R> &x) :
    family(family_in), s(x[2]), m(R(2) - s), q(R(1) - s + s * s) {
    switch (family) {
    case Family::TRIANGLE:
      a = x[0];
      b = x[1] * (R(1) + s);
      rho = R(1);
      break;
    case Family::SMALL_TRIANGLE:
      a = R(1) - x[1];
      b = x[1];
      rho = x[0];
      break;
    case Family::HEXAGON:
      a = x[0];
      b = x[1] * (R(1) + s);
      rho = R(1);
      g = a * (R(1) - s);
      h = q + R(3) * g + b * m;
      beta = b;
      return;
    }
    h = b * m + a * q;
    g = rho * a;
    beta = rho * b;
  }

  // Twice the values of the normal at three directions.
  Three<R> Normal(int face) const {
    switch (face) {
    case 0: return {Twice(rho), R(0) - rho, R(2)};
    case 1: return {R(0) - rho, Twice(rho), R(2)};
    case 2: return {R(0) - rho, R(0) - rho, R(2)};
    case 3: return {R(1) - Twice(s), R(1) + s, R(0) - Twice(b)};
    case 4: return {s - R(2), R(1) - Twice(s), R(0) - Twice(b)};
    case 5: return {R(1) + s, s - R(2), R(0) - Twice(b)};
    case 6: return {R(0), R(0), R(-2)};
    default: LOG(FATAL) << "Bad face.";
    }
  }

  // The last coordinate is a common denominator.
  Four<R> Vertex(int v) const {
    return family == Family::HEXAGON ? HexagonVertex(v) : TriangleVertex(v);
  }

 private:
  Four<R> TriangleVertex(int v) const {
    const R o(0);
    switch (v) {
    case 0: return {o, o, R(1), R(1)};
    case 1: return {o - Twice(a * s), Twice(a - a * s), o, m};
    case 2: return {Twice(a * s - a), o - Twice(a), o, m};
    case 3: return {Twice(a), Twice(a * s), o, m};
    default: break;
    }

    if (v <= 6) {
      const R z = (R(1) - g) * (q * m);
      const R w = m * (q + beta * m);
      if (v == 4) return {o - Twice(h * s), Twice(h - h * s), z, w};
      if (v == 5) return {Twice(h * s - h), o - Twice(h), z, w};
      return {Twice(h), Twice(h * s), z, w};
    }

    const R z = m * m - g * q;
    const R w = m * (m + beta);
    if (v == 7) return {Twice(h), Twice(h), z, w};
    if (v == 8) return {o - Twice(h), o, z, w};
    return {o, o - Twice(h), z, w};
  }

  Four<R> HexagonVertex(int v) const {
    const R o(0);
    const R A = Twice(R(1) + g);
    const R B = Twice(s + Twice(g));
    const R C = Twice(R(1) - a);
    const R D = Twice(s - Twice(a));
    const R H = Twice(h);
    const R z = R(3) * ((R(1) - a) * (R(1) - s));
    const R w = m * (m + b);
    switch (v) {
    case 0: return {o, o, R(1), R(1)};
    case 1: return {A, B, o, m};
    case 2: return {o - B, A - B, o, m};
    case 3: return {B - A, o - A, o, m};
    case 4: return {o - D, C - D, o, m};
    case 5: return {D - C, o - C, o, m};
    case 6: return {C, D, o, m};
    case 7: return {H, H, z, w};
    case 8: return {o - H, o, z, w};
    case 9: return {o, o - H, z, w};
    default: LOG(FATAL) << "Bad vertex.";
    }
  }

  const Family family;
  R s, m, q;
  R a = R(0), b = R(0), rho = R(1), h = R(0), g = R(0), beta = R(0);
};

// The velocity of a vertex. The motion is a turn (3 numbers) and a shift (3).
template <class R>
Three<R> Velocity(const R &lambda, const std::array<R, 6> &motion,
                  const Four<R> &vertex) {
  const auto &[w0, w1, r, t0, t1, t2] = motion;
  const auto &[x, y, height, w] = vertex;
  const R z = lambda * height;
  return {
    Twice(z * w0 + r * (x - Twice(y)) + w * t0),
    Twice(z * w1 + r * (Twice(x) - y) + w * t1),
    Twice(w * t2) -
      (R(1) - lambda) * (w0 * (Twice(x) - y) + w1 * (Twice(y) - x)),
  };
}

template <class R>
R Pair(const Three<R> &a, const Three<R> &b) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

#endif
