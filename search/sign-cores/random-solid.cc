#include "random-solid.h"

#include <array>
#include <cmath>
#include <vector>

#include "algebra.h"
#include "arcfour.h"
#include "randutil.h"
#include "solid-type.h"

double Dot3(const Vec &a, const Vec &b) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}
Vec Cross3(const Vec &a, const Vec &b) {
  return {a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2],
          a[0] * b[1] - a[1] * b[0]};
}
Vec Minus3(const Vec &a, const Vec &b) {
  return {a[0] - b[0], a[1] - b[1], a[2] - b[2]};
}

Vec Solid::Basis(int v) const {
  if (v >= NORMAL) return normals[v - NORMAL];
  const auto &[a, b] = EdgeEnds(v);
  return Minus3(points[a], points[b]);
}

double Solid::Value(const AtomKey &k) const {
  const Vec a = Basis(k.v[0]);
  const Vec b = Basis(k.v[1]);
  if (k.kind == AtomKey::DOT) return Dot3(a, b);
  const Vec c = Basis(k.v[2]);
  if (k.kind == AtomKey::DET) return Dot3(Cross3(a, b), c);
  return Dot3(Cross3(a, b), Cross3(c, Basis(k.v[3])));
}

// Moves the points until the faces are flat. Returns the remaining error.
static double Flatten(const SolidType &type, std::array<Vec, 7> *points) {
  double error = 0.0;
  for (int round = 0; round < 200; round++) {
    error = 0.0;
    for (const std::vector<int> &c : type.cycles) {
      for (int i = 3; i < (int)c.size(); i++) {
        // The gradient of det(p1 - p0, p2 - p0, p3 - p0).
        const Vec &p0 = (*points)[c[0]];
        const Vec a = Minus3((*points)[c[1]], p0);
        const Vec b = Minus3((*points)[c[2]], p0);
        const Vec d = Minus3((*points)[c[i]], p0);
        const Vec ga = Cross3(b, d);
        const Vec gb = Cross3(d, a);
        const Vec gd = Cross3(a, b);
        const Vec g0 = {-ga[0] - gb[0] - gd[0], -ga[1] - gb[1] - gd[1],
          -ga[2] - gb[2] - gd[2]};
        const double value = Dot3(gd, d);
        const double norm =
          Dot3(ga, ga) + Dot3(gb, gb) + Dot3(gd, gd) + Dot3(g0, g0);
        if (norm < 1e-12) return 1.0;
        const double s = value / norm;
        for (int j = 0; j < 3; j++) {
          (*points)[c[0]][j] -= s * g0[j];
          (*points)[c[1]][j] -= s * ga[j];
          (*points)[c[2]][j] -= s * gb[j];
          (*points)[c[i]][j] -= s * gd[j];
        }
        error = std::max(error, std::abs(value));
      }
    }
    if (error < 1e-15) return error;
  }
  return error;
}

Solid RandomSolid(const SolidType &type, ArcFour *rc) {
  for (;;) {
    Solid solid;
    for (Vec &p : solid.points)
      for (double &x : p) x = RandDouble(rc) * 2.0 - 1.0;
    if (Flatten(type, &solid.points) > 1e-13) continue;
    bool ok = true;
    for (int t = 0; ok && t < type.NumFaces(); t++) {
      const std::vector<int> &c = type.cycles[t];
      const Vec n = Cross3(Minus3(solid.points[c[1]], solid.points[c[0]]),
                           Minus3(solid.points[c[2]], solid.points[c[0]]));
      for (int i = 0; i < 7; i++) {
        if (type.Contains(t, i)) continue;
        if (Dot3(n, Minus3(solid.points[i], solid.points[c[0]])) > -1e-4)
          ok = false;
      }
      for (int i = 0; ok && i < (int)c.size(); i++) {
        const Vec &p = solid.points[c[i]];
        const Vec &q = solid.points[c[(i + 1) % c.size()]];
        const Vec &r = solid.points[c[(i + 2) % c.size()]];
        if (Dot3(n, Cross3(Minus3(q, p), Minus3(r, p))) < 1e-6) ok = false;
      }
      solid.normals.push_back(n);
    }
    if (ok) return solid;
  }
}
