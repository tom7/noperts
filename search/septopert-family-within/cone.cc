#include "cone.h"

#include <cmath>
#include <optional>
#include <utility>
#include <vector>

namespace family {

namespace {

// Longer rays are given up. (This leaves room for MotionWorksFor.)
constexpr double MAX_LENGTH = 0x1p66;

Int Gcd(Int a, Int b) {
  if (a < 0) a = -a;
  if (b < 0) b = -b;
  while (b != 0) {
    const Int c = a % b;
    a = b;
    b = c;
  }
  return a;
}

// The primitive vector in the direction p u + q v.
std::optional<Ray> Combine(Int p, const Ray &u, Int q, const Ray &v) {
  Int g = Gcd(p, q);
  if (g > 1) {
    p /= g;
    q /= g;
  }
  if (std::abs((double)p) * Length(u) + std::abs((double)q) * Length(v) >
      0x1p125)
    return std::nullopt;
  Ray r;
  g = 0;
  for (int k = 0; k < 6; k++) {
    r[k] = p * u[k] + q * v[k];
    g = Gcd(g, r[k]);
  }
  if (g > 1)
    for (Int &x : r) x /= g;
  if (Length(r) > MAX_LENGTH) return std::nullopt;
  return r;
}

}  // namespace

Row Negate(Row a) {
  for (int64_t &x : a) x = -x;
  return a;
}

Int Dot(const Row &a, const Ray &r) {
  Int s = 0;
  for (int k = 0; k < 6; k++) s += a[k] * r[k];
  return s;
}

double Length(const Ray &r) {
  double s = 0;
  for (Int x : r) s += (double)x * (double)x;
  return std::sqrt(s);
}

Vec6 Normalize(const Ray &r) {
  const double n = Length(r);
  Vec6 y;
  for (int k = 0; k < 6; k++) y[k] = (double)r[k] / n;
  return y;
}

bool Cone::Clip(const Row &a) {
  if (pointed) return ClipPointed(a);
  rows.push_back(a);

  // Look for six independent rows, from the oldest on. `lines` is a basis of
  // the space where the rows found so far vanish; dual[i] is positive on
  // basis[i] and zero on the others.
  std::vector<Ray> lines, dual;
  std::vector<Row> basis, rest;
  for (int k = 0; k < 6; k++) {
    Ray e = {};
    e[k] = 1;
    lines.push_back(e);
  }
  for (const Row &h : rows) {
    size_t i = 0;
    while (i < lines.size() && Dot(h, lines[i]) == 0) i++;
    if (i == lines.size()) {
      rest.push_back(h);
      continue;
    }
    Ray l = lines[i];
    if (Dot(h, l) < 0)
      for (Int &x : l) x = -x;
    lines.erase(lines.begin() + i);
    const Int z = Dot(h, l);
    for (std::vector<Ray> *vs : {&lines, &dual}) {
      for (Ray &r : *vs) {
        std::optional<Ray> c = Combine(z, r, -Dot(h, r), l);
        if (!c.has_value()) return false;
        r = c.value();
      }
    }
    dual.push_back(l);
    basis.push_back(h);
  }
  if (!lines.empty()) return true;

  pointed = true;
  rows = basis;
  rays = dual;
  tight.assign(6, 0);
  for (int r = 0; r < 6; r++)
    for (int h = 0; h < 6; h++)
      if (h != r) tight[r] |= Mask(1) << h;
  for (const Row &h : rest)
    if (!ClipPointed(h)) return false;
  return true;
}

bool Cone::ClipPointed(const Row &a) {
  const int n = rays.size();
  std::vector<Int> value(n);
  bool cuts = false;
  for (int i = 0; i < n; i++) {
    value[i] = Dot(a, rays[i]);
    cuts = cuts || value[i] < 0;
  }
  if (!cuts) return true;
  if (rows.size() == 128) return false;

  const Mask bit = Mask(1) << rows.size();
  std::vector<Ray> new_rays;
  std::vector<Mask> new_tight;
  for (int i = 0; i < n; i++) {
    if (value[i] < 0) continue;
    new_rays.push_back(rays[i]);
    new_tight.push_back(value[i] == 0 ? tight[i] | bit : tight[i]);
  }
  for (int i = 0; i < n; i++) {
    if (value[i] <= 0) continue;
    for (int j = 0; j < n; j++) {
      if (value[j] >= 0) continue;
      // A new ray for each edge between the two sides: no third ray lies in
      // the smallest face of both.
      const Mask common = tight[i] & tight[j];
      bool edge = true;
      for (int k = 0; k < n && edge; k++)
        edge = k == i || k == j || (common & ~tight[k]) != 0;
      if (!edge) continue;
      std::optional<Ray> r = Combine(value[i], rays[j], -value[j], rays[i]);
      if (!r.has_value()) return false;
      new_rays.push_back(r.value());
      new_tight.push_back(common | bit);
    }
  }
  rays = std::move(new_rays);
  tight = std::move(new_tight);
  rows.push_back(a);
  return true;
}

}  // namespace family
