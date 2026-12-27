#include "menu.h"

#include <array>
#include <format>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "algebra.h"
#include "solid-type.h"

Functional View::Along() const {
  if (b < 0) return {.kind = Functional::DOT, .v = {a, 0}};
  return {.kind = Functional::DET, .v = {a, b}};
}

Functional View::Turned() const {
  if (b < 0) return {.kind = Functional::DET, .v = {NORMAL + face, a}};
  // u = N x b.
  return {.kind = Functional::WEDGE, .v = {a, b}};
}

std::string ViewString(const View &v) {
  return std::format("{} at N{}", FunctionalString(v.Along()), v.face);
}

std::vector<View> AllViews(const SolidType &type) {
  std::vector<View> views;
  for (int t = 0; t < type.NumFaces(); t++) {
    for (int e = 0; e < NUM_EDGES; e++) {
      views.push_back({.a = e, .face = t});
      views.push_back({.a = NORMAL + t, .b = e, .face = t});
    }
    for (int s = 0; s < type.NumFaces(); s++)
      if (s != t && type.SharedEdge(s, t) < 0)
        views.push_back({.a = NORMAL + t, .b = NORMAL + s, .face = t});
  }
  return views;
}

std::vector<Relation> SplitRelations(const View &view) {
  std::vector<Relation> relations;
  // Along an edge this is for the turn, which is toward N x a.
  const int a = view.b < 0 ? NORMAL + view.face : view.a;
  const int b = view.b < 0 ? view.a : view.b;
  for (int e = 0; e < NUM_EDGES; e++)
    for (int f = e + 1; f < NUM_EDGES; f++)
      relations.push_back({.schema = Relation::DOUBLE,
          .f = {.kind = Functional::DOT, .v = {b, 0}},
          .v = {e, f, a, 0}});
  return relations;
}

std::vector<Relation> ParallelRelations(const SolidType &type, int a, int b) {
  std::vector<int> basis;
  for (int e = 0; e < NUM_EDGES; e++) basis.push_back(e);
  for (int t = 0; t < type.NumFaces(); t++) basis.push_back(NORMAL + t);
  std::vector<Relation> relations;
  for (int i = 0; i < (int)basis.size(); i++) {
    relations.push_back({.schema = Relation::PARALLEL,
        .f = {.kind = Functional::DOT, .v = {basis[i], 0}}, .v = {a, b}});
    for (int j = i + 1; j < (int)basis.size(); j++)
      relations.push_back({.schema = Relation::PARALLEL,
          .f = {.kind = Functional::DET, .v = {basis[i], basis[j]}},
          .v = {a, b}});
  }
  return relations;
}

std::vector<Relation> AllRelations(const SolidType &type,
                                   const std::vector<View> &views,
                                   int level, bool determinants) {
  std::vector<int> normals;
  for (int t = 0; t < type.NumFaces(); t++) normals.push_back(NORMAL + t);
  std::vector<int> basis = normals;
  for (int e = 0; e < NUM_EDGES; e++) basis.push_back(e);

  std::set<Functional> functionals;
  for (const View &v : views) {
    functionals.insert(v.Along());
    functionals.insert(v.Turned());
  }
  for (int v : basis)
    functionals.insert({.kind = Functional::DOT, .v = {v, 0}});
  if (determinants)
    for (int a = 0; a < NUM_EDGES; a++)
      for (int b = a + 1; b < NUM_EDGES; b++)
        functionals.insert({.kind = Functional::DET, .v = {a, b}});

  std::vector<Relation> relations;
  for (const Functional &f : functionals) {
    for (int a = 0; a < 7; a++)
      for (int b = a + 1; b < 7; b++)
        for (int c = b + 1; c < 7; c++)
          relations.push_back({.schema = Relation::TRIANGLE, .f = f,
              .v = {a, b, c, 0}});

    if (level < 2 && f.kind != Functional::DOT) continue;

    // The edges from p to four other vertices.
    for (int p = 0; p < 7; p++) {
      for (int mask = 0; mask < 128; mask++) {
        if (__builtin_popcount(mask) != 4 || ((mask >> p) & 1)) continue;
        // Any vertex of the five gives the same relations up to triangles.
        if (__builtin_ctz(mask) < p) continue;
        std::array<int, 4> v;
        int n = 0;
        for (int i = 0; i < 7; i++)
          if ((mask >> i) & 1) v[n++] = EdgeIndex(p, i).first;
        relations.push_back({.schema = Relation::CRAMER, .f = f, .v = v});
      }
    }

    const int n = normals.size();
    for (int i = 0; i < n; i++)
      for (int j = i + 1; j < n; j++)
        for (int k = j + 1; k < n; k++)
          for (int l = k + 1; l < n; l++)
            relations.push_back({.schema = Relation::CRAMER, .f = f,
                .v = {normals[i], normals[j], normals[k], normals[l]}});
  }

  // Binet's formula, where the first cross product has a known direction or
  // both have a common factor.
  std::vector<std::pair<int, int>> pairs;
  for (int i = 0; i < (int)basis.size(); i++)
    for (int j = i + 1; j < (int)basis.size(); j++)
      pairs.emplace_back(basis[i], basis[j]);
  auto InFace = [&](int a, int b) {
      if (a >= NORMAL && b >= NORMAL)
        return type.SharedEdge(a - NORMAL, b - NORMAL) >= 0;
      if (a >= NORMAL || b >= NORMAL) return false;
      for (int t = 0; t < type.NumFaces(); t++)
        if (type.ContainsEdge(t, a) && type.ContainsEdge(t, b)) return true;
      return false;
    };
  // Whether the cross product of the edges is a multiple of a normal.
  auto Turns = [&](int a, int b) {
      for (int t = 0; t < type.NumFaces(); t++)
        if (type.ContainsEdge(t, a) && type.ContainsEdge(t, b))
          return type.EdgeOrientation(t, a, b) != 2;
      return false;
    };
  for (const auto &[a, b] : pairs) {
    for (const auto &[c, d] : pairs) {
      const bool known = InFace(a, b);
      const bool lines = a >= NORMAL && b >= NORMAL;
      const bool common =
        a >= NORMAL && c == a && std::pair(a, b) <= std::pair(c, d);
      if (level < 2 && !known && !common && !(lines && c == a)) continue;
      if (level < 1 && !known) continue;
      const bool split = level >= 4 && b < NORMAL && a < NORMAL &&
        (c >= NORMAL || d >= NORMAL);
      if (known || lines || common || split)
        relations.push_back({.schema = Relation::DOUBLE,
            .f = {.kind = Functional::DOT, .v = {d, 0}}, .v = {a, b, c, 0}});
    }
  }

  // The same after another cross product, for the lines of two faces.
  for (const Functional &f : functionals) {
    if (f.kind != Functional::DET || f.v[1] < NORMAL) continue;
    for (const auto &[a, b] : pairs)
      if (a < NORMAL && b < NORMAL && Turns(a, b))
        for (int c : normals)
          relations.push_back({.schema = Relation::DOUBLE, .f = f,
              .v = {a, b, c, 0}});
  }

  if (level < 3) return relations;
  // Cramer's rule in the plane of a face: with f = <n, .> only the terms for
  // the last two vectors are not zero.
  for (int n : normals)
    for (int e = 0; e < NUM_EDGES; e++)
      for (int f = e + 1; f < NUM_EDGES; f++)
        if (type.ContainsEdge(n - NORMAL, e) &&
            type.ContainsEdge(n - NORMAL, f))
          for (int c : basis)
            if (c != n)
              relations.push_back({.schema = Relation::CRAMER,
                  .f = {.kind = Functional::DOT, .v = {n, 0}},
                  .v = {e, f, c, n}});
  if (level < 4) return relations;

  // Cramer's rule for any four edges, or for three and a normal on which the
  // functional is zero.
  for (const Functional &f : functionals) {
    if (f.kind != Functional::DOT && f.v[1] < NORMAL) continue;
    for (int a = 0; a < NUM_EDGES; a++)
      for (int b = a + 1; b < NUM_EDGES; b++)
        for (int c = b + 1; c < NUM_EDGES; c++)
          for (int d = c + 1; d < NUM_EDGES; d++)
            relations.push_back({.schema = Relation::CRAMER, .f = f,
                .v = {a, b, c, d}});
  }
  for (const Functional &f : functionals) {
    if (f.kind == Functional::DOT || f.v[0] < NORMAL) continue;
    for (int n : f.v) {
      if (n < NORMAL) continue;
      for (int a = 0; a < NUM_EDGES; a++)
        for (int b = a + 1; b < NUM_EDGES; b++)
          for (int c = b + 1; c < NUM_EDGES; c++)
            relations.push_back({.schema = Relation::CRAMER, .f = f,
                .v = {n, a, b, c}});
      if (f.kind == Functional::WEDGE) break;
    }
  }
  if (level < 5) return relations;

  // The same for three edges or normals, where the functional is the inner
  // product with a normal or an edge along the face.
  for (int n : normals) {
    for (int w : basis) {
      if (w == n) continue;
      const Functional f = {.kind = Functional::WEDGE, .v = {n, w}};
      for (int a : basis)
        for (int b : basis)
          for (int c : basis)
            if (a < b && b < c && a != n && b != n && c != n)
              relations.push_back({.schema = Relation::CRAMER, .f = f,
                  .v = {n, a, b, c}});
    }
  }
  return relations;
}
