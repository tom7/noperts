#include "algebra.h"

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <format>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "base/logging.h"
#include "signs.h"
#include "solid-type.h"

static bool IsNormal(int v) { return v >= NORMAL; }

static Quantity Times(int sign, Quantity q) {
  q.sign *= sign;
  if (q.sign == 0) q.atom = -1;
  return q;
}

Quantity Algebra::Atom(const AtomKey &key, int sign, int impossible_signs) {
  const auto &[it, inserted] = index.try_emplace(key, (int)atoms.size());
  if (inserted) {
    atoms.push_back(key);
    impossible.push_back(impossible_signs);
  }
  return {.sign = sign, .atom = it->second};
}

int Algebra::AtomIndex(const AtomKey &key) {
  const auto it = index.find(key);
  if (it != index.end()) return it->second;
  const auto &[a, b, c, d] = key.v;
  const Quantity q = key.kind == AtomKey::DOT ? Dot(a, b) :
    key.kind == AtomKey::DET ? Det(a, b, c) : Wedge(a, b, c, d);
  CHECK(q.atom >= 0 && atoms[q.atom] == key) << "Not an atom: " <<
    (int)key.kind << " " << a << " " << b << " " << c << " " << d;
  return q.atom;
}

Algebra::Direction Algebra::Cross(int u, int v) const {
  if (u == v) return {.sign = 0};
  if (!IsNormal(u) && !IsNormal(v)) {
    for (int t = 0; t < type.NumFaces(); t++) {
      if (!type.ContainsEdge(t, u) || !type.ContainsEdge(t, v)) continue;
      const int o = type.EdgeOrientation(t, u, v);
      if (o != 2) return {.sign = o, .basis = NORMAL + t};
    }
    return {};
  }

  if (IsNormal(u) && IsNormal(v)) {
    // The cross product points in the direction in which the first face
    // runs along the common side.
    const int e = type.SharedEdge(u - NORMAL, v - NORMAL);
    if (e < 0) return {};
    const auto &[a, b] = EdgeEnds(e);
    const std::vector<int> &c = type.cycles[u - NORMAL];
    for (int i = 0; i < (int)c.size(); i++)
      if (c[i] == b && c[(i + 1) % c.size()] == a)
        return {.sign = 1, .basis = e};
    return {.sign = -1, .basis = e};
  }
  return {};
}

bool Algebra::Independent(int u, int v) const {
  if (u > v) std::swap(u, v);
  // Opposite sides of a quadrilateral can be parallel.
  if (u == v || !IsNormal(v)) return false;
  if (IsNormal(u)) return type.masks[u - NORMAL] & type.masks[v - NORMAL];
  return type.ContainsEdge(v - NORMAL, u);
}

// A quadrilateral where the edge is opposite to an edge of this face, and that
// edge.
std::pair<int, int> Algebra::Opposite(int edge, int face) const {
  for (int t = 0; t < type.NumFaces(); t++) {
    if (!type.ContainsEdge(t, edge)) continue;
    for (int z = 0; z < NUM_EDGES; z++)
      if (type.ContainsEdge(t, z) && type.ContainsEdge(face, z) &&
          type.EdgeOrientation(t, edge, z) == 2) return {t, z};
  }
  return {-1, -1};
}

Quantity Algebra::Dot(int u, int v) {
  if (u > v) std::swap(u, v);
  if (u == v) return {.sign = 1};
  if (IsNormal(v) && !IsNormal(u)) {
    const auto &[a, b] = EdgeEnds(u);
    const bool on_a = type.Contains(v - NORMAL, a);
    const bool on_b = type.Contains(v - NORMAL, b);
    if (on_a && on_b) return {.sign = 0};
    if (on_a) return {.sign = 1};
    if (on_b) return {.sign = -1};

    // If the edge is where two faces meet, then this is the determinant of
    // three normals, and the other pairs of them may also meet in an edge.
    struct Name { int edge, normal, sign; };
    std::vector<Name> names = {{u, v, 1}};
    for (int s = 0; s < type.NumFaces(); s++) {
      for (int t = s + 1; t < type.NumFaces(); t++) {
        if (type.SharedEdge(s, t) != u) continue;
        const int sign = Cross(NORMAL + s, NORMAL + t).sign;
        for (const auto &[p, q, r] : std::array<std::array<int, 3>, 2>{
            {{NORMAL + t, v, NORMAL + s}, {v, NORMAL + s, NORMAL + t}}}) {
          const Direction dir = Cross(p, q);
          if (dir.sign != 2) names.push_back({dir.basis, r, sign * dir.sign});
        }
      }
    }
    for (const Name &name : names) {
      // The edge can be opposite to a side of the face in a quadrilateral.
      // Then the sign says on which side the two lines meet.
      const auto &[t, z] = Opposite(name.edge, name.normal - NORMAL);
      if (t < 0) continue;
      const auto &[c, d] = EdgeEnds(z);
      const int w = EdgeIndex(EdgeEnds(name.edge).first, c).first;
      const Quantity turn = Det(z, w, NORMAL + t);
      const Quantity out = Dot(w, name.normal);
      CHECK(turn.atom < 0 && out.atom < 0);
      return Times(name.sign * turn.sign * out.sign,
                   Det(z, name.edge, NORMAL + t));
    }
    const Name &best = *std::min_element(
        names.begin(), names.end(), [](const Name &a, const Name &b) {
          return a.edge < b.edge;
        });
    return Atom({.kind = AtomKey::DOT, .v = {best.edge, best.normal}},
                best.sign);
  }
  return Atom({.kind = AtomKey::DOT, .v = {u, v}}, 1);
}

// The determinant of three edges, no two of which lie in a common face.
Quantity Algebra::DetEdges(std::array<int, 3> e) {
  uint8_t points = 0;
  for (int x : e) {
    const auto &[a, b] = EdgeEnds(x);
    points |= (1 << a) | (1 << b);
  }
  std::vector<int> p;
  for (int i = 0; i < 7; i++)
    if ((points >> i) & 1) p.push_back(i);
  if (p.size() == 3) return {.sign = 0};

  // The three edges that stand for this determinant.
  std::array<int, 3> standard = e;
  // The points in coordinates where the determinant of `standard` is known.
  std::array<std::array<int, 3>, 7> at = {};
  if (p.size() == 4) {
    // Star at a vertex, in the plane of a face if possible.
    int far = 3;
    for (int i = 0; i < 4; i++)
      for (int t = 0; t < type.NumFaces(); t++)
        if (std::popcount((uint8_t)(points & type.masks[t])) == 3 &&
            !type.Contains(t, p[i])) far = i;
    const int last = p[far];
    p.erase(p.begin() + far);
    p.push_back(last);
    for (int i = 0; i < 3; i++) {
      standard[i] = EdgeIndex(p[0], p[i + 1]).first;
      at[p[i + 1]][i] = 1;
    }

  } else if (p.size() == 5) {
    // Two edges with a common vertex, and a third.
    int third = -1;
    for (int i = 0; i < 3; i++) {
      const auto &[a, b] = EdgeEnds(e[i]);
      bool apart = true;
      for (int j = 0; j < 3; j++) {
        if (j == i) continue;
        const auto &[c, d] = EdgeEnds(e[j]);
        if (a == c || a == d || b == c || b == d) apart = false;
      }
      if (apart) third = i;
    }
    CHECK(third >= 0);
    const auto &[c, d] = EdgeEnds(e[third]);
    std::vector<int> triangle;
    for (int x : p)
      if (x != c && x != d) triangle.push_back(x);
    standard = {EdgeIndex(triangle[0], triangle[1]).first,
      EdgeIndex(triangle[0], triangle[2]).first, e[third]};
    at[triangle[1]][0] = 1;
    at[triangle[2]][1] = 1;
    at[c][2] = 1;

  } else {
    for (int i = 0; i < 3; i++) at[EdgeEnds(e[i]).first][i] = 1;
    std::sort(standard.begin(), standard.end());
  }

  auto Value = [&](const std::array<int, 3> &edges) {
      int m[3][3];
      for (int i = 0; i < 3; i++) {
        const auto &[a, b] = EdgeEnds(edges[i]);
        for (int j = 0; j < 3; j++) m[i][j] = at[a][j] - at[b][j];
      }
      return m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) -
          m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) +
          m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
    };
  const int ratio = Value(e) * Value(standard);
  if (ratio == 0) return {.sign = 0};
  CHECK(ratio == 1 || ratio == -1);

  // Two opposite sides x and z of a quadrilateral with the normal N: then
  // det(x, z, y) is a multiple of det(x, z, N) by the sign of <N, y>, which is
  // known if y starts at x and leaves the plane.
  if (p.size() == 5) {
    const int z = standard[2];
    const auto &[a, b] = EdgeEnds(standard[0]);
    const auto &[c, d] = EdgeEnds(standard[1]);
    const int third = EdgeIndex(b == c || b == d ? a : b,
                                a == c || b == c ? d : c).first;
    for (const auto &[x, y] : std::array<std::pair<int, int>, 3>{
        {{standard[0], standard[1]}, {standard[1], standard[0]},
         {third, standard[0]}}}) {
      for (int t = 0; t < type.NumFaces(); t++) {
        if (!type.ContainsEdge(t, x) || !type.ContainsEdge(t, z)) continue;
        const Quantity side = Dot(NORMAL + t, y);
        CHECK(side.atom < 0);
        const int sign = ratio * Value({x, z, y}) * Value(standard);
        return Times(sign * side.sign, Det(x, z, NORMAL + t));
      }
    }
  }

  const Direction dir = Cross(standard[0], standard[1]);
  if (dir.sign != 2)
    return Times(ratio * dir.sign, Dot(dir.basis, standard[2]));
  return Atom({.kind = AtomKey::DET,
      .v = {standard[0], standard[1], standard[2]}}, ratio);
}

Quantity Algebra::Det(int u, int v, int w) {
  if (u == v || v == w || u == w) return {.sign = 0};
  int sign = 1;
  if (u > v) { std::swap(u, v); sign = -sign; }
  if (v > w) { std::swap(v, w); sign = -sign; }
  if (u > v) { std::swap(u, v); sign = -sign; }
  const std::array<std::array<int, 3>, 3> rotations =
    {{{u, v, w}, {v, w, u}, {w, u, v}}};
  for (const auto &[a, b, c] : rotations) {
    const Direction dir = Cross(a, b);
    if (dir.sign != 2) return Times(sign * dir.sign, Dot(dir.basis, c));
  }
  if (!IsNormal(w)) return Times(sign, DetEdges({u, v, w}));
  return Atom({.kind = AtomKey::DET, .v = {u, v, w}}, sign);
}

Quantity Algebra::Wedge(int a, int b, int c, int d) {
  const Direction ab = Cross(a, b);
  if (ab.sign != 2) return Times(ab.sign, Det(ab.basis, c, d));
  const Direction cd = Cross(c, d);
  if (cd.sign != 2) return Times(cd.sign, Det(a, b, cd.basis));
  if (a == c && b == d && Independent(a, b)) return {.sign = 1};

  // If one of the two products in Binet's formula is zero and the other has
  // only one factor of unknown sign, then this is that factor.
  auto Product = [&](int p, int q, int r, int s, int sign, Quantity *out) {
      const Quantity x = Dot(p, q);
      const Quantity y = Dot(r, s);
      if (x.sign == 0 || y.sign == 0) return 0;
      if (x.atom >= 0 && y.atom >= 0) return 2;
      *out = {.sign = sign * x.sign * y.sign,
        .atom = x.atom >= 0 ? x.atom : y.atom};
      return 1;
    };
  Quantity value;
  const int plus = Product(a, c, b, d, 1, &value);
  if (plus == 0) {
    const int minus = Product(a, d, b, c, -1, &value);
    if (minus == 0) return {.sign = 0};
    if (minus == 1) return value;

  } else if (plus == 1) {
    Quantity other;
    if (Product(a, d, b, c, -1, &other) == 0) return value;
  }

  int sign = 1;
  if (a > b) { std::swap(a, b); sign = -sign; }
  if (c > d) { std::swap(c, d); sign = -sign; }
  if (std::pair(a, b) > std::pair(c, d)) {
    std::swap(a, c);
    std::swap(b, d);
  }
  const bool square = a == c && b == d;
  return Atom({.kind = AtomKey::WEDGE, .v = {a, b, c, d}}, sign,
              square ? NEG : 0);
}

Quantity Algebra::Apply(const Functional &f, int v) {
  switch (f.kind) {
  case Functional::DOT: return Dot(f.v[0], v);
  case Functional::DET: return Det(f.v[0], f.v[1], v);
  case Functional::WEDGE: return Wedge(f.v[0], f.v[1], f.v[0], v);
  case Functional::ZERO_FUNCTIONAL: return {.sign = 0};
  }
  LOG(FATAL) << "Bad functional.";
}

Quantity Algebra::ApplyPoints(const Functional &f, int a, int b) {
  const auto &[e, s] = EdgeIndex(a, b);
  return Times(s, Apply(f, e));
}

std::vector<Algebra::Product> Algebra::Products(const Relation &r) {
  static constexpr Quantity ONE = {.sign = 1};
  const Functional &f = r.f;
  const auto &[a, b, c, d] = r.v;
  switch (r.schema) {
  case Relation::TRIANGLE:
    return {{1, ApplyPoints(f, a, b), ONE},
            {1, ApplyPoints(f, b, c), ONE},
            {-1, ApplyPoints(f, a, c), ONE}};
  case Relation::CRAMER:
    return {{1, Det(b, c, d), Apply(f, a)},
            {-1, Det(a, c, d), Apply(f, b)},
            {1, Det(a, b, d), Apply(f, c)},
            {-1, Det(a, b, c), Apply(f, d)}};
  case Relation::DOUBLE: {
    Quantity both;
    if (f.kind == Functional::DOT) {
      both = Wedge(a, b, c, f.v[0]);
    } else {
      const Direction dir = Cross(a, b);
      CHECK(dir.sign != 2 && f.kind == Functional::DET);
      both = Times(dir.sign, Wedge(dir.basis, c, f.v[0], f.v[1]));
    }
    return {{-1, both, ONE},
            {1, Dot(a, c), Apply(f, b)},
            {-1, Dot(b, c), Apply(f, a)}};
  }
  case Relation::PARALLEL: break;
  }
  LOG(FATAL) << "Bad schema.";
}

std::optional<std::pair<int, int>> Algebra::Parallel(const Relation &r) {
  CHECK(r.schema == Relation::PARALLEL && r.f.kind != Functional::WEDGE);
  const auto &[a, b, c, d] = r.v;
  const Quantity square = Wedge(a, b, a, b);
  const Quantity value = r.f.kind == Functional::DOT ? Det(a, b, r.f.v[0]) :
    Wedge(r.f.v[0], r.f.v[1], a, b);
  if (square.atom < 0 || value.atom < 0 || value.sign == 0 ||
      square.atom == value.atom) return std::nullopt;
  return {{square.atom, value.atom}};
}

std::vector<Term> Algebra::Terms(const Relation &r) {
  std::vector<Term> terms;
  for (const auto &[sign, x, y] : Products(r)) {
    Term t{.sign = sign * x.sign * y.sign};
    if (t.sign == 0) continue;
    int n = 0;
    for (const Quantity &q : {x, y})
      if (q.atom >= 0) t.atoms[n++] = q.atom;
    terms.push_back(t);
  }
  return terms;
}

std::string BasisString(int v) {
  if (v >= NORMAL) return std::format("N{}", v - NORMAL);
  const auto &[a, b] = EdgeEnds(v);
  return std::format("{}{}", a, b);
}

std::string FunctionalString(const Functional &f) {
  switch (f.kind) {
  case Functional::DOT: return BasisString(f.v[0]);
  case Functional::DET:
    return std::format("{}x{}", BasisString(f.v[0]), BasisString(f.v[1]));
  case Functional::WEDGE:
    return std::format("({}x{})x{}", BasisString(f.v[0]), BasisString(f.v[1]),
                       BasisString(f.v[0]));
  case Functional::ZERO_FUNCTIONAL: return "0";
  }
  return "?";
}

std::string RelationString(const Relation &r) {
  static constexpr const char *names[] =
    {"triangle", "cramer", "double", "parallel"};
  return std::format("{} {} {} {} {} {}", names[r.schema],
                     FunctionalString(r.f), r.v[0], r.v[1], r.v[2], r.v[3]);
}

std::string Algebra::AtomString(int atom) const {
  const AtomKey &k = atoms[atom];
  switch (k.kind) {
  case AtomKey::DOT:
    return std::format("<{},{}>", BasisString(k.v[0]), BasisString(k.v[1]));
  case AtomKey::DET:
    return std::format("[{},{},{}]", BasisString(k.v[0]), BasisString(k.v[1]),
                       BasisString(k.v[2]));
  case AtomKey::WEDGE:
    return std::format("<{}x{},{}x{}>", BasisString(k.v[0]),
                       BasisString(k.v[1]), BasisString(k.v[2]),
                       BasisString(k.v[3]));
  }
  return "?";
}
