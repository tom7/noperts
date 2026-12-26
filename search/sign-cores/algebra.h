// The numbers whose signs a core talks about, and the relations between them.
//
// The basis vectors are the 21 edges of the solid and the outer normals of its
// faces. Every number is an inner product, a determinant, or an inner product
// of two cross products of basis vectors. For many of them the type forces the
// sign, or they are a multiple of a simpler number; what is left are atoms.

#ifndef _SIGN_CORES_ALGEBRA_H
#define _SIGN_CORES_ALGEBRA_H

#include <array>
#include <compare>
#include <cstdint>
#include <map>
#include <string>
#include <utility>
#include <vector>

#include "solid-type.h"

// Basis vector: an edge, or NORMAL + the number of a face.
inline constexpr int NORMAL = 32;

// A number: zero (sign 0), or sign times a positive number, times the atom if
// there is one.
struct Quantity {
  int sign = 0;
  int atom = -1;
};

struct AtomKey {
  enum Kind { DOT, DET, WEDGE };
  Kind kind = DOT;
  std::array<int, 4> v = {0, 0, 0, 0};
  auto operator<=>(const AtomKey &) const = default;
};

// A linear function of a vector x: the inner product with v[0], the determinant
// with v[0] and v[1], or the inner product of v[0] x v[1] and v[0] x x.
struct Functional {
  enum Kind { DOT, DET, WEDGE, ZERO_FUNCTIONAL };
  Kind kind = DOT;
  std::array<int, 2> v = {0, 0};
  auto operator<=>(const Functional &) const = default;
};

// A product of a sign and at most two atoms.
struct Term {
  int sign = 0;
  std::array<int, 2> atoms = {-1, -1};
};

struct Relation {
  enum Schema {
    // f(a - b) + f(b - c) + f(c - a) = 0 for three vertices.
    TRIANGLE,
    // Cramer's rule for f and four basis vectors.
    CRAMER,
    // <a x b, c x d> = <a, c> <b, d> - <a, d> <b, c>.
    BINET,
    // The same for f((a x b) x c), where a x b is a multiple of a basis vector.
    TRIPLE,
    // <a x b, c x d> |N|^2 = det(a, b, N) det(N, c, d) for edges a, b in a
    // face with the normal N. With d = -1, det(a, b, c) |N|^2 =
    // det(a, b, N) <N, c>.
    FLAT,
    // <n x a, n x b>^2 + |n|^2 det(n, a, b)^2 = |n x a|^2 |n x b|^2.
    LAGRANGE,
  };
  Schema schema = TRIANGLE;
  Functional f;
  std::array<int, 4> v = {0, 0, 0, 0};
  auto operator<=>(const Relation &) const = default;
};

struct Algebra {
  explicit Algebra(const SolidType &type) : type(type) {}

  Quantity Dot(int u, int v);
  Quantity Det(int u, int v, int w);
  Quantity Wedge(int a, int b, int c, int d);
  Quantity Apply(const Functional &f, int v);
  // f(x_a - x_b).
  Quantity ApplyPoints(const Functional &f, int a, int b);

  // The terms of the relation, whose sum is zero. Terms that are identically
  // zero are left out.
  std::vector<Term> Terms(const Relation &r);

  // The number of the atom with this key.
  int AtomIndex(const AtomKey &key);

  const SolidType &type;
  std::vector<AtomKey> atoms;
  // The signs that are impossible for each atom.
  std::vector<int> impossible;

  std::string AtomString(int atom) const;

 private:
  // u x v is sign times a positive multiple of the basis vector. The sign
  // is 2 if it isn't known to be such a multiple.
  struct Direction { int sign = 2; int basis = 0; };
  Direction Cross(int u, int v) const;
  std::pair<int, int> Opposite(int edge, int face) const;
  // Whether the type forces u x v to be nonzero.
  bool Independent(int u, int v) const;
  Quantity Atom(const AtomKey &key, int sign, int impossible_signs = 0);
  Quantity DetEdges(std::array<int, 3> e);

  std::map<AtomKey, int> index;
};

std::string BasisString(int v);
std::string FunctionalString(const Functional &f);
std::string RelationString(const Relation &r);

#endif
