// Finds certificates for proof/Minimality/BoxCert.lean: polynomials g_1, ...,
// g_n in five variables are never all <= 0 at a point of [0, 1]^5 where p > 0.
// See README.md.

#ifndef _BOX_CERTIFICATE_H
#define _BOX_CERTIFICATE_H

#include <array>
#include <cstdint>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <vector>

inline constexpr int NUM_VARS = 5;
using Exponents = std::array<int, NUM_VARS>;

// A polynomial with integer coefficients.
struct Poly {
  std::map<Exponents, int64_t> terms;

  Poly() = default;
  Poly(int64_t constant);
  static Poly Var(int i);
};

Poly operator+(const Poly &a, const Poly &b);
Poly operator-(const Poly &a, const Poly &b);
Poly operator*(const Poly &a, const Poly &b);

// Either a leaf with one multiplier for each g_i, or a split in the middle of
// a variable.
struct Tree {
  std::vector<int64_t> multipliers;
  int split_var = 0;
  std::unique_ptr<Tree> left, right;
};

// Nothing if some box still has no multipliers after max_depth splits.
std::optional<Tree> FindCertificate(const std::vector<Poly> &g, const Poly &p,
                                    int max_depth);

// In the syntax of BoxCert.Tree, indented as the body of a definition.
std::string LeanTree(const Tree &tree);

#endif
