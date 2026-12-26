// The certificates in proof/Minimality/Type29/TailFalse.lean. The variables are
// k, th, z, y, e.

#include <optional>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "box-certificate.h"

static constexpr int MAX_DEPTH = 24;

// The polynomials of `rows` if main_rows, and otherwise those of `rowsB`.
static std::vector<Poly> Rows(bool main_rows) {
  const Poly k = Poly::Var(0);
  const Poly th = Poly::Var(1);
  const Poly z = Poly::Var(2);
  const Poly y = Poly::Var(3);
  const Poly e = Poly::Var(4);

  const Poly n = 1 - k;
  const Poly m = k * th;
  const Poly p = 1 - th + th * z;
  const Poly s = 1 + m * z;
  const Poly q = z * m * p;
  const Poly b = y - th * (1 - z);
  const Poly c = 1 + (2 * z - 1) * e;

  const Poly far =
    (th - y) * m - n * (1 - th) * y - n * z * m * (1 - y);
  const Poly quad = n * p * (s * s - q) - z * (1 - th) * s * (s - m * p);
  const Poly slope = s * s * y - (1 - y) * q;

  if (!main_rows) {
    return {far, k * (1 - th) - y, b, slope, quad, 1 - 50 * k};
  }

  return {
    n * s * (s * y - q) - z * m * ((1 - th) * s - n * p) * (s - m * p),
    quad,
    far,
    4 * b * slope - (m * z + y) * k * p * y * (c * c),
    4 * th * b * (s * (1 + k * e * z) * (k * e + n) - (1 - y) * z * (n + m)) -
      (n + m) * (m * z + y) * y * (c * c),
    k * (1 - th) - y,
    th - e,
    1 - 10 * z,
    1 - 50 * k,
  };
}

int main(int argc, char **argv) {
  ANSI::Init();

  for (const bool main_rows : {true, false}) {
    const std::optional<Tree> tree =
      FindCertificate(Rows(main_rows), Poly::Var(1), MAX_DEPTH);
    CHECK(tree.has_value()) << "No certificate.";
    Print("-- {}, {} leaves\n{}\n", main_rows ? "tree" : "treeB",
          NumLeaves(tree.value()), LeanTree(tree.value()));
  }

  return 0;
}
