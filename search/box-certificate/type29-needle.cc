// The certificates in proof/Minimality/Type29/NeedleRanges.lean. The variables
// are d, v, l, r.

#include <optional>
#include <string>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "base/print.h"
#include "box-certificate.h"

static constexpr int MAX_DEPTH = 24;

static void PrintTree(const std::string &name, std::vector<Poly> g,
                      const Poly &goal, const Poly &p) {
  g.push_back(goal);
  const std::optional<Tree> tree = FindCertificate(g, p, MAX_DEPTH);
  CHECK(tree.has_value()) << "No certificate.";
  Print("-- {}, {} leaves\n{}\n", name, NumLeaves(tree.value()),
        LeanTree(tree.value()));
}

int main(int argc, char **argv) {
  ANSI::Init();

  const Poly d = Poly::Var(0);
  const Poly v = Poly::Var(1);
  const Poly l = Poly::Var(2);
  const Poly r = Poly::Var(3);

  const Poly k = 1 + v;
  const Poly m = k - d;
  const Poly a = (d + 2 * l) * (d + 2 * l) * (d + l);
  const Poly h_row = v * (1 - d) * (1 + 2 * l) - l * (d + l);

  const std::vector<Poly> weak = {
    4 * l * k * (k + l) * (1 - d) - a * m,
    4 * (k * d + l - m) * (k + l) * (1 - d) - a * (m - v * d),
    h_row,
    l - m * (1 - d),
  };

  const std::vector<Poly> strong = {
    16 * l * k * (1 + l) * (k + l) * (1 - d) - a * m * (9 * l + 4 * r),
    16 * (k * r + l - m) * (1 + l) * (k + l) * (1 - d) -
      a * (m - v * r) * (9 * l + 4 * r),
    h_row,
    d - r,
    50 * l - 3,
    100 * d - 53,
  };

  PrintTree("treeL", weak, 3 - 50 * l, 1);
  PrintTree("treeD", weak, 53 - 100 * d, 1 - d);
  PrintTree("treeS", strong, 9 - 400 * l, 1);
  PrintTree("treeR", strong, 9 * r - 200 * l, r);
  return 0;
}
