// Writes proof/Minimality/Type29/NeedleTrees.lean, the certificates for
// NeedleRanges.lean and NeedleRangesLow.lean.

#include <format>
#include <optional>
#include <string>
#include <vector>

#include "ansi.h"
#include "base/logging.h"
#include "box-certificate.h"
#include "util.h"

static constexpr int MAX_DEPTH = 24;

// The definition of the certificate for goal > 0, with a doc comment.
static std::string TreeDef(const std::string &name, const std::string &doc,
                           std::vector<Poly> g, const Poly &goal,
                           const Poly &p) {
  g.push_back(goal);
  const std::optional<Tree> tree = FindCertificate(g, p, MAX_DEPTH);
  CHECK(tree.has_value()) << "No certificate for " << name;
  return std::format("/-- {} -/\ndef {} : Tree :=\n{}\n",
                     doc, name, LeanTree(tree.value()));
}

// NeedleRanges.lean: k >= 1. The variables are d, v, l, r.
static std::string HighK() {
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

  return
    TreeDef("treeL", "The certificate for `weak_l`.",
            weak, 3 - 50 * l, 1) + "\n" +
    TreeDef("treeD", "The certificate for `weak_d`.",
            weak, 53 - 100 * d, 1 - d) + "\n" +
    TreeDef("treeS", "The certificate for the first bound of `strong_l`.",
            strong, 9 - 400 * l, 1) + "\n" +
    TreeDef("treeR", "The certificate for the second bound of `strong_l`.",
            strong, 9 * r - 200 * l, r);
}

// NeedleRangesLow.lean: k < 1. The variables are s, t, z, y and either r or u.
static std::string LowK() {
  const Poly s = Poly::Var(0);
  const Poly t = Poly::Var(1);
  const Poly z = Poly::Var(2);
  const Poly y = Poly::Var(3);
  const Poly r = Poly::Var(4);
  const Poly u = Poly::Var(4);

  const Poly k = 1 - z * s;
  const Poly n = 1 - k;
  const Poly m = k * t;
  const Poly l = m * z;
  const Poly d = k * (1 - t);
  const Poly e = m + n;
  const Poly sl = 1 + l;
  const Poly p = 1 - t + t * z;
  const Poly b = y - t + t * z;
  const Poly um = m + n * y;
  const Poly a = (d + 2 * l) * (d + 2 * l) * p;
  const Poly c = 1 + (2 * z - 1) * u;

  const Poly far = t * m - n * l - y * (t * (2 * k - 1) + n * (1 - l));
  const Poly quad = s * p * (sl * sl - z * m * p) - (1 - t) * sl * (sl - m * p);
  const Poly r18 = s * (sl * sl * e * y - sl * l * p * um) -
    ((1 - t) * sl - n * p) * (sl - m * p) * m * um;
  const Poly motion =
    4 * b * sl * (k * u + n) * (1 + z * k * u) - c * c * k * p * um;
  const Poly weak = 4 * k * b * sl * e - a * um;

  // The row at a lower bound x of y.
  const auto Strong = [&](const Poly &x) {
    return 4 * k * (x - t + t * z) * sl * sl * e * (1 - z) -
      a * (m + n * x) * (l + r);
  };

  const Poly z_row = 25 * z - 12;
  const Poly t_row = 100 * (1 - t) - 52;

  std::string out =
    TreeDef("treeZ", "The certificate for `z_lt`.",
            {motion, quad, far, d - y, t - u}, 12 - 25 * z, p * t) + "\n" +
    TreeDef("treeNM", "The certificate for `NM`.",
            {weak, quad, d - y, z_row},
            4 * k * (m * sl * sl - e * e) -
              (d + 2 * l) * (d + 2 * l) * m * sl, p * t) + "\n";

  // Each bound is a row for the certificates after it.
  std::vector<Poly> strong = {
    Strong(y), Strong(r), r18, far, d - y, k * p * (1 - z) - l - r, z_row,
  };
  out += TreeDef("treeT", "`1 - t < 52/100`",
                 strong, 52 - 100 * (1 - t), p * t) + "\n";
  strong.push_back(t_row);
  out += TreeDef("treeN", "`1 - k < 1/25`",
                 strong, 1 - 25 * n, p * t) + "\n";
  strong.push_back(25 * n - 1);
  out += TreeDef("treeL", "`l < 1/25`",
                 strong, 1 - 25 * l, p * t) + "\n";
  strong.push_back(25 * l - 1);
  out += TreeDef("treeR", "`l < 79/1000 r`",
                 strong, 79 * r - 1000 * l, p * t) + "\n";
  out += TreeDef("treeW", "The bound for `w`.", strong,
                 10 * k * sl * sl * e * y - 286 * l * k * p * um, p * t) + "\n";

  out += TreeDef("treeA", "The certificate for `A_pos`.",
                 {r18, 10 * z - 1, t_row},
                 (m * m - s * (d * y + k * l * (1 - y))) * sl * sl * e -
                   m * k * k * t * p * p * um, p * t);
  return out;
}

int main(int argc, char **argv) {
  ANSI::Init();
  CHECK(argc == 2) << "./type29-needle.exe file.lean";

  const std::string lean = std::format(
      "module\n\n"
      "public import Minimality.BoxCert\n\n"
      "/-!\n"
      "# Type 29: the certificates for the ranges on the main side\n\n"
      "`make needle` in `search/box-certificate` writes this file. "
      "`NeedleRanges.lean` and `NeedleRangesLow.lean` have the inequalities.\n"
      "-/\n\n"
      "@[expose] public section\n\n"
      "set_option autoImplicit false\n\n"
      "namespace Minimality.H29.Ranges\n\n"
      "open BoxCert\n\n"
      "{}\n"
      "namespace Low\n\n"
      "{}\n"
      "end Low\n\n"
      "end Minimality.H29.Ranges\n",
      HighK(), LowK());

  CHECK(Util::WriteFile(argv[1], lean)) << argv[1];
  return 0;
}
