// Rules: a view, and a linear map that gives a rigid motion for every
// displacement. The exact test is the same as in Lean
// (proof/SeptopertFamilyWithin/Check.lean).

#ifndef _NOPERT_RULE_H
#define _NOPERT_RULE_H

#include <array>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

#include "family.h"

namespace family {

// The displacements move no vertex by more than this, in the units of the
// coordinates.
inline constexpr int MOVE = 800;

// The map in real numbers. map[q][i] is an affine function of t: what the
// coordinate q of the displacement contributes to the angular velocity
// (i < 3, for solids of diameter 1) and to the velocity (i >= 3).
using RealMap = std::array<std::array<std::array<double, 4>, 6>, 6>;

struct Rule {
  ViewDir dir;
  Outline outline;
  // The coordinate of the velocity that is always 0. (The velocity in the
  // direction of the view does not matter.)
  int skip = 0;
  // The numbers in `map` are multiples of 2^-(27 + a) for the angular
  // velocity and of 2^-a for the velocity; the coefficients of t are
  // multiples of 2^g of this.
  int a = 0, g = 0;
  // The number of binary digits, for the constants and for the coefficients
  // of t.
  int b = 0, d = 0;
  // Three coordinates of the angular velocity, and two of the velocity. The
  // coefficients of t are divided by 2^g.
  std::array<std::array<std::array<int64_t, 4>, 5>, 6> map;
};

// Rounds the map. The number of digits is as small as possible; nullopt if
// they don't fit into the format.
std::optional<Rule> RoundMap(const View &view, const RealMap &map, int a,
                             int g);

// The number of binary digits of the rule in the Lean file.
int NumBits(const Rule &rule);
// The natural number for the Lean file.
std::string LeanNumber(const Rule &rule, int outline_index);

// A rule for the solids of one box.
class RuleTest {
 public:
  // nullopt if the outline is not stable, or if the motions are too fast.
  static std::optional<RuleTest> Make(const Solids &solids, const Rule &rule);

  // The motion for the displacement y opens all solids, and there is room for
  // the terms of higher order. Exact. (The set of these displacements is a
  // convex cone.)
  bool Serves(const Ray &y) const;
  bool Serves(const std::vector<Ray> &rays) const;

  // The smallest velocity of a corner to the inside, minus the terms of higher
  // order, for a displacement of length 1. Approximate.
  double Rate(const Vec6 &y) const;
  // This is value(y) - loss |y|_1 for one of several linear forms.
  struct Form {
    Vec6 value = {};
    double loss = 0.0;
  };
  // The form with the smallest result.
  Form WorstForm(const Vec6 &y) const;

 private:
  // The Bernstein coefficients of the velocities (times the binomial
  // coefficients `ones`), and the factors of |y|_1 for the terms of higher
  // order.
  std::vector<std::array<Int, 6>> speeds;
  std::vector<Int> kappas;
  std::vector<int> ones;
  // The same for solids of diameter 1 and views of length 1. The number
  // real_speeds[q][i] belongs to speeds[i][q].
  std::array<std::vector<float>, 6> real_speeds;
  std::vector<float> losses;
};

double L1(const Vec6 &y);

}  // namespace family

#endif
