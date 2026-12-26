// Passages for the members of the Septopert family with height below 7, for
// proof/SeptopertFamily/Rules.lean. The exact test is the same as in
// proof/SeptopertFamily/Check.lean.
//
// Here the apex is 0, so a member has four parameters (a, b, c, d). Its
// vertices:
//   0, 1, 2 = (a, b, b), (b, a, b), (b, b, a)
//   3, 4, 5 = (c, d, d), (d, c, d), (d, d, c)
//   6       = (0, 0, 0)

#ifndef _SEPTOPERT_FAMILY_PASSAGES_H
#define _SEPTOPERT_FAMILY_PASSAGES_H

#include <array>
#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <vector>

struct ArcFour;

namespace passages {

// The parameters differ by at most this from each other and from 0.
inline constexpr int RANGE = 12;

using Member = std::array<int, 4>;

// The members with the same a, b, c, and d = d0, ..., d0 + num - 1.
struct Row {
  int a = 0, b = 0, c = 0, d0 = 0, num = 0;
};

// All members, up to a reflection and the exchange of the two triangles, that
// don't have the apex between the triangles. For each a (from -RANGE to
// RANGE), and for each b, the rows for all c. The order is that of the Lean
// checker (allA, allB, allC).
std::vector<std::vector<std::vector<Row>>> AllRows();

// One of the vertices is in the hull of the others, in one of the ways that
// the Lean checker knows (hull).
bool InHull(const Member &m);

// The member with the same shape and the smallest integer parameters.
Member Primitive(Member m);

// Two views, as quaternions (w, x, y, z): the inner shadow has to fit into
// the outer one after a translation.
template <class T>
struct Views {
  std::array<T, 4> outer, inner;
};
using ViewsD = Views<double>;
using ViewsI = Views<int64_t>;

ViewsD ToDouble(const ViewsI &v);

// The largest distance from the inner to the outer shadow, for the best
// translation, in the units of the member. Negative if it doesn't fit.
double Room(const ViewsD &views, const Member &m);

// Looks for views with much room, by small random steps from the start.
ViewsD Improve(ArcFour *rc, const Member &m, ViewsD views, int steps);

// Small integers, for which the views still have at least this fraction of
// their room.
std::optional<ViewsI> Round(const ViewsD &views, const Member &m,
                            double fraction);

// A passage for many members. The translation is linear in the parameters,
// with the denominator 2^20.
struct Rule {
  ViewsI views;
  std::array<int64_t, 4> tx = {0, 0, 0, 0}, ty = {0, 0, 0, 0};
  // Vertices of the outer shadow, counterclockwise.
  std::vector<int> outline;
};

// The numbers of the rule are not too large for the Lean checker.
bool IsSmall(const Rule &rule);

// The exact test: each inner vertex lies strictly to the left of each edge of
// the outline.
bool Works(const Rule &rule, const Member &m);

// The vertices of the outer shadow, for doubles.
std::vector<int> Outline(const ViewsD &views, const Member &m);

// The translation for these views and this outline that works for many of the
// members. Returns the number of members for which it does (exactly).
std::pair<int, Rule> BestRule(const ViewsI &views,
                              const std::vector<int> &outline,
                              std::span<const Member> members);

// Rules.lean. The codes are in the order of AllRows: the number of a rule, or
// CODE_HULL.
inline constexpr int CODE_HULL = 1023;
// The Lean checker finds rules by nine binary digits.
inline constexpr int MAX_RULES = 512;
std::string LeanText(std::span<const Rule> rules);

}  // namespace passages

#endif
