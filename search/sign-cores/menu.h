// The menu of relations and leaves that a core may use.

#ifndef _SIGN_CORES_MENU_H
#define _SIGN_CORES_MENU_H

#include <array>
#include <string>
#include <vector>

#include "algebra.h"
#include "solid-type.h"

// A way of looking at the solid: along the vector u, turned a little toward
// the vector d = N x u, and then a little toward +N or -N, where N is the
// normal of a face. With `turn` = -1, d is negated.
struct View {
  // u is an edge a (then b = -1), or the cross product of the basis vectors.
  int a = 0;
  int b = -1;
  int face = 0;
  auto operator<=>(const View &) const = default;

  Functional Along() const;
  // The inner product with d.
  Functional Turned() const;
};

std::string ViewString(const View &v);

// All the views that make sense for the type.
std::vector<View> AllViews(const SolidType &type);

// Larger levels have more exotic relations.
inline constexpr int MAX_MENU_LEVEL = 5;

// The definitions of <e x f, u> for edges e and f. If the view is along an edge,
// those of <e x f, d>.
std::vector<Relation> SplitRelations(const View &view);

// What it means for f(a x b) that the vectors a and b are parallel, for all f.
std::vector<Relation> ParallelRelations(const SolidType &type, int a, int b);

// All relations of the menu for the functionals that occur in the views, and
// with `determinants` also for det(a, b, .) where a and b are edges.
std::vector<Relation> AllRelations(const SolidType &type,
                                   const std::vector<View> &views,
                                   int level = MAX_MENU_LEVEL,
                                   bool determinants = false);

#endif
