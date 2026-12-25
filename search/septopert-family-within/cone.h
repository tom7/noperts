// Cones of displacements in six dimensions, by inequalities and extreme rays,
// in exact integers.
//
// This repeats the double description of the Lean checker (`St.clip` in
// proof/MinimalityExtra/FamilyCubeCheck.lean) step by step, so that both find
// the rays in the same order. The files depend on this: they hold one motion
// for each ray, but not the rays.

#ifndef _NOPERT_CONE_H
#define _NOPERT_CONE_H

#include <vector>

#include "family.h"

namespace family {

class Cone {
 public:
  // The whole space.
  Cone() {}

  // Adds the inequality 0 <= a. False if the numbers become too large; then
  // the cone must not be used any more.
  bool Clip(const Row &a);

  // The cone contains no line. The rays are only known for such cones.
  bool Pointed() const { return pointed; }
  const std::vector<Row> &Rows() const { return rows; }
  const std::vector<Ray> &Rays() const { return rays; }

 private:
  using Mask = unsigned __int128;
  bool ClipPointed(const Row &a);

  bool pointed = false;
  std::vector<Row> rows;
  std::vector<Ray> rays;
  // Bit h of tight[r]: rows[h] is zero on rays[r].
  std::vector<Mask> tight;
};

Row Negate(Row a);
Int Dot(const Row &a, const Ray &r);
// Length 1.
Vec6 Normalize(const Ray &r);
double Length(const Ray &r);

}  // namespace family

#endif
