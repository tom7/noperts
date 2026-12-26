// The corners of a shadow: the convex hull of points in the plane.

#ifndef _COMPACT_SHADOW_H
#define _COMPACT_SHADOW_H

#include <span>
#include <vector>

#include "vec3.h"

// The indices of the points whose images under the projection along n are
// corners of the convex hull of all images. n[0] isn't 0. If several points
// have the same image, only one of them is in the list.
std::vector<int> ShadowCorners(std::span<const Int3> points, const Int3 &n);

// The same in floating point, for heuristics. Here n can be any direction.
std::vector<int> ShadowCorners(std::span<const Vec3> points, const Vec3 &n);

#endif
