module

public import NopertND

import TriTet6.TriTet6Nopert

/-!
# There is a nopert in six dimensions

`ExistsNopertSizeSeven`: a nopert in ℝ⁶ with seven vertices, the fewest that a
solid can have.

The simplex is the hull of a regular triangle and a regular tetrahedron with the
same edge length √3, in perpendicular subspaces, with their centers 1/7 apart along
the sixth axis. In other words, it is a squashed join of the two. The proof
follows the one for the join of two triangles in `Nopert5D`, but it does not
use that result. It needs no computation beyond small finite tables. Its parts
are in the directory `TriTet6`.

## The argument

Call the vertices of the triangle and those of the tetrahedron the two *groups*. Two
vertices have the squared distance 3 if they belong to the same group, and
`L = 841/392` otherwise. Suppose that there is a passage.

* `TriTet6Lift`: Every vertex of the inner shadow is a convex combination of
  the vertices of the outer one, with positive weights. The same combination of the
  vertices themselves is its *lift* to the outer simplex. Give each
  inner vertex a *height*, its coordinate along the direction of view. An edge with
  the height difference `g` and the squared length `d` has a lift of squared
  length at least `d - g²`. A horizontal segment is no longer than its lift.
* `TriTet6Rows`, `TriTet6Long`: If a lift has more than half of its weight at
  one vertex, that is its *majority label*, or *mode*. Two lifts with the same label have
  a squared distance below 3/4, and with labels in different groups below `L`.
  If the squared distance is above 9/4, then the lifts have different majority
  labels in the same group.
* `TriTet6Heights`: The heights satisfy a quadratic identity, which bounds their
  differences. Sort them as `a < b < c` in the triangle and `d < e < f < g` in
  the tetrahedron.
* `TriTet6Modes`: It follows that the lifts have at least five different majority
  labels. They do not fit into one group. More precisely, `b` has a majority
  label, and `e` or `f` has one in the other group than that of `b`.
* `TriTet6Select`: Hence there are vertices `A < C ≤ Q < P`, for a suitable sign of
  the heights, with `A` and `C` in one group, and `Q` and `P` in the other. Here
  `AC` is nearly horizontal and `C - A ≤ P - C`. The majority labels of `A` and `C` are in
  one group, and that of `Q` is in the other.
* `TriTet6Nopert`: There are horizontal segments from `C` to the edge `AP`, and from `Q`
  to the edge `CP`. A weighted sum of their squared lengths depends only on squared
  distances between `A`, `C`, `Q` and `P`. It is smaller for the lifts, whatever the lift
  of `P` is (`TriTet6Score`). But neither segment is longer than its lift, a
  contradiction.
-/

@[expose] public section

namespace Nopert6D

open NopertND

local notation "E6" => EuclideanSpace ℝ (Fin 6)

/-- There exists a 6D nopert with seven vertices, so it is a simplex. -/
theorem ExistsNopertSizeSeven : ∃ V : Finset E6, V.card = 7 ∧ IsNopertND (n := 6) V :=
  ⟨TriTet6.vertices, TriTet6.card_vertices, TriTet6.isNopert⟩

end Nopert6D
