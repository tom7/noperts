module

public import NopertND

import Simplex5.Simplex5Nopert

/-!
# There is a nopert in five dimensions

`ExistsNopertSizeSix`: a nopert in ℝ⁵ with six vertices, the fewest that a
solid can have. So unlike in ℝ⁴ (`Nopert4D.isRupert_of_simplex4`), not every
simplex is Rupert.

The simplex is the hull of two equilateral triangles of circumradius 1 in
perpendicular planes, with their centers 1/7 apart along the fifth axis. The
proof needs no computation beyond small finite tables. Its parts are in the
directory `Simplex5`.

## The argument

Two vertices have the squared distance 3 if they belong to the same triangle, and
`L = 99/49` otherwise. Suppose that there is a passage.

* `Simplex5Lift`: Every vertex of the inner shadow is a convex combination of
  the vertices of the outer one, with positive weights. The same combination of the
  vertices themselves is its *lift* to the outer simplex. Give each
  inner vertex a *height*, its coordinate along the direction of view. An edge with
  the height difference `g` and the squared length `d` has a lift of squared
  length at least `d - g²`. A horizontal segment is no longer than its lift.
* `Simplex5Rows`, `Simplex5Long`: If a lift has more than half of its weight at
  one vertex, that is its *majority label*. Two lifts with the same label have a
  squared distance below 3/4, and with labels in different triangles below `L`.
  If the squared distance is above 9/4, then the lifts have different majority
  labels in the same triangle.
* `Simplex5Order`, `Simplex5Gaps`: Sort the heights of each triangle. For a
  suitable sign and order of the triangles they are `A < C < T` and `B < Q < P`, with
  `C ≤ Q` and `C - A ≤ P - Q`. Then the edge `AC` and one of the edges `QB` and `QP`
  have squared height differences below 3/4, so their lifts are long.
* `Simplex5Match`: Hence `A`, `C` and `Q` have majority labels `I`, `J` and `K`, with
  `I` and `J` in one triangle and `K` in the other.
* `Simplex5Nopert`: Since `A < C ≤ Q < P`, there are horizontal segments from `C` to
  the edge `AP`, and from `Q` to the edge `CP`. A weighted sum of their squared
  lengths depends only on squared distances between `A`, `C`, `Q` and `P`. It is smaller
  for the lifts, whatever the lift of `P` is (`Simplex5Score`). But neither
  segment is longer than its lift, a contradiction.
-/

@[expose] public section

namespace Nopert5D

open NopertND

local notation "E5" => EuclideanSpace ℝ (Fin 5)

/-- There exists a 5D nopert with six vertices, so it is a simplex. -/
theorem ExistsNopertSizeSix : ∃ V : Finset E5, V.card = 6 ∧ IsNopertND (n := 5) V :=
  ⟨Simplex5.vertices, Simplex5.card_vertices, Simplex5.isNopert⟩

end Nopert5D
