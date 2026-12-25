module

public import NopertND

import SimplexN.SimplexNNopert

/-!
# There is a nopert in every dimension from five on

`ExistsNopertSimplex`: for every `n ≥ 5`, a nopert in ℝⁿ with `n + 1` vertices, the
fewest that a solid can have.

Write `n = k + 5`. The simplex has the six vertices of the 5D nopert of `Nopert5D`,
which form two equilateral triangles, and `k` new ones. The new vertices are at the
squared distance `L = 99/49` from each other and from the six old ones. This is also the
squared distance between the two triangles. So the only longer edges are the
six edges of the triangles, whose squared length is 3. For `k = 0` it is the simplex of
`Nopert5D`. For `k = 1` it is not the one of `Nopert6D`. The parts of the proof are in
the directory `SimplexN`.

## The argument

This does not simply follow from the statement in 5D: the outer shadow has more
vertices, and there are more directions of view. But the proof for `Nopert5D` can
be adapted, and it shows that not even the six old vertices fit into the outer
shadow. Suppose that they do.

* `SimplexNLift`: The shadow of each old inner vertex is a convex combination of the
  shadows of all outer vertices, with positive weights. The same combination of the
  vertices themselves is its *lift*. The direction of view has a component in the old
  ℝ⁵. Give each old vertex a *height*, its coordinate along the unit vector `u` parallel to
  this component. As in 5D, an edge with the height difference `g` and the squared
  length `d` has a lift of squared length at least `d - g²`, and a horizontal
  segment is no longer than its lift.
* `Simplex5Order`, `Simplex5Gaps`: These heights are the ones of a direction in ℝ⁵, so
  the results about their order and their differences apply without a change.
* `SimplexNRows`, `SimplexNLong`: The bounds for the lifts in terms of their majority
  labels hold as in 5D, if each new vertex is a class of its own. In particular, if
  the squared distance of two lifts is above 9/4, then they have different majority
  labels in one of the two triangles, never at new vertices.
* `SimplexNMatch`: Hence three of the old vertices, `A`, `C` and `Q`, have majority labels
  `I`, `J` and `K`, with `I` and `J` in one triangle and `K` in the other.
* `SimplexNNopert`: For a suitable sign the heights are `A < C ≤ Q < P`. So there are
  horizontal segments from `C` to the edge `AP`, and from `Q` to the edge `CP`. A
  weighted sum of their squared lengths is smaller for the lifts, wherever the lift of
  `P` is, even if it uses new vertices (`SimplexNScore`). But neither segment is
  longer than its lift, a contradiction.
-/

@[expose] public section

namespace NopertHighD

open NopertND

/-- In every dimension from five on there is a nopert that is a simplex. -/
theorem ExistsNopertSimplex (n : ℕ) (hn : 5 ≤ n) :
    ∃ V : Finset (EuclideanSpace ℝ (Fin n)), V.card = n + 1 ∧ IsNopertND V :=
  let ⟨V, nopert, card⟩ := SimplexN.exists_nopert n hn
  ⟨V, card, nopert⟩

end NopertHighD
