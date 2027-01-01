module

public import MinimalityExtra

/-!
# Statements about pentagonal bipyramids (type 33), part 2 of 4

Definitions of propositions (`def ... : Prop`) in the namespace and the style of `MinimalityExtra.lean`, which has the general
terms and the main results. The proofs are in other modules of `MinimalityExtra/`. Sections:

* A cap that is not beyond the middle corner
* Heights in the views in the plane of a face
* Edge shadows in the coefficients of a solid
* A view in the plane of a face, and a view behind a vertex
* A view in front of a vertex, and the view along a side
* A pentagon shadow along an edge to an apex
* A bipyramid with an outline next to an apex edge
* A bipyramid with a strict outline `A P D Q`
* A bipyramid over a pentagon with a stopped wall
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

section TwoNeighboringOutlines

/-! ## A cap that is not beyond the middle corner

The solid is a tetrahedron with three caps with the labels of the section above: the hub `0`, the base `123`, the caps `4` on `012`, `5` on `023` and `6` on `013`, and the numbers of the caps of
`IsCapWithNumbers`. -/

open scoped RealInnerProductSpace

/-- **Outlines around exactly two neighboring vertices of the pentagon.** The solid is a bipyramid over a pentagon `y 0`, `y 1`, `y 2`, `y 3`, `y 4` with the apexes `x 5` and `x 6`. The indices are numbers modulo 5. `U i` and `V i` are the outer normals of the faces at the side from `y i` to `y (i + 1)`, with the apex `x 5` and with the apex `x 6`. A face is visible in a view if its normal has a positive product with the view, and hidden if the product is negative. We say that `y j` has an outline if there is a view with the outline `y (j - 1)`, `x 5`, `y (j + 1)`, `x 6`. Suppose that:
* For every `k`, the plane of `y k`, `x 5`, `x 6` separates `y (k + 1)` and `y (k + 2)` from `y (k + 3)` and `y (k + 4)`.
* `y 0` and `y 1` have an outline, and `y 2`, `y 3`, `y 4` do not have one.
* `x 5` and `y 4` are strictly on the same side of the plane of `y 3`, `y 0`, `y 1`. (If `x 6` and `y 4` are on the same side, exchange the names of the apexes.)
* One of the four faces at the two sides of the pentagon at `y 3` has a wrong order of distances: Of the vertices `y 0` and `y 1`, the one that is next to the side has the larger distance.
* Two views do not occur together with a wrong order: If the face `U 1` has a wrong order of `y 3` and `y 4`, then there is no view `r • (x 5 - y 1) - (y 2 - y 1)` with `r > 0` in which `V 3` is seen from the side, `U 3` is hidden, and `U 4` and `V 0` are visible. The second condition is the same for the other direction of the pentagon, with the apexes exchanged. These are views at the vertices `y 1` and `y 0`, the two with an outline.
* The same two conditions for `y 2` and `y 4`, the other neighbors of `y 1` and `y 0`, are `¬ O` and `¬ O'`. At least one of them is true.
* If two of the faces are parallel, then some of the signs in the argument below are as they should be. There are three pairs: `V 0` and `U 3`, `U 0` and `V 2`, `U 1` and `V 4`. If no two faces without a common vertex are parallel, then nothing is assumed here.

Then the solid is locally Rupert, and so is every image of it under a linear bijection. No length and no angle occurs in this statement.

If none of the views at any vertex exists, then the solid is locally Rupert by `BipyramidWithWrongOrdersLocally`. Here one of the views at `y 2` and `y 4` can exist. An example is given by the pentagon `(3, 2, -3)`, `(4, -1, -1)`, `(-3, -3, -1)`, `(-4, -1, -1)`, `(-2, 2, 0)` and the apexes `(0, 0, 1)`, `(0, 0, -3)`. In this example `O` is true.

The order of distances in `O` cannot be omitted in the third step below. For the pentagon `(3, -1, 3)`, `(2, 1, 2)`, `(-1, 1, -1)`, `(-1, 0, -1)`, `(2, -3, 3)` with the apexes `(0, 0, 2)`, `(0, 0, -2)` the view in `O` exists, and `V 2` is visible in the view from `y 1` to `x 5`.

Why: The faces have signs in the view from `y 1` to `x 5`, and in the view from `y 0` to `x 6`. The other direction of the pentagon, with the apexes exchanged, is a symmetry that exchanges these views, and also the faces `V 2`, `V 4` in the first view with `U 3`, `U 1` in the second one. By this symmetry we can assume that `V 2` has the wrong order at `y 3`.
* The plane of `y 3`, `y 0`, `y 1` separates `x 5` and `y 4` from `x 6` and `y 2`, because `y 2` does not have an outline. There are limits of views with an outline for `y 0`, in the plane of `V 0`, and limits of views with an outline for `y 1`, in the plane of `U 0`. This is where the conditions for `y 1` and `y 0` are used. `V 4` is visible in the first view, or `U 1` is visible in the second one, or these two faces are parallel. The reason is that `y 3` does not have an outline.
* If `V 2` and `V 4` are visible in the first view, then `BipyramidApexEdgeAtNarrowVertexLocally` applies. The same is true if `U 3` and `U 1` are visible in the second one.
* If `O` is true, then `V 2` is hidden in the first view. To see this, put `y 2` at the origin. Then `a y 1` is `x 5` plus a combination of `y 3` and `x 6`, with a number `a > 0`. In the view in `O` the face `U 4` is seen from the side and `U 1` is visible. It follows that `a y 1` has a larger product with `U 4` than `x 5`. But `y 1` has a smaller product than `x 5`. So `a > 1`, and this is the sign of `V 2`. In the same way, `U 3` is hidden in the second view if `O'` is true.
* Go from the first view to a view with the outline for `y 1`. The faces at `y 1` are hidden or seen from the side on the way, and only `V 2` and `V 4` can change from hidden to visible. The last point where this happens is a limit view in the plane of `V 2` or in the plane of `V 4`. So it is one of the limit views in `BipyramidWithViewAlongApexEdgeLocally`, for the edge from `y 2` to `x 6` or for the edge from `y 0` to `x 6`.
* Suppose that this is the edge from `y 0` to `x 6`. If `U 3` is hidden and `U 1` is visible in the second view, then that theorem applies. This is the case, for example, if `V 2` is visible in the first view, `V 4` is not, and `U 3` is not seen from the side in the second one.
* Suppose that it is the edge from `y 2` to `x 6`. If `V 2` is not visible in the first view and `O` is false, then the theorem applies. Its other conditions follow because `y 2` and `y 3` do not have an outline.

If `V 2` is not visible in the first view and `U 3` is not visible in the second one, then `O` or `O'` is false, and one of the last two cases occurs, possibly after the symmetry. -/
def BipyramidTwoNeighboringOutlinesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    (∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} (U i)) →
    (∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} (V i)) →
    let y := fun i : Fin 5 => x (Fin.castAdd 2 i)
    let o := fun k i => det3 (x 5 - y k) (x 6 - y k) (y i - y k)
    (∀ k, 0 < o k (k + 1) * o k (k + 2) ∧ 0 < o k (k + 4) * o k (k + 3)) →
    (∃ u, HasOutline x u ![4, 5, 1, 6]) → (∃ u, HasOutline x u ![0, 5, 2, 6]) →
    (¬ ∃ u, HasOutline x u ![1, 5, 3, 6]) → (¬ ∃ u, HasOutline x u ![2, 5, 4, 6]) → (¬ ∃ u, HasOutline x u ![3, 5, 0, 6]) →
    0 < det3 (y 0 - y 3) (y 1 - y 3) (x 5 - y 3) * det3 (y 0 - y 3) (y 1 - y 3) (y 4 - y 3) →
    (⟪V 3, y 0 - y 1⟫ < 0 ∨ ⟪U 3, y 0 - y 1⟫ < 0 ∨ 0 < ⟪V 2, y 0 - y 1⟫ ∨ 0 < ⟪U 2, y 0 - y 1⟫) →
    let view := fun n₀ n₁ n₂ n₃ g e : ℝ³ => ∃ r : ℝ, 0 < r ∧ ⟪n₀, r • g - e⟫ = 0 ∧ ⟪n₁, r • g - e⟫ < 0 ∧ 0 < ⟪n₂, r • g - e⟫ ∧ 0 < ⟪n₃, r • g - e⟫
    let O := ⟪V 2, y 4 - y 0⟫ < 0 ∧ view (U 4) (V 4) (V 0) (U 1) (x 6 - y 2) (y 3 - y 2)
    let O' := ⟪U 3, y 2 - y 1⟫ < 0 ∧ view (V 1) (U 1) (U 0) (V 4) (x 5 - y 4) (y 3 - y 4)
    ¬ (⟪U 1, y 3 - y 4⟫ < 0 ∧ view (V 3) (U 3) (U 4) (V 0) (x 5 - y 1) (y 2 - y 1)) →
    ¬ (⟪V 4, y 3 - y 2⟫ < 0 ∧ view (U 2) (V 2) (V 1) (U 0) (x 6 - y 0) (y 4 - y 0)) →
    ¬ (O ∧ O') →
    (∀ c : ℝ, c < 0 → V 0 = c • U 3 → 0 < ⟪V 4, x 5 - y 1⟫ ∧ (0 < ⟪V 2, x 5 - y 1⟫ ∨ ¬ O)) →
    (∀ c : ℝ, c < 0 → U 0 = c • V 2 → 0 < ⟪U 1, x 6 - y 0⟫ ∧ (0 < ⟪U 3, x 6 - y 0⟫ ∨ ¬ O')) →
    (∀ c : ℝ, c < 0 → U 1 = c • V 4 → ⟪V 2, x 5 - y 1⟫ ≤ 0 ∧ ¬ O ∨ ⟪U 3, x 6 - y 0⟫ ≤ 0 ∧ ¬ O') →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **One outline and two missing outlines.** The solid and the words are those of `BipyramidTwoNeighboringOutlinesLocally`. Suppose that:
* For every `k`, the plane of `y k`, `x 5`, `x 6` separates `y (k + 1)` and `y (k + 2)` from `y (k + 3)` and `y (k + 4)`.
* `y 1` has an outline, and `y 2` and `y 3` do not have one. Nothing is assumed about `y 0` and `y 4`.
* `y 1` has a larger distance than `y 0` from the plane of the face `V 2`, and `x 5` and `y 4` are strictly on the same side of the plane of `y 3`, `y 0`, `y 1`.
* It is not true that `V 2` has a wrong order of `y 4` and `y 0` and that there is a view `r • (x 6 - y 2) - (y 3 - y 2)` with `r > 0` in which `U 4` is seen from the side, `V 4` is hidden, and `V 0` and `U 1` are visible.
* In the view from `y 1` to `x 5`, the face `V 2` is not visible, and the face `V 4` is not hidden.

Then the solid is locally Rupert, and so is every image of it under a linear bijection.

An example is given by the pentagon `(1, 4, -3)`, `(-4, 1, 2)`, `(-1, -3, 1)`, `(0, -3, 1)`, `(3, 1, 0)` and the apexes `(0, 0, 4)`, `(0, 0, -1)`. Here `y 0`, `y 1` and `y 4` have an outline.

Why: The conditions of `BipyramidWithViewAlongApexEdgeLocally` for the edge from `y 2` to `x 6` are true. Go from the view from `y 1` to `x 5` to a view with the outline for `y 1`. The face `V 4` is not hidden on the way, and `V 2` changes from hidden to visible. The view in which `V 2` is seen from the side is the first limit view. The second one, in the plane of `U 1`, exists because `y 3` does not have an outline, and because of the fourth condition. -/
def BipyramidOutlineAndTwoMissingOnesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    (∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} (U i)) →
    (∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} (V i)) →
    let y := fun i : Fin 5 => x (Fin.castAdd 2 i)
    let o := fun k i => det3 (x 5 - y k) (x 6 - y k) (y i - y k)
    (∀ k, 0 < o k (k + 1) * o k (k + 2) ∧ 0 < o k (k + 4) * o k (k + 3)) →
    (∃ u, HasOutline x u ![0, 5, 2, 6]) → (¬ ∃ u, HasOutline x u ![1, 5, 3, 6]) → (¬ ∃ u, HasOutline x u ![2, 5, 4, 6]) →
    0 < ⟪V 2, y 0 - y 1⟫ → 0 < det3 (y 0 - y 3) (y 1 - y 3) (x 5 - y 3) * det3 (y 0 - y 3) (y 1 - y 3) (y 4 - y 3) →
    ¬ (⟪V 2, y 4 - y 0⟫ < 0 ∧ ∃ r : ℝ, 0 < r ∧ ⟪U 4, r • (x 6 - y 2) - (y 3 - y 2)⟫ = 0 ∧ ⟪V 4, r • (x 6 - y 2) - (y 3 - y 2)⟫ < 0 ∧
      0 < ⟪V 0, r • (x 6 - y 2) - (y 3 - y 2)⟫ ∧ 0 < ⟪U 1, r • (x 6 - y 2) - (y 3 - y 2)⟫) →
    ⟪V 2, x 5 - y 1⟫ ≤ 0 → 0 ≤ ⟪V 4, x 5 - y 1⟫ →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end TwoNeighboringOutlines

section HeightsInAFacePlane

/-! ## Heights in the views in the plane of a face

The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`. A face is visible in a view if its normal has a positive product with the view, and hidden if the product is negative. The height of a vertex is its product with the view.
All conditions on the views are about signs of such products. So they do not change if a linear bijection `A` is applied to the solid, and the statements are about all these images: about every choice of the lengths and angles. -/

open scoped RealInnerProductSpace

/-- **The heights in the view along the edge from a vertex of the pentagon to an apex.** Suppose that the faces `346` and `046` are hidden in the view `x 1 - x 5` along the edge `15`. If an image of the solid is not locally Rupert, and its angle at `1` between the edges `12` and `15` is less than 90 degrees, then its angle at `1` between `10` and `15` is less than 90 degrees, too, and `6` is at least as high as `0` in the view along the edge.

Why: The angle at `1` says that `2` is lower than `1` in this view. Tilt the view a little, so that the faces `015` and `125` are hidden and all heights are different. The faces `016` and `126` are visible, and `346` and `046` are hidden. So the outline is `1 0 6 3 2` or `1 0 6 2`.
In the first case the edge `26` is visible, and it passes in front of the diagonals `13` and `03`. So the ends of such a diagonal are not both higher than `2` and `6`.
If `0` is higher than `6`, or higher than `1`, then it follows that the outline is unimodal. If `0` and `1` have the same height before the tilt, then the tilt can be chosen such that `0` is higher. So in all these cases the solid is locally Rupert.

An example is given by the points `(1, 1, 0)`, `(-1, 2, 0)`, `(-2, 1, -2)`, `(0, 0, -2)`, `(1, 1, -1)`, `(1, 2, -2)`, `(0, -2, 1)`. The products of `x 5 - x 1` with `x 2 - x 1`, `x 0 - x 1` and `x 6 - x 1` are `2`, `4` and `0`. So the conclusion is true for this solid. If all third coordinates are multiplied by `2`, then the products are `14`, `4` and `-6`, and it is still true. If `(x, y, z)` is replaced by `(x - 3 * y, y, z)`, then the products are `8`, `10` and `24`. Then `0` is higher than `6`, so this image is locally Rupert. -/
def HeightsInTheViewAlongAnApexEdge : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    ⟪V 3, x 1 - x 5⟫ < 0 → ⟪V 4, x 1 - x 5⟫ < 0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, ¬ IsLocallyRupert (Finset.univ.image fun i => A (x i)) →
      0 < ⟪A (x 2 - x 1), A (x 5 - x 1)⟫ →
      0 < ⟪A (x 0 - x 1), A (x 5 - x 1)⟫ ∧ 0 ≤ ⟪A (x 0 - x 6), A (x 5 - x 1)⟫

/-- **Products at a vertex of the pentagon with a view in a face plane.** Look at the solid along the views `w s = s • (x 5 - x 1) - (x 2 - x 1)`, which are in the plane of the face `125`. Suppose that:
* The plane of `1`, `5`, `6` separates `4` from `2` and `3`. (It always separates `0` from `2`.)
* There is a number `r > 0` such that the face `346` is seen from the side in the view `w r`, `345` is hidden, and `045` and `016` are visible.
* The face `346` is hidden in the view `x 1 - x 5` along the edge `15`. (If the other conditions are true, this is so if `3` has a larger distance than `4` from the plane of the face `125`.)

Suppose that an image of the solid under a linear bijection is not locally Rupert. In the following, the numbers are the names of the vertices of this image, and `w s` is its view.
* In the view `w r`, `1` is at least as high as `5`.
* If the face `345` is not hidden in a view `w s`, and `016` is visible, then `5` is at least as high as `1` in this view.
* Suppose that the face `046` is hidden in the view along the edge `15`, too. Then the angle at `1` between `10` and `15` is less than 90 degrees, and the angle between `16` and `15` is at most 90 degrees. The product of `x 5 - x 1` with `x 0 - x 1` is at least as large as the product with `x 6 - x 1`.
  If the face `345` is not hidden in a view `w s`, or if `016` is not visible, then `5` and `6` are both at least as high as `1` in this view.

Why: For large `s` the point `5` is higher than `1` in the view `w s`, and for small `s` it is lower. Let `w t` be the view in which they have the same height, so it is perpendicular to the edge `15`. The angle at the edge `15` between the face `125` and the plane `156` is at least 90 degrees if and only if `6` is at least as high as `1` in this view.
First, next to `w r` the outline is the quadrilateral `1 5 4 6`, and the diagonal `14` is in front, so `1` is at least as high as `5`. So `r ≤ t`, and `t` is positive. Second, if `016` is visible at the view in which `345` is seen from the side, then next to it the outline is `1 5 3 6`, and `56` is in front, so `5` is at least as high as `1`.
Third, suppose that `046` is hidden in the view along `15`. Because `t` is positive, `HeightsInTheViewAlongAnApexEdge` can be used. `6` is farther than `0` from the plane of the face `125`, because `016` is visible in the view `w r`. With the two inequalities for the heights along the edge it follows that `016` is visible in the view `w t`, too.
So the argument of `BipyTwoWallsInOtherOrderHasLargeAngle` works: `345` is hidden in the view `w t` or seen from the side, and `6` is at least as high as `1` there. For slightly smaller numbers than `r` the outline is also `1 5 4 6`, so `1` is at least as high as `6`. From `w t` to this view the height of `6` above `1` changes by a negative multiple of the product of `x 5 - x 1` and `x 6 - x 1`. So this product is not negative.
In a view `w s` as in the last item, `s` is at least `t`. So `5` and `6` are at least as high as `1`, as in the view `w t`.

An example is given by the points `(1, 1, 0)`, `(-1, 2, 0)`, `(-2, 1, -2)`, `(0, 0, -2)`, `(1, 1, -1)`, `(1, 2, -2)`, `(0, -2, 1)`. Here `r = 1 / 7`, and `345` is seen from the side in the view `w (1 / 6)`. All conditions are true, also that `046` is hidden. But `5` is lower than `1` in the view `w (1 / 6)`, so this solid is locally Rupert. -/
def HeightsInTheViewsInAFacePlane : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (r : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let o := fun i => det3 (x i - x 1) (x 5 - x 1) (x 6 - x 1)
    0 < o 2 * o 3 → o 2 * o 4 < 0 →
    let w := fun s : ℝ => s • (x 5 - x 1) - (x 2 - x 1)
    0 < r → ⟪V 3, w r⟫ = 0 → ⟪U 3, w r⟫ < 0 → 0 < ⟪U 4, w r⟫ → 0 < ⟪V 0, w r⟫ → ⟪V 3, x 1 - x 5⟫ < 0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, ¬ IsLocallyRupert (Finset.univ.image fun i => A (x i)) →
      ⟪A (w r), A (x 5 - x 1)⟫ ≤ 0 ∧
      (∀ s, 0 ≤ ⟪U 3, w s⟫ → 0 < ⟪V 0, w s⟫ → 0 ≤ ⟪A (w s), A (x 5 - x 1)⟫) ∧
      (⟪V 4, x 1 - x 5⟫ < 0 →
        0 < ⟪A (x 0 - x 1), A (x 5 - x 1)⟫ ∧ 0 ≤ ⟪A (x 0 - x 6), A (x 5 - x 1)⟫ ∧ 0 ≤ ⟪A (x 6 - x 1), A (x 5 - x 1)⟫ ∧
        ∀ s, 0 ≤ ⟪U 3, w s⟫ ∨ ⟪V 0, w s⟫ ≤ 0 → 0 ≤ ⟪A (w s), A (x 5 - x 1)⟫ ∧ 0 ≤ ⟪A (w s), A (x 6 - x 1)⟫)

end HeightsInAFacePlane

section EdgeShadowRules

/-! ## Edge shadows in the coefficients of a solid

`EdgeThroughPlaneOfItsShadowLocally` for the solids with a tip and two triangles, and for bipyramids over a pentagon. The hypotheses are inequalities for the coefficients, or signs of determinants. No length and no angle occurs. -/

open scoped RealInnerProductSpace

/-- **A view along an edge from a narrow vertex to an apex.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. The pentagon does not have to be flat. Suppose that:
* The plane of `0`, `5`, `6` does not separate `1` and `2` strictly. This means: In the projection along `56`, the angle from `0` over `1` to `2` is at most 180 degrees.
* In the view from `1` to `5`, the faces `236` and `046` are visible.

Then the solid is locally Rupert, and so is every image of it under a linear bijection. So if a bipyramid is not locally Rupert and has such a view at `1`, then the angle at `1` is larger than 180 degrees.

An example is given by the points `(2, 0, 0)`, `(1, -2, 1)`, `(-1, -1, 0)`, `(-1, 1, 0)`, `(0, 1, 0)`, `(0, 0, 1)`, `(0, 0, -1)`.

Why: The edges `06` and `26` are between a visible and a hidden face, and the faces `015` and `125` are seen from the side. So the shadow along the edge from `1` to `5` is the quadrilateral `1 0 6 2`. Take `6` as the origin. The points `2` and `5` are on the same side of the plane of `0`, `1`, `6`, because this is the plane of a face. With the first condition it follows that the plane of `0`, `6`, `2` does not have
`1` and `5` strictly on the same side. So it meets the edge, and `EdgeThroughPlaneOfItsShadowLocally` applies. The other faces are not needed. -/
def BipyramidApexEdgeAtNarrowVertexLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {0, 4, 6} (V 4) →
    let o := fun k i => det3 (x 5 - x k) (x 6 - x k) (x i - x k)
    0 ≤ o 0 1 * o 0 2 →
    0 < ⟪V 2, x 5 - x 1⟫ → 0 < ⟪V 4, x 5 - x 1⟫ →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end EdgeShadowRules

section EarlyWall

/-! ## A view in the plane of a face, and a view behind a vertex

The words are those of the section `HeightsInAFacePlane`. The hypotheses are signs of faces in views and one inequality for coordinates. -/

open scoped RealInnerProductSpace

/-- **A bipyramid that is locally Rupert because of a view behind a vertex.** Suppose that:
* The plane of `1`, `5`, `6` separates `4` from `2` and `3`. (It always separates `0` from `2`.)
* The view `w = r • (x 5 - x 1) - (x 2 - x 1)` is in the plane of the face `125`. The face `346` is seen from the side in it, `345` is hidden, and `016` is visible. In the view `x 1 - x 5` along the edge `15`, the face `346` is hidden.
* The numbers `a`, `b`, `m` are coordinates of `6`, and `i`, `d`, `f` are coordinates of `4`: `x 6 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) - m • (x 5 - x 1)` and `x 4 - x 1 = i • (x 6 - x 1) - d • (x 2 - x 1) + f • (x 5 - x 1)`.
* The view `v = (x 0 - x 1) + ρ • (x 5 - x 1)` with `ρ ≥ 0` is a limit of views in which the outline is a quadrilateral with the corners `0`, `5`, `6`, and the diagonal `56` is in front. This is the condition with the two cases below: The fourth corner is `3` or `2`. For `ρ = 0` this is the view along the side `01`.
* The view `u = (x 2 - x 1) - h • (x 6 - x 1) - k • (x 5 - x 1)` with `h, k ≥ 0` is a limit of views in which the four faces at `0` are hidden and all other faces are visible. (Only four of the signs are in the list below, because the others follow.)
* `(a - 1) * d ≤ (1 - i) * h * b ^ 2`. So it is best to choose `h` as large as possible.

Then the image of the solid under every linear bijection is locally Rupert. So this is true for every choice of the lengths and angles.

Why: Suppose that an image is not locally Rupert. In the following, the numbers are the names of the vertices of this image. By `HeightsInTheViewsInAFacePlane`, the foot of `2` on the line `15` is not before the wall `r`, the angle at the edge `15` between the face `125` and the plane `156` is at least 90 degrees, and in the direction from `1` to `5`, `6` is at least as high as `1`, and `0` is at least as high as `6`.
Let `P` and `N` be the shadows of `6 - 1` and of `a • (0 - 1)` along the edge `15`. The shadow of `b • (2 - 1)` is `P - N`, so the angle says that `⟪P, P⟫ ≤ ⟪P, N⟫`. There are two quadrilateral outlines.
In the view `v`, `5` and `6` are at least as high as `0`. The first of these says that the foot of `0` on the line `15` is before `5`. The second one gives `⟪N, N⟫ ≤ a * ⟪P, N⟫`, and even a little more.
In the view `u`, `6` is at least as high as `4`. In the direction from `1` to `5`, the view `u` is positive, and `4` is higher than `6`. So the shadows of `u` and of `6 - 4` have a positive product. With the inequality for the angle this gives `(d + b * (1 - i) * (h * b)) * ⟪P, N⟫ < d * ⟪N, N⟫`.
Together, `d + b * (1 - i) * (h * b) < a * d`. This is the opposite of the last hypothesis.

An example is given by the points `(1, -3, 5)`, `(0, 0, 0)`, `(0, 4, 0)`, `(2, 1, 2)`, `(1, -2, 5)`, `(0, 0, 4)`, `(4, 0, 0)`, with `r = 4 / 7`, `a = 4`, `b = 3`, `m = 5`, `i = 1 / 4`, `d = 1 / 2`, `f = 5 / 4`, `ρ = 0`, `h = k = 1 / 4`. The last inequality is `3 / 2 ≤ 27 / 16`.
There `BipyramidWithAnEarlyWallLocally` can't be used with these names of the vertices, because `045` is visible in the view with `k = 0` in which `346` is seen from the side. -/
def BipyramidWithViewBehindVertexLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (r a b m i d f h k ρ : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let o := fun i => det3 (x i - x 1) (x 5 - x 1) (x 6 - x 1)
    0 < o 2 * o 3 → o 2 * o 4 < 0 →
    -- the wall of `346`
    let w := r • (x 5 - x 1) - (x 2 - x 1)
    ⟪V 3, w⟫ = 0 → ⟪U 3, w⟫ < 0 → 0 < ⟪V 0, w⟫ → ⟪V 3, x 1 - x 5⟫ < 0 →
    -- the coordinates of `6` and `4`
    x 6 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) - m • (x 5 - x 1) →
    x 4 - x 1 = i • (x 6 - x 1) - d • (x 2 - x 1) + f • (x 5 - x 1) →
    -- the view along the side `01`, or a view near it
    let v := (x 0 - x 1) + ρ • (x 5 - x 1)
    let e := det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0)
    0 ≤ ρ →
    (⟪U 2, v⟫ < 0 ∧ ⟪V 2, v⟫ < 0 ∧ 0 ≤ ⟪U 3, v⟫ ∧ 0 < e * det3 (x 3 - x 0) (x 5 - x 0) (x 6 - x 0)) ∨
      (0 ≤ ⟪U 2, v⟫ ∧ 0 ≤ ⟪V 2, v⟫ ∧ 0 < e * det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0)) →
    -- the view in which the faces at `0` are hidden
    let u := (x 2 - x 1) - h • (x 6 - x 1) - k • (x 5 - x 1)
    0 ≤ h → 0 ≤ k → ⟪U 0, u⟫ < 0 → ⟪U 4, u⟫ ≤ 0 → ⟪V 4, u⟫ ≤ 0 → 0 ≤ ⟪V 3, u⟫ →
    (a - 1) * d ≤ (1 - i) * h * b ^ 2 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **A bipyramid with an early wall.** This is the simplest case of `BipyramidWithViewBehindVertexLocally`: `k = 0`, and the face `346` is seen from the side in the view `u = (x 2 - x 1) - h • (x 6 - x 1)`. This view is in the plane of the face `126`. The face `015` is hidden in it, and `045` is not visible. The other hypotheses are the same.

Why: `346` is more visible than `046` in the views with `k ≤ r`, so `046` is hidden in `u`. From the coordinates of `4` it follows that `h` is positive.

An example is given by the points `(1, -3, 1)`, `(0, 0, 0)`, `(0, 3, 0)`, `(2, 2, 1)`, `(1, -1, 3)`, `(0, 0, 3)`, `(3, 0, 0)`, with `r = 1 / 5`, `a = b = 3`, `m = 1`, `i = d = 1 / 3`, `f = 1`, `ρ = 0`, `h = 1 / 7`. The last inequality is `2 / 3 ≤ 6 / 7`. -/
def BipyramidWithAnEarlyWallLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (r a b m i d f h ρ : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let o := fun i => det3 (x i - x 1) (x 5 - x 1) (x 6 - x 1)
    0 < o 2 * o 3 → o 2 * o 4 < 0 →
    let w := r • (x 5 - x 1) - (x 2 - x 1)
    ⟪V 3, w⟫ = 0 → ⟪U 3, w⟫ < 0 → 0 < ⟪V 0, w⟫ → ⟪V 3, x 1 - x 5⟫ < 0 →
    x 6 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) - m • (x 5 - x 1) →
    x 4 - x 1 = i • (x 6 - x 1) - d • (x 2 - x 1) + f • (x 5 - x 1) →
    let v := (x 0 - x 1) + ρ • (x 5 - x 1)
    let e := det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0)
    0 ≤ ρ →
    (⟪U 2, v⟫ < 0 ∧ ⟪V 2, v⟫ < 0 ∧ 0 ≤ ⟪U 3, v⟫ ∧ 0 < e * det3 (x 3 - x 0) (x 5 - x 0) (x 6 - x 0)) ∨
      (0 ≤ ⟪U 2, v⟫ ∧ 0 ≤ ⟪V 2, v⟫ ∧ 0 < e * det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0)) →
    let u := (x 2 - x 1) - h • (x 6 - x 1)
    ⟪V 3, u⟫ = 0 → ⟪U 0, u⟫ < 0 → ⟪U 4, u⟫ ≤ 0 →
    (a - 1) * d ≤ (1 - i) * h * b ^ 2 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end EarlyWall

section InFrontOfAVertex

/-! ## A view in front of a vertex, and the view along a side

The words are those of the section `HeightsInAFacePlane`. As in the section `EarlyWall`, the hypotheses are signs of faces in views and inequalities for coordinates. -/

open scoped RealInnerProductSpace

/-- **A bipyramid that is locally Rupert because of a view in front of a vertex.** All coordinates are for the origin `1` and the three edges from `1` to `6`, `2` and `5`. Suppose that:
* The numbers `a`, `b`, `m` are coordinates of `6`, `i`, `d`, `f` are coordinates of `4`, and `J`, `c`, `k` are coordinates of `3`, as in the three equations below. The numbers `c` and `d` are positive. This means that the plane of `1`, `5`, `6` separates `4` from `2` and `3`.
* The view `w r = r • (x 5 - x 1) - (x 2 - x 1)` with `r > 0` is in the plane of the face `125`. The face `346` is seen from the side in it, `345` is hidden, and `045` and `016` are visible. In the view `x 1 - x 5` along the edge `15`, the face `046` is hidden.
* The view `u = b • (x 2 - x 1) - h • (x 6 - x 1) - m • (x 5 - x 1)` with `h ≤ 1` is a limit of views in which the four faces at `2` are visible and all other faces are hidden. (Only four of the signs are in the list below, because the others follow. This view is in the plane of the face `016`.)
* The view `v = x 2 - x 3` along the side `23` is a limit of views in which the outline is the pentagon `0 4 5 2 6`. (Again, some signs are not in the list because they follow.) The plane of `2`, `5`, `6` does not have `1` and `4` strictly on the same side: This is `1 ≤ i - d + f`.
  The inequality `(a - 1) * (f - d - 1) ≤ i * (b - m)` says that in the affine relation `p • x 5 + q • x 6 = a' • x 0 + b' • x 4 + x 2` between the five corners, `a' ≤ q`.
* `c * (a - 1) ≤ (1 - c) * h` and `c * J * (a - 1) < h * (k - (1 - J) * (1 - c))`. So it is best to choose `h` as large as possible.
* There is a number `s` such that `345` is not hidden in the view `w s`, or `016` is not visible, and `c * J * (a - 1 - m + s * b) < (1 - c) * h * (J + k - 1 + c * s)`. It is best to choose `s` as small as possible.

Then the image of the solid under every linear bijection is locally Rupert. So this is true for every choice of the lengths and angles.

Why: Suppose that an image is not locally Rupert. In the following, the numbers are the names of the vertices of this image. There are six comparisons of heights:
By `HeightsInTheViewsInAFacePlane`, `6` is at least as high as `1` in the direction from `1` to `5`, `0` is higher than `1` and at least as high as `6`, and `6` is at least as high as `1` in the view `w s`.
In the view `-u` the outline is the quadrilateral `5 3 6 1`, and the diagonal `56` is in front, because `2` is behind it. So `5` and `6` are at least as high as `3`.
In the view `v` the outline is a pentagon, and the diagonal `02` is in front of `46`. So `0` is at least as high as `6` by `PentagonalOutlineInequalities`.
Now multiply five of these differences of heights by weights and add them. The weights are polynomials in the coordinates. They can be chosen such that all products of edges cancel, except the product of `x 6 - x 1` and `x 5 - x 1`. This one has a negative factor, by the last inequality. The other inequalities say that the weights are not negative.
So this product is zero, that is, `1` and `6` have the same height in the direction from `1` to `5`. But then `0` is higher than `6`, and this difference has a positive weight, a contradiction. No square is estimated, so nothing about the size of the shadows is used.

An example is given by the points `(3, -2, 2)`, `(0, 0, 0)`, `(0, 2, 0)`, `(3, 1, 2)`, `(2, -1, 5)`, `(0, 0, 5)`, `(4, 0, 0)`, with `r = 2 / 15`, `a = b = 4 / 3`, `m = 8 / 15`, `i = d = 1 / 2`, `f = 1`, `J = 3 / 4`, `c = 1 / 2`, `k = 2 / 5`, `h = 1`, `s = 1 / 2`. The last inequality is `7 / 40 < 1 / 5`. -/
def BipyramidWithViewInFrontOfVertexLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (r a b m i d f J c k h s : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    -- the coordinates of `6`, `4` and `3`
    x 6 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) - m • (x 5 - x 1) →
    x 4 - x 1 = i • (x 6 - x 1) - d • (x 2 - x 1) + f • (x 5 - x 1) →
    x 3 - x 1 = J • (x 6 - x 1) + c • (x 2 - x 1) + k • (x 5 - x 1) →
    0 < c → 0 < d →
    -- the wall of `346`
    let w := fun s : ℝ => s • (x 5 - x 1) - (x 2 - x 1)
    0 < r → ⟪V 3, w r⟫ = 0 → ⟪U 3, w r⟫ < 0 → 0 < ⟪U 4, w r⟫ → 0 < ⟪V 0, w r⟫ → ⟪V 4, x 1 - x 5⟫ < 0 →
    -- the view in front of `2`
    let u := b • (x 2 - x 1) - h • (x 6 - x 1) - m • (x 5 - x 1)
    h ≤ 1 → 0 ≤ ⟪V 2, u⟫ → 0 ≤ ⟪U 2, u⟫ → ⟪U 3, u⟫ < 0 →
    -- the view along the side `23`
    let v := x 2 - x 3
    0 ≤ ⟪V 0, v⟫ → 0 < ⟪U 4, v⟫ → 1 ≤ i - d + f → (a - 1) * (f - d - 1) ≤ i * (b - m) →
    -- the inequalities for the coordinates
    c * (a - 1) ≤ (1 - c) * h → c * J * (a - 1) < h * (k - (1 - J) * (1 - c)) →
    0 ≤ ⟪U 3, w s⟫ ∨ ⟪V 0, w s⟫ ≤ 0 → c * J * (a - 1 - m + s * b) < (1 - c) * h * (J + k - 1 + c * s) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **The same with a hidden face instead of the last inequality.** The number `s` and the two conditions for it are not needed if the face `345` is not visible in the direction from `1` to `6`. All other hypotheses are those of `BipyramidWithViewInFrontOfVertexLocally`.

Why: Let `s` be the number such that `345` is seen from the side in the view `w s`. The coordinates of `3` say that `J + k - 1 + c * s = J * (1 - H)`, where `H ≤ 0` is the quotient of the products of `U 3` with `x 6 - x 1` and with `x 5 - x 1`. The face `345` is hidden in the view `u`, so `s * b - m < H * h`. With `c * (a - 1) ≤ (1 - c) * h` this gives the last inequality.

An example is given by the points `(3, -4, 2)`, `(0, 0, 0)`, `(0, 2, 0)`, `(4, 1, 1)`, `(3, -3, 2)`, `(0, 0, 1)`, `(6, 0, 0)`, with `r = 2 / 9`, `a = 2`, `b = m = 4`, `i = 1 / 2`, `d = 3 / 2`, `f = 2`, `J = 2 / 3`, `c = 1 / 2`, `k = h = 1`. There `H = -2 / 5`. -/
def BipyViewInFrontVertexHiddenFaceLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (r a b m i d f J c k h : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    -- the coordinates of `6`, `4` and `3`
    x 6 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) - m • (x 5 - x 1) →
    x 4 - x 1 = i • (x 6 - x 1) - d • (x 2 - x 1) + f • (x 5 - x 1) →
    x 3 - x 1 = J • (x 6 - x 1) + c • (x 2 - x 1) + k • (x 5 - x 1) →
    0 < c → 0 < d →
    -- the wall of `346`
    let w := fun s : ℝ => s • (x 5 - x 1) - (x 2 - x 1)
    0 < r → ⟪V 3, w r⟫ = 0 → ⟪U 3, w r⟫ < 0 → 0 < ⟪U 4, w r⟫ → 0 < ⟪V 0, w r⟫ → ⟪V 4, x 1 - x 5⟫ < 0 →
    -- the view in front of `2`
    let u := b • (x 2 - x 1) - h • (x 6 - x 1) - m • (x 5 - x 1)
    h ≤ 1 → 0 ≤ ⟪V 2, u⟫ → 0 ≤ ⟪U 2, u⟫ → ⟪U 3, u⟫ < 0 →
    -- the view along the side `23`
    let v := x 2 - x 3
    0 ≤ ⟪V 0, v⟫ → 0 < ⟪U 4, v⟫ → 1 ≤ i - d + f → (a - 1) * (f - d - 1) ≤ i * (b - m) →
    -- the inequalities for the coordinates
    c * (a - 1) ≤ (1 - c) * h → c * J * (a - 1) < h * (k - (1 - J) * (1 - c)) →
    ⟪U 3, x 6 - x 1⟫ ≤ 0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end InFrontOfAVertex

section PentagonAlongAnApexEdge

/-! ## A pentagon shadow along an edge to an apex -/

open scoped RealInnerProductSpace

/-- **A bipyramid with a pentagon shadow along an apex edge, and one more view.** All coordinates are for the origin `3` and the three edges from `3` to `5`, `4` and `6`. Suppose that:
* The numbers `a`, `b`, `m` are coordinates of `5`, `J`, `c`, `k` are coordinates of `0`, and `i`, `d`, `f` are coordinates of `1`, as in the three equations below.
* `c` and `d` are positive, `i ≤ J < 1` and `k ≤ J * m`.
* `045` is hidden in the view from `3` to `2`, and `046` is visible in the view from `5` to `1`.
* `015` is not visible in the view `b • (x 4 - x 3) - (x 5 - x 3)`, or not visible in the view `b • (x 4 - x 3) - m • (x 6 - x 3)`.
* The view `w = b • (x 4 - x 3) - h • (x 5 - x 3)` with `0 < h ≤ 1` is in the plane of the face `345`. It is a limit of views in which the faces `015`, `345`, `016` are visible and `125`, `126`, `236` are hidden. (So the outline next to `w` is the quadrilateral `1 5 3 6`.)

Then the image of the solid under every linear bijection is locally Rupert. So this is true for every choice of the lengths and angles.

Why: Look along the edge from `5` to `1`, where `1` hides `5`. The shadow is the pentagon `5 2 3 4 0`. If the solid is not locally Rupert, then the heights in this view have two peaks (`TwoPeaksAtAnEdge`). The pentagon `5 2 3 4 0` with `54` in front of `20` gives three more inequalities (`PentagonalOutlineInequalities`): `5` is not above `2` or `0`, and `3` is not above `2`. In the view next to `-w` the direction from `5` to `1` rises, and the height is symmetric, so this gives one more. With the three equations, this excludes each of the four cases.

An example is given by the points `(4, 4, 2)`, `(2, -2, 6)`, `(3, -4, 3)`, `(0, 0, 0)`, `(0, 6, 0)`, `(6, 0, 0)`, `(0, 0, 6)`, with `a = 2`, `b = 4 / 3`, `m = 1`, `i = d = 1 / 3`, `f = 1`, `J = c = 2 / 3`, `k = 1 / 3`, `h = 1 / 6`. There `BipyramidWithViewBehindVertexLocally` can't be used, with any names of the vertices. -/
def BipyPentagonShadowAlongApexEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k h : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    -- the coordinates of `5`, `0` and `1`
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i ≤ J → J < 1 → k ≤ J * m →
    -- `045` is hidden from `3` to `2`, and `046` is visible along the edge `15`
    ⟪U 4, x 2 - x 3⟫ < 0 → 0 < ⟪V 4, x 1 - x 5⟫ →
    -- `015` is not visible in one of two views
    ⟪U 0, b • (x 4 - x 3) - (x 5 - x 3)⟫ ≤ 0 ∨ ⟪U 0, b • (x 4 - x 3) - m • (x 6 - x 3)⟫ ≤ 0 →
    -- the view in the plane of `345`
    0 < h → h ≤ 1 →
    b • (x 4 - x 3) - h • (x 5 - x 3) ∈ closure {u | 0 < ⟪U 0, u⟫ ∧ ⟪U 1, u⟫ < 0 ∧ 0 < ⟪U 3, u⟫ ∧ 0 < ⟪V 0, u⟫ ∧ ⟪V 1, u⟫ < 0 ∧ ⟪V 2, u⟫ < 0} →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **A bipyramid with a pentagon shadow along an apex edge, by signs.** The coordinates and the first four conditions are as in `BipyPentagonShadowAlongApexEdgeLocally`. No view in the plane of `345` is needed. Instead:
* `015` is visible in the view from `3` to `4`.
* `015` is not hidden in the view `b • (x 4 - x 3) - (1 + m - a) • (x 5 - x 3)`.

Then the image of the solid under every linear bijection is locally Rupert.

Why: If `a < m`, then the angle of the pentagon at `2` is less than 180 degrees, and `236` and `015` are visible in the view from `2` to `6` (`BipyramidApexEdgeAtNarrowVertexLocally`). Otherwise the view of `BipyPentagonShadowAlongApexEdgeLocally` exists: Let `t` be the ratio of the values of the normal of `015` at `x 4 - x 3` and `x 5 - x 3`, and take `h = min 1 (b * t)`. The signs of the faces in this view follow from the hypotheses.

An example is given by the points `(1, 1, 2)`, `(1, -2, 3)`, `(1, -3, 2)`, `(0, 0, 0)`, `(0, 3, 0)`, `(3, 0, 0)`, `(0, 0, 3)`, with `a = b = 3`, `m = 2`, `i = J = c = 1 / 3`, `d = k = 2 / 3`, `f = 1`. Here `J + c < 1`, and `BipyramidWithViewBehindVertexLocally` can't be used, with any names of the vertices. -/
def BipyPentagonAlongApexEdgeSignsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    -- the coordinates of `5`, `0` and `1`
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i ≤ J → J < 1 → k ≤ J * m →
    -- `045` is hidden from `3` to `2`, `046` is visible along the edge `15`, and `015` is visible from `3` to `4`
    ⟪U 4, x 2 - x 3⟫ < 0 → 0 < ⟪V 4, x 1 - x 5⟫ → 0 < ⟪U 0, x 4 - x 3⟫ →
    -- `015` is not visible in one of two views
    ⟪U 0, b • (x 4 - x 3) - (x 5 - x 3)⟫ ≤ 0 ∨ ⟪U 0, b • (x 4 - x 3) - m • (x 6 - x 3)⟫ ≤ 0 →
    -- `015` is not hidden in this view
    0 ≤ ⟪U 0, b • (x 4 - x 3) - (1 + m - a) • (x 5 - x 3)⟫ →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end PentagonAlongAnApexEdge

section TwoOutlinesAtAnApexEdge

/-! ## A bipyramid with an outline next to an apex edge -/

open scoped RealInnerProductSpace

/-- **A bipyramid with an outline next to the apex edge `35`, and a quadrilateral.** The pentagon is `0 1 2 3 4` and the apexes are `5` and `6`.
All coordinates are for the origin `3` and the three edges from `3` to `5`, `4` and `6`: The numbers `a`, `b`, `m` are coordinates of `5`, then `J`, `c`, `k` of `0`, and `i`, `d`, `f` of `1`, as in the first
three equations. The three edges are not in a plane. Suppose that:
* `1 < a` and `m < b`. The numbers `J`, `c`, `d`, `k`, `m` are positive.
* `c + k < 1`, `d < b * i` and `d * m < b * f`.
* The last three inequalities. They say that in the view `w = m • (x 6 - x 3) - b • (x 4 - x 3)` the point `6` is not outside the side `05` of the quadrilateral `5 3 6 0`
  (equality is allowed), and that `1` is strictly inside its sides `05` and `60`.

Then the image of the solid under every linear bijection is locally Rupert. So this is true for every choice of the lengths and angles. No faces are assumed. An example with the ten faces of a bipyramid is
`a = 27 / 10`, `b = 7 / 2`, `m = 7 / 5`, `i = 16 / 25`, `d = 13 / 10`, `f = 41 / 50`, `J = 22 / 25`, `c = 33 / 100`, `k = 1 / 25`.

Why: Look next to the view along the edge from `3` to `5`. The outline there is the pentagon `1 2 3 4 6` or the quadrilateral `2 3 4 6`, according to the side from which the face `126` is seen. Next to `w`
the outline is the quadrilateral `5 3 6 0`. The turns of the two outlines are opposite, so `TwoOutlinesWithOppositeTurnsLocally` applies. -/
def BipyramidOutlineNextToApexEdge35Locally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (a b m i d f J c k : ℝ),
    -- the coordinates of `5`, `0` and `1`
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 →
    -- the shape
    1 < a → 0 < J → 0 < c → 0 < d → 0 < k → 0 < m → m < b → c + k < 1 → d < b * i → d * m < b * f →
    -- the view `w`
    b * (1 - J - k) ≤ c * m → (1 - J) * (b * f - d * m) < (1 - i) * (b * k + c * m) →
    i * (b - b * k - c * m) < J * (b - b * f + d * m) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **A bipyramid with a pentagon next to the apex edge `51`, and a quadrilateral.** The coordinates are as in `BipyramidOutlineNextToApexEdge35Locally`. Suppose that:
* `J < 1 < J + c`. The numbers `J`, `d`, `i`, `k`, `m` are positive.
* `d < b * i`, `d * m < b * f` and `i + f < 1 + d`.
* `(1 - i) * (1 - c - k) < J * (f - d)` and `c * (1 - f - i) < d * (J + k - 1)`.
* The last two inequalities of the statement. They say that in the view `w = k • (x 6 - x 3) - (1 - J - c) • (x 4 - x 3)` the point `2` is not outside the sides `51` and `16` of the
  quadrilateral `4 5 1 6`. Equalities are allowed.

Then the image of the solid under every linear bijection is locally Rupert. So this is true for every choice of the lengths and angles. No faces are assumed. An example with the ten faces of a bipyramid is
`a = 62037 / 10000`, `b = 18017 / 10000`, `m = 881 / 10000`, `i = 1941 / 10000`, `d = 1461 / 5000`, `f = 8073 / 10000`, `J = 87 / 400`, `c = 1011 / 1000`, `k = 3889 / 5000`.

Why: Next to the view along the edge from `5` to `1` the outline is the pentagon `5 2 3 4 0`. Next to `w` it is the quadrilateral `4 5 1 6`. The turns of the two outlines are opposite, so
`TwoOutlinesWithOppositeTurnsLocally` applies. -/
def BipyramidOutlineNextToApexEdge51Locally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (a b m i d f J c k : ℝ),
    -- the coordinates of `5`, `0` and `1`
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 →
    -- the shape
    0 < J → J < 1 → 1 < J + c → 0 < d → 0 < k → 0 < m → 0 < i → d < b * i → d * m < b * f → i + f < 1 + d →
    (1 - i) * (1 - c - k) < J * (f - d) → c * (1 - f - i) < d * (J + k - 1) →
    -- the view `w`
    k * (b * (1 - i) - d * (a - 1)) ≤ (J + c - 1) * (f * (a - 1) - m * (1 - i)) →
    k * (b * i - d) ≤ (J + c - 1) * (a * i + f - i * m - 1) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end TwoOutlinesAtAnApexEdge

section TreeAtAnApexEdge

/-! ## A bipyramid with a strict outline `A P D Q` -/

open scoped RealInnerProductSpace

/-- **The ten faces of a bipyramid, with signs of determinants.** The ring is `0 1 2 3 4` and the apexes are `5` and `6`. For each side of the ring, all other points are on the same side of the plane
through this side and `5` (the number `σ` times the determinant is positive), and on the same side of the plane through this side and `6` (it is negative). -/
def HasBipyramidFaces (x : Fin 7 → ℝ³) (σ : ℝ) : Prop :=
  ∀ (i : Fin 5) (j : Fin 7), j ≠ (![0, 1, 2, 3, 4] : Fin 5 → Fin 7) i → j ≠ (![0, 1, 2, 3, 4] : Fin 5 → Fin 7) (i + 1) →
    let y := x ((![0, 1, 2, 3, 4] : Fin 5 → Fin 7) i)
    let z := x ((![0, 1, 2, 3, 4] : Fin 5 → Fin 7) (i + 1))
    (j ≠ 5 → 0 < σ * det3 (z - y) (x 5 - y) (x j - y)) ∧ (j ≠ 6 → σ * det3 (z - y) (x 6 - y) (x j - y) < 0)

/-- **A quadrilateral at the side `34` of the ring.** All coordinates are for the origin `3` and the three edges from `3` to `5`, `4` and `6`: The numbers `a`, `m` are coordinates of `5`, then `J`, `k` of `0`,
and `i`, `d`, `f` of `1` (`b` is the second coordinate of `5`). The three edges are not in a plane. Suppose that `a`, `m`, `J`, `k`, `i`, `d` are positive, `i < 1`, `1 - i + d ≤ f`, and that the points
`0` and `2` are strictly inside the quadrilateral `3 5 1 6` in the view along the edge `34` (four inequalities). Then the image of the solid under every linear bijection is locally Rupert.
No faces are assumed.

Why: The plane of `5`, `1` and `6` meets the edge `34`. So `EdgeThroughPlaneItsShadowByDeterminants` applies. -/
def BipyramidQuadrilateralAtRingEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (a b m i d f J c k : ℝ),
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 →
    0 < a → 0 < m → 0 < J → 0 < k → 0 < i → i < 1 → 0 < d → 1 - i + d ≤ f →
    (1 - i) * k < f * (1 - J) → (1 - f) * J < i * (1 - k) → (1 - i) * m < f * (a - 1) → 1 - f < i * (a - m) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **A bipyramid with the pentagon as an outline, and the quadrilateral `5 1 4 6`.** The coordinates are as in `BipyramidQuadrilateralAtRingEdgeLocally`, with `c` the second coordinate of `0`.
Suppose that the solid has the faces of a bipyramid and that:
* `a`, `b`, `i`, `d`, `f`, `J`, `c`, `k` are positive, `i < 1` and `J < 1`.
* `j k ≤ (1 - J) f`, where `j = 1 - i`, and `s₁ < s₀` for the numbers `s₁`, `s₀` of the next theorem.
* `b j ≤ d (a - 1)`, `1 < a i + f - i m`, `j (1 - c - k) < J (f - d)` and `f < j + d`.
* `(J + c - 1) (a i + f - i m - 1) ≤ k (b i - d)`.

Then the image of the solid under every linear bijection is locally Rupert.

Why: Next to the view `x 1 - x 5` the outline is the ring `0 1 2 3 4`. Next to the view `(b i - d) (x 4 - x 3) + (a i + f - i m - 1) (x 6 - x 3)` it is the quadrilateral `4 5 1 6`, with the opposite turns. -/
def BipyramidWithRingAndQuadrilateralLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (σ a b m i d f J c k : ℝ),
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 →
    HasBipyramidFaces x σ →
    0 < a → 0 < b → 0 < i → 0 < d → 0 < f → 0 < J → 0 < c → 0 < k → i < 1 → J < 1 →
    (1 - i) * k ≤ (1 - J) * f →
    ((1 - J) * f - (1 - i) * k) * (J * d + c * i) < (i * (1 - k) - J * (1 - f)) * (c * (1 - i) + d * (1 - J)) →
    b * (1 - i) ≤ d * (a - 1) → 1 < a * i + f - i * m → (1 - i) * (1 - c - k) < J * (f - d) → f < 1 - i + d →
    (J + c - 1) * (a * i + f - i * m - 1) ≤ k * (b * i - d) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **A bipyramid with the pentagon and the quadrilateral `0 5 3 6` as outlines.** The coordinates are as in `BipyramidWithRingAndQuadrilateralLocally`. Put `s₁ = ((1 - J) f - j k) / (c j + d (1 - J))` and
`s₀ = (i (1 - k) - J (1 - f)) / (J d + c i)`, `H = ((1 - k) d + c (1 - f)) / (J d + c i)`, where `j = 1 - i`. Suppose that the solid has the faces of a bipyramid, that the quadrilateral `0 5 3 6` is an outline in some
view, and that:
* `a`, `b`, `m`, `i`, `d`, `f`, `J`, `c`, `k` are positive, `i < J < 1`.
* `0 < s₁ < s₀` and `b s₁ < m` (the three inequalities after multiplication with the denominators).
* `1 - b + m F < 0` and `I - b + m < 0`, where `F = (1 - J - c) / k` and `I = (1 - c - k) / J`, `b s₀ ≤ H + m` and `m - b s₁ < a - 1`.
* `b j ≤ d (a - 1)`, `J m ≤ k` and `f - d ≤ j I`.

Then the image of the solid under every linear bijection is locally Rupert.

Why: Next to a view the outline is the ring, and next to a second view it is the quadrilateral, with the opposite turns. -/
def BipyWithRingAndOutlineAtTwoApexesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (σ a b m i d f J c k : ℝ) (v : ℝ³),
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 →
    HasBipyramidFaces x σ →
    HasOutline x v ![0, 5, 3, 6] →
    0 < a → 0 < b → 0 < m → 0 < i → 0 < d → 0 < f → 0 < J → 0 < c → 0 < k → i < J → J < 1 →
    (1 - i) * k < (1 - J) * f →
    ((1 - J) * f - (1 - i) * k) * (J * d + c * i) < (i * (1 - k) - J * (1 - f)) * (c * (1 - i) + d * (1 - J)) →
    b * ((1 - J) * f - (1 - i) * k) < m * (c * (1 - i) + d * (1 - J)) →
    (m - a + 1) * (c * (1 - i) + d * (1 - J)) < b * ((1 - J) * f - (1 - i) * k) →
    (1 - b) * k + m * (1 - J - c) < 0 → 1 - c - k + J * (m - b) < 0 →
    b * (i * (1 - k) - J * (1 - f)) ≤ (1 - k) * d + c * (1 - f) + m * (J * d + c * i) →
    b * (1 - i) ≤ d * (a - 1) → J * m ≤ k → J * (f - d) ≤ (1 - i) * (1 - c - k) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **The tree.** With the label at `3`, alternative A, `K ≤ 0` and `k ≥ J m`: The hypotheses are those of `BipyWithRingAndOutlineAtTwoApexesLocally` without the last one (`f - d ≤ j I`).

Why: If `f - d ≤ j I`, use that theorem. Otherwise, if `j + d ≤ f`, use `BipyramidQuadrilateralAtRingEdgeLocally`. Otherwise use `BipyramidWithRingAndQuadrilateralLocally` or
`BipyramidOutlineNextToApexEdge51Locally`, according to the sign of `(J + c - 1) (a i + f - i m - 1) - k (b i - d)`. -/
def BipyramidShortFourthCoordinateLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (σ a b m i d f J c k : ℝ) (v : ℝ³),
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 →
    HasBipyramidFaces x σ →
    HasOutline x v ![0, 5, 3, 6] →
    0 < a → 0 < b → 0 < m → 0 < i → 0 < d → 0 < f → 0 < J → 0 < c → 0 < k → i < J → J < 1 →
    (1 - i) * k < (1 - J) * f →
    ((1 - J) * f - (1 - i) * k) * (J * d + c * i) < (i * (1 - k) - J * (1 - f)) * (c * (1 - i) + d * (1 - J)) →
    b * ((1 - J) * f - (1 - i) * k) < m * (c * (1 - i) + d * (1 - J)) →
    (m - a + 1) * (c * (1 - i) + d * (1 - J)) < b * ((1 - J) * f - (1 - i) * k) →
    (1 - b) * k + m * (1 - J - c) < 0 → 1 - c - k + J * (m - b) < 0 →
    b * (i * (1 - k) - J * (1 - f)) ≤ (1 - k) * d + c * (1 - f) + m * (J * d + c * i) →
    b * (1 - i) ≤ d * (a - 1) → J * m ≤ k →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end TreeAtAnApexEdge

section StoppedWall

/-! ## A bipyramid over a pentagon with a stopped wall -/

open scoped RealInnerProductSpace

/-- **Two rows of the ring from the views near the apices.** Vertices `x 0 … x 6`, faces `x i x (i+1) x 5` with outer normals `U i` and `x i x (i+1) x 6` with outer normals `V i` (indices of the ring `0 1 2 3 4` mod 5).
`p`, `e`, `g` are the vectors from `x 3` to `x 5`, `x 4`, `x 6`, and `p = a (x 2 - x 3) + b e - m g`, `x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`.
Suppose `k > J m`, the label `(1 - J) f > (1 - i) k`, `J + c ≥ 1`, `b ≥ 1` and `J (f - d) > (1 - i) (1 - c - k)`. If the image of the solid under a linear bijection `A` is not locally Rupert, then in every view `A w`
where no face at `5` is visible and no face at `6` is hidden (weakly), `3` is at least as high as `2` and `1` is at least as high as `0`.

Why: In the closed cone of these views the outline is the ring, and the rows of `PentagonalOutlineInequalities` apply. The view from `5` to `1` lies in the cone. -/
def BipyramidRingRowsFromTheApices : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    0 < (1 - J) * f - (1 - i) * k → J * m < k → 1 ≤ J + c → 1 ≤ b → (1 - i) * (1 - c - k) < J * (f - d) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, ¬ IsLocallyRupert (Finset.univ.image fun j => A (x j)) →
    ∀ w : ℝ³, (∀ n, ⟪U n, w⟫ ≤ 0) → (∀ n, 0 ≤ ⟪V n, w⟫) → 0 ≤ ⟪A w, A (x 3 - x 2)⟫ ∧ 0 ≤ ⟪A w, A (x 1 - x 0)⟫

/-- **The stopped wall.** Solid and letters as in `BipyramidRingRowsFromTheApices`. The numbers `H`, `s0` of the face `x 0 x 1 x 6` and `s1` of the face `x 0 x 1 x 5` are given by three equations. Suppose
`(1 - J) f > (1 - i) k`, `b s1 < m`, `1 - f - i (a - m) < (i b - d) s1`, `b ≥ 1`, `J + c ≥ 1`, `b (1 - i) > d (a - 1)` and `b s0 < H + m`. Let the image under `A` be not locally Rupert, let `x 2` be lower
than `x 6` along the edge from `x 3` to `x 6`, and let `φ` be such that the view `w φ = b e - p + φ g` is perpendicular to this edge. Then, in the view `w r` with `r = min φ (H - b s0)`, the vertex `x 0` is at
least as high as `x 6`.

Why: On the way from the foot `φ` to the wall of the face `x 0 x 1 x 6`, one of five outlines has two peaks or obeys a row of `PentagonalOutlineInequalities`. -/
def BipyramidStoppedWallRow : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k →
    0 < (1 - J) * f - (1 - i) * k → b * s1 < m → 1 - f - i * (a - m) < (i * b - d) * s1 → 1 ≤ b → 1 ≤ J + c → 0 < b * (1 - i) - d * (a - 1) → b * s0 < H + m →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, ¬ IsLocallyRupert (Finset.univ.image fun j => A (x j)) →
    ⟪A (x 2 - x 3), A (x 6 - x 3)⟫ < ⟪A (x 6 - x 3), A (x 6 - x 3)⟫ →
    let w := fun r : ℝ => b • (x 4 - x 3) - (x 5 - x 3) + r • (x 6 - x 3)
    ∀ φ : ℝ, ⟪A (w φ), A (x 6 - x 3)⟫ = 0 → 0 ≤ ⟪A (w (min φ (H - b * s0))), A (x 0 - x 6)⟫

/-- **A bipyramid with a stopped wall is locally Rupert.** Hypotheses of `BipyramidStoppedWallRow`, and `k > J m`, `J (f - d) > (1 - i) (1 - c - k)`, `J (b - m) > 1 - c - k`,
`b (J + c + k - 1) < c (a - 1 + b - m)`, `b + J + c > 2` (not both `b = 1` and `J + c = 1`), and the inequality: for all `X`, `Z`, `S` with `b S = m + X - a Z`, `0 ≤ X ≤ Z < 1`, `0 < Z`, `s1 ≤ S ≤ s0`, `a Z - X < a - 1`,
`(b J + c) a Z Y > max (c (1 - i) - d J) 0 a² Z (1 - Z) + (1 - i + d / b) b δ (1 - J X - c S - k)`, where `Y = f - (d / b) m + (d / b) (a Z - X) - (1 - i) X` and `δ = max 0 (a Z - m - (H - b s0))`.
Then every image of the solid under a linear bijection is locally Rupert.

Why: In the view along the side `x 0 x 1` two rows hold, which give `z < 1`, the height `D0` of `x 2` and `a z - x < a - 1`. The row at the view from `x 5` to `x 1` and the stopped wall together contradict the inequality. -/
def BipyramidWithAStoppedWallLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k →
    0 < (1 - J) * f - (1 - i) * k → b * s1 < m → 1 - f - i * (a - m) < (i * b - d) * s1 → 1 ≤ b → 1 ≤ J + c → 0 < b * (1 - i) - d * (a - 1) → b * s0 < H + m → 2 < b + J + c →
    J * m < k → (1 - i) * (1 - c - k) < J * (f - d) → 1 - c - k + J * m < J * b → b * (J + c + k - 1) < c * (a - 1 + b - m) →
    (∀ X Z S : ℝ, b * S = m + X - a * Z → 0 ≤ X → X ≤ Z → Z < 1 → 0 < Z → s1 ≤ S → S ≤ s0 → a * Z - X < a - 1 →
      max (c * (1 - i) - d * J) 0 * (a ^ 2 * Z * (1 - Z)) + (1 - i + d / b) * b * max 0 (a * Z - m - (H - b * s0)) * (1 - J * X - c * S - k) <
        (b * J + c) * (a * Z * (f - d / b * m + d / b * (a * Z - X) - (1 - i) * X))) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **A bipyramid with a stopped wall and a good shape is locally Rupert.** Solid, letters and hypotheses as in
`BipyramidWithAStoppedWallLocally`, but the inequality for all `X`, `Z`, `S` is replaced by inequalities for the shape.
Let `R` be given by `(1 - i) R = f - d s1`, let `S = H + m - b s0` and `n = m - b s1`, and let `h0 = max 0 (m - b s0)`.
If `c (1 - i) ≥ d J`, suppose that `K b max (a h) (S (a - 1)) < (b (1 - i) + d) S ((a - 1) (b (1 - k) - c m) + (c (a - 1) - b J) h)`
for `h = h0` and `h = n`, where `K = (c (1 - i) - d J) (a - R - m + b s1) - (R - 1) (b (1 - i) + d)`.
If `c (1 - i) < d J`, suppose that
`J max 0 (a - S) (R - H + b (s0 - s1)) (a - 1) (b (1 - i) + d) < a (b J + c) (1 - i) ((a - 1) R - m + b s1)`.
Then every image of the solid under a linear bijection is locally Rupert.

Why: Put `x = X`, `t = a Z`, `h = t - x`. The difference of the two sides of the inequality for `X`, `Z`, `S` is smallest where `x` is as
large as possible, `x = h / (a - 1)`. On this boundary it is concave in `h` or monotone, so the two ends `h0`, `n` are enough. For
`c (1 - i) < d J` each side is estimated separately. -/
def BipyramidStoppedWallOfGoodShapeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 R : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k →
    0 < (1 - J) * f - (1 - i) * k → b * s1 < m → 1 - f - i * (a - m) < (i * b - d) * s1 → 1 ≤ b → 1 ≤ J + c → 0 < b * (1 - i) - d * (a - 1) → b * s0 < H + m → 2 < b + J + c →
    J * m < k → (1 - i) * (1 - c - k) < J * (f - d) → 1 - c - k + J * m < J * b → b * (J + c + k - 1) < c * (a - 1 + b - m) →
    (1 - i) * R = f - d * s1 →
    (d * J ≤ c * (1 - i) → ∀ h : ℝ, h = max 0 (m - b * s0) ∨ h = m - b * s1 →
      ((c * (1 - i) - d * J) * (a - R - m + b * s1) - (R - 1) * (b * (1 - i) + d)) * b * max (a * h) ((H + m - b * s0) * (a - 1)) <
        (b * (1 - i) + d) * (H + m - b * s0) * ((a - 1) * (b * (1 - k) - c * m) + (c * (a - 1) - b * J) * h)) →
    (c * (1 - i) < d * J →
      J * max 0 (a - (H + m - b * s0)) * (R - H + b * (s0 - s1)) * ((a - 1) * (b * (1 - i) + d)) <
        a * (b * J + c) * ((1 - i) * ((a - 1) * R - m + b * s1))) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **A bipyramid with a sweep through a face is locally Rupert.** The pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V`
are the outer normals of the faces at `5` and at `6`. The nine letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis
`p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`, `x 0 - x 3 = J p + c e + k g`,
`x 1 - x 3 = i p - d e + f g`. The numbers `s1` and `R` belong to the face `015`: its normal has the values `R`, `s1`, `1` on `p`, `e`, `g`
(up to a factor).

The main inequality is `(1 + ρ) (1 + ρ w) α Δ ≤ (s - ρ v) (1 - ρ α) w W`, together with `ρ α < 1`. All its terms are formed from the
letters, so no length or angle is involved and the conclusion holds for all linear images at once. It says that two comparisons of
heights, at the two ends of the plane in which the face `046` is seen from the side, do not fit together with the rows of the outline
`1 5 3 6`. With the other hypotheses it forces `c > 1`.

Why: Suppose that the solid is not locally Rupert. Consider the views `d2 - λ d1` with `d1 = R g - p`, `d2 = b (e - s1 g)`. At `λ = 0` the
outline is `1 5 3 6`. This gives three rows, one of them strict because the outline persists for small `λ < 0`. The view goes on until
the face `046` is seen from the side, at `λ = α`. On the way it may pass the face `235`: Then the outline changes from the quadrilateral
`0 5 3 4` to the pentagon `5 0 4 3 2`, but both give the same comparison, `4` is at least as high as `0`. Together with the outline
`0 5 2 6` at another view in the plane of `046`, and with the row of the view along `15`, this gives a positive combination that is
zero. -/
def BipyramidWithSweepThroughFaceLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) →
    IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) →
    IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < d → i < J → J < 1 →
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 < s1 → b * s1 < m → 1 ≤ b → 1 ≤ J + c → J * m < k → d * (a - 1) < b * (1 - i) →
    (1 - i) * R = f - d * s1 → b * (1 - J) * (R - 1) < c * (a - 1 - (m - b * s1)) →
    let ρ := d / (b * (1 - i))
    let v := J * b / c
    let w := (1 - J) * b / c
    let α := b * (1 - s1) / (R - (1 - c - k) / J)
    let s := 1 - 1 / c
    let W := b - m - (1 - c - k) / J
    let Δ := w * R - v * (m - b * s1) - (v + w) * s1
    ρ * α < 1 → (1 + ρ) * (1 + ρ * w) * α * Δ ≤ (s - ρ * v) * (1 - ρ * α) * w * W →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **A bipyramid with a short edge is locally Rupert.** The pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of
the faces at `5` and at `6`. The nine letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to
`5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`, `x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`. The numbers `s1` and `R` belong to the
face `015`: its normal has the values `R`, `s1`, `1` on `p`, `e`, `g` (up to a factor). One of `m ≤ a`, `b s1 < R` is assumed.

The solid is locally Rupert if it passes one of two tests, which only involve these numbers. The first one is
`(m - b s1) (1 - i + d) ≤ (a - 1) f`. The second one is `d (m - b s1) (1 - i + d) < b² s1 (1 - i)²` together with `b s0 < H + m`, where the normal
of the face `016` has the values `H`, `s0`, `1` on `p`, `e`, `g`. No length or angle is involved, so the conclusion holds for all linear images at once.

Why: Suppose that the solid is not locally Rupert. Let `x g` be the projection of `p` on `g`. Heights along the edge `36` give `(a - 1) x ≤ m - b s1`.
Views next to the edge `34` show that `e` is not longer than its projection on `p`: otherwise the view along `e` is unimodal. With two rows of the
outline `1 5 3 6` this gives `x (1 - i + d) > f`. That contradicts the first test. For the second test add the row of the view from `5` to `1` and the
angle of the outline at `2`. -/
def BipyramidWithShortEdgeTestLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) →
    IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) →
    IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < d → i < J → J < 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 < s1 → b * s1 < m → 1 < b → 1 ≤ J + c → J * m < k →
    d * (a - 1) < b * (1 - i) → (1 - i) * R = f - d * s1 → b * (J + c + k - 1) < c * (a - 1 + b - m) → (1 - i) * (1 - c - k) < J * (f - d) →
    m ≤ a ∨ b * s1 < R →
    (m - b * s1) * (1 - i + d) ≤ (a - 1) * f ∨
      (d * (m - b * s1) * (1 - i + d) < b ^ 2 * s1 * (1 - i) ^ 2 ∧ ∃ H s0 : ℝ, J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧ b * s0 < H + m) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **A sharper short edge test for a bipyramid over a pentagon.** The pentagon is `x 0 … x 4`, the apices are `x 5` and `x 6`, and `U`, `V` are outer
normals of the ten faces. `p`, `e`, `g` are the vectors from `x 3` to `x 5`, `x 4`, `x 6`, and `C = (p - b e + m g) / a` is the vector from `x 3` to
`x 2`. The numbers `J`, `c`, `k`, `i`, `d`, `f` are the coefficients of the vectors from `x 3` to `x 0` and `x 1`, and `s1`, `R` are two numbers of the
face `x 0 x 1 x 5`. In the view along `C` the faces `x 0 x 4 x 6` and `x 0 x 4 x 5` are either both hidden (then `x 0 x 1 x 6` must not be hidden) or
both not hidden. If `d (m - b s1) < b² s1 (1 - i)`, then every linear image of the solid is locally Rupert.

Why: Suppose it is not. The view along the edge `36` orders the heights of `x 2`, `x 4`, `x 5` along this edge. In the view along `C` the signs give one
row for `⟪C, C⟫`. Two more rows come from the outline `1 5 3 6` next to the view `e - (h / b) p` with `h = min 1 (b s1 / R)`. Together with
`⟪p', p'⟫ ≥ 0`, where `p'` is the part of `p` perpendicular to `g`, these rows give `h R ≤ (d / (b (1 - i))) (m - b s1)`, and the test says the
opposite. -/
def BipyramidWithSharperShortEdgeTestLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) →
    IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) →
    IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 < s1 → b * s1 < m →
    d * (a - 1) < b * (1 - i) → (1 - i) * R = f - d * s1 → b * (1 - J) * (R - 1) < c * (a - 1 - (m - b * s1)) →
    (k * (1 - b) + m * (1 - J - c) < 0 ∧ 1 - c - k < J * (b - m) ∧
        ∃ H s0 : ℝ, J * H + c * s0 + k = 1 ∧ i * H - d * s0 + f = 1 ∧ b * s0 ≤ H + m) ∨
      (0 ≤ k * (1 - b) + m * (1 - J - c) ∧ J * (b - m) ≤ 1 - c - k) →
    d * (m - b * s1) < b ^ 2 * s1 * (1 - i) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **One label and one inequality.** A bipyramid over a pentagon: the pentagon is `0 1 2 3 4` and the apices are `5` and `6`, with the ten faces and the outward normals `U`, `V`. Write `p`, `e`, `g` for the
vectors from `3` to `5`, `4`, `6`. Nine numbers describe the solid: `p = a (x 2 - x 3) + b e - m g`, `x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`. The face `015` contains the direction
`s1 g - e`. Under the sign conditions below and one more inequality between the numbers, every linear image of the solid is locally Rupert. Neither `1 < b` nor `1 ≤ J + c` is assumed.

Why: Otherwise, with `g` of length `1`, the shadows along the edges of `HeightsInTheViewsInAFacePlane` give `(a - 1) (p·g) ≤ m - b (e·g)`, `s1 ≤ e·g` and `e·p ≤ (e·g) (p·g)`. The quadrilateral `1 5 3 6`
is a shadow in the views `e - r g` down to the value `r = t` where the face `125` is seen from the side, and the pentagon `1 2 5 4 6` is a shadow near the view `e`. They give two rows whose sum contradicts
the heights if the inequality holds. -/
def BipyramidOneLabelAndShapeBoundLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 < s1 → b * s1 < m →
    d * (a - 1) < b * (1 - i) →
    (a - 1) * f ≤ (1 - i) * m →
    i * (m - a + 1) ≤ f - 1 + i → i * (m - a + 1) < f - 1 + i ∨ 1 < f →
    d + 1 < i + f → m < a - 1 + b →
    (a + b - 1) * (1 - f) ≤ m * (i - d) →
    ((1 - i) * m - (a - 1) * f) * ((a - 1) * (f - d * s1) - (1 - i) * (m - b * s1)) < s1 * ((a - 1) - (m - b * s1)) * (b * (1 - i) - d * (a - 1)) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **One label and room for two quadrilateral outlines with a common diagonal.** A bipyramid over a pentagon: the pentagon is
`0 1 2 3 4` and the apices are `5` and `6`, with the ten faces and the outward normals `U`, `V`. Write `p`, `e`, `g` for the
vectors from `3` to `5`, `4`, `6`. Nine numbers describe the solid: `p = a (x 2 - x 3) + b e - m g`, `x 0 - x 3 = J p + c e + k g`,
`x 1 - x 3 = i p - d e + f g`. The face `015` contains the direction `s1 g - e`, and the face `126` does not separate this view
from the inner side: `1 - f - i (a - m) < (i b - d) s1`. Let `d T = f - 1 + i`, `k F = 1 - J - c` and `J I = 1 - c - k`. Suppose that
a number `lam` satisfies the five inequalities `1 < b lam`, `1 - F T < (1 - F) lam`, `b lam < b T - m`, `(1 - I) lam < T - 1` and
`d lam < i`. Then every linear image of the solid is locally Rupert. No sign of `d (a - 1) - b (1 - i)` is assumed, and no metric
condition is used.

An example is given by the points `(12, 16, 48)`, `(9, -12, 64)`, `(24, -108, 72)`, `(0, 0, 0)`, `(0, 48, 0)`, `(48, 0, 0)`,
`(0, 0, 48)` with the numbers `0` to `6`. Here `a = 2`, `b = 9/2`, `m = 3`, `i = 3/16`, `d = 1/4`, `f = 4/3`, `J = 1/4`, `c = 1/3`,
`k = 1`, `s1 = 9/22`, and one can take `lam = 1/3`.

Why: There is a view near `e - r g`, for a suitable `r`, with the outline `1 5 3 6`, and the view `lam p - e + (T - lam) g` has the
outline `2 5 4 6`. The two quadrilaterals have the common diagonal `56`, and the other vertices are on the sides of this diagonal
as in `TwoQuadrilateralsCommonDiagonalLocally`. -/
def BipyramidRoomForTwoQuadrilateralsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 T F I lam : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 < s1 → b * s1 < m →
    a - 1 < m → 1 - f - i * (a - m) < (i * b - d) * s1 →
    d * T = f - 1 + i → k * F = 1 - J - c → J * I = 1 - c - k →
    1 < b * lam → 1 - F * T < (1 - F) * lam → b * lam < b * T - m → (1 - I) * lam < T - 1 → d * lam < i →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

open scoped RealInnerProductSpace in
/-- **One label and two quadrilateral outlines with the diagonal of the apices in front.** A bipyramid over a pentagon: the pentagon
is `0 1 2 3 4` and the apices are `5` and `6`, with the ten faces and the outward normals `U`, `V`. Write `p`, `e`, `g` for the
vectors from `3` to `5`, `4`, `6`. Nine numbers describe the solid: `p = a (x 2 - x 3) + b e - m g`, `x 0 - x 3 = J p + c e + k g`,
`x 1 - x 3 = i p - d e + f g`. The face `016` has the value `H` on `p` and contains the direction `s0 g - e`, the face `015` contains
the direction `s1 g - e`, and the face `126` does not separate this view from the inner side. Let `k F = 1 - J - c`,
`J I = 1 - c - k`, `G (b f - d m) = b (1 - i) - d (a - 1)` and `N (i b - d) = b (1 - f) + d (m - a)`. Assume the four inequalities
`(1 - b) k + m (1 - J - c) < 0`, `1 - c - k + J (m - b) < 0`, `b s0 ≤ H + m` and `b (J + c + k - 1) < c (a - 1 + b - m)`, and that a
number `s` satisfies `1 + s F ≤ 0`, `I + s ≤ 0`, `0 ≤ H + s`, `0 ≤ N + s`, `0 ≤ 1 + s G`. Then every linear image of the solid is
locally Rupert. No sign of `G` is assumed, and no metric condition is used. (The inequalities for `s` imply `0 < s`.)

An example is `J = 44/47`, `c = 97/47`, `k = 1/47`, `i = 37/47`, `d = 63/47`, `f = 13/47`, `a = 393/47`, `b = 2134/47`,
`m = 384/47` with `s = 1/8`.

Why: Put `w = p + s g`, the unit of length such that `3` is the origin, and `n = e - s1 g`. There is a view near `n` with the
outline `1 5 3 6`, in which the diagonal `56` is in front. So `⟪n, p⟫ ≥ 0` and `⟪n, g⟫ ≥ 0`. There are views near `w` with the
outline `0 5 2 6`, again with `56` in front. So `⟪w, x 0⟫ ≤ ⟪w, p⟫` and `⟪w, x 0⟫ ≤ ⟪w, g⟫`. These four inequalities contradict
each other: they give first `⟪w, g⟫ > 0` and then `0 ≤ -(1 - J) (R - 1) ⟪w, g⟫ - c ⟪w, n⟫ < 0`, where `R > 1` is the value of the
face `015` on `p`, relative to `g`. -/
def BipyViewPushedAlongApexDirectionLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 F I G N s : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 →
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 < s1 → b * s1 < m →
    1 - f - i * (a - m) < (i * b - d) * s1 →
    k * F = 1 - J - c → J * I = 1 - c - k → G * (b * f - d * m) = b * (1 - i) - d * (a - 1) → N * (i * b - d) = b * (1 - f) + d * (m - a) →
    (1 - b) * k + m * (1 - J - c) < 0 → 1 - c - k + J * (m - b) < 0 → b * s0 ≤ H + m → b * (J + c + k - 1) < c * (a - 1 + b - m) →
    1 + s * F ≤ 0 → I + s ≤ 0 → 0 ≤ H + s → 0 ≤ N + s → 0 ≤ 1 + s * G →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **The same with strict inequalities for `s`.** If `1 + s F < 0`, `I + s < 0`, `0 < H + s`, `0 < N + s` and `0 < 1 + s G`, then
of the four inequalities in `BipyViewPushedAlongApexDirectionLocally` only the last one,
`b (J + c + k - 1) < c (a - 1 + b - m)`, is needed: it says that `56` is in front of `02` in the view `w`.

Why: Now `w` itself has the outline `0 5 2 6`. -/
def BipyramidStrictViewPushedApexwardLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 F I G N s : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 →
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 < s1 → b * s1 < m →
    1 - f - i * (a - m) < (i * b - d) * s1 →
    k * F = 1 - J - c → J * I = 1 - c - k → G * (b * f - d * m) = b * (1 - i) - d * (a - 1) → N * (i * b - d) = b * (1 - f) + d * (m - a) →
    b * (J + c + k - 1) < c * (a - 1 + b - m) →
    1 + s * F < 0 → I + s < 0 → 0 < H + s → 0 < N + s → 0 < 1 + s * G →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

open scoped RealInnerProductSpace in
/-- **The views next to a ring edge and an apex edge.** A bipyramid over a pentagon: the pentagon is `0 1 2 3 4` and the apices are
`5` and `6`, with the ten faces and the outward normals `U`, `V`. Write `p`, `e`, `g` for the vectors from `3` to `5`, `4`, `6`. Nine
numbers describe the solid: `p = a (x 2 - x 3) + b e - m g`, `x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`. The face
`015` contains the direction `s1 g - e` with `0 ≤ s1`. Let `G (b f - d m) = b (1 - i) - d (a - 1)` and
`N (i b - d) = b (1 - f) + d (m - a)`. Assume `m G < a - 1`, `N + m < a` and `f < 1 - i + d`, and that a number `z ≥ 0` satisfies
`(m G + 1 - a) / b + G z ≤ 0`, `(N + m - a) / b + z ≤ 0` and `0 ≤ 1 + z (1 - J - c) / k`. If the solid is not locally Rupert, then in
the view `e + z g` the apices `5` and `6` are at least as high as the ring vertices `1` and `4`.

An example is `J = 8/9`, `c = 10/9`, `k = 2/9`, `i = 7/9`, `d = 6/9`, `f = 5/9`, `a = 251/9`, `b = 249/9`, `m = 205/9` with `z = 1/16`.

Why: The views next to `e + z g` have the outline `1 5 4 6`, in which the diagonal `56` is in front. -/
def BipyApicesAreAboveInViewsAlongRingEdge : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 G N z : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 ≤ s1 →
    G * (b * f - d * m) = b * (1 - i) - d * (a - 1) → N * (i * b - d) = b * (1 - f) + d * (m - a) →
    m * G < a - 1 → N + m < a → f < 1 - i + d →
    0 ≤ z → (m * G + 1 - a) / b + G * z ≤ 0 → (N + m - a) / b + z ≤ 0 → 0 ≤ 1 + (1 - J - c) / k * z →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    0 ≤ ⟪(x 4 - x 3) + z • (x 6 - x 3), x 5 - x 1⟫ ∧ 0 ≤ ⟪(x 4 - x 3) + z • (x 6 - x 3), x 6 - x 1⟫ ∧
      0 ≤ ⟪(x 4 - x 3) + z • (x 6 - x 3), x 5 - x 4⟫ ∧ 0 ≤ ⟪(x 4 - x 3) + z • (x 6 - x 3), x 6 - x 4⟫

open scoped RealInnerProductSpace in
/-- **Two quadrilateral views, one of them in the plane of a face.** A bipyramid over a pentagon with the faces and the nine numbers
of `BipyApicesAreAboveInViewsAlongRingEdge`. The face `016` has the value `H` on `p` and contains the direction `s0 g - e`,
the face `015` contains the direction `s1 g - e` with `0 ≤ s1`. Let `F = (1 - J - c) / k`, `I = (1 - c - k) / J`,
`G (b f - d m) = b (1 - i) - d (a - 1)` and `N (i b - d) = b (1 - f) + d (m - a)`. Assume `m G < a - 1`, `N + m < a`,
`f < 1 - i + d` and `b (J + c + k - 1) < c (a - 1 + b - m)` (the last one says that `56` is in front of `02`). Assume that a number
`t` with `0 < t ≤ 1` and `t < b` satisfies `1 - t + F t m / b < 0`, `I + t (m / b - 1) < 0`, `0 < H + t (m / b - s0)`,
`0 < (b - t) N + t a` and `1 - J ≤ k ≤ 1 + J t m / b`. Then every linear image of the solid is locally Rupert.

An example is `J = 8/9`, `c = 10/9`, `k = 2/9`, `i = 7/9`, `d = 6/9`, `f = 5/9`, `a = 251/9`, `b = 249/9`, `m = 205/9` with `t = 1`.

Why: Let `3` be the origin and `w = p - t e + t (m / b) g`; this view lies in the plane of the face `235`. The views next to it have the
outline `0 5 2 6`, in which `56` is in front, so `⟪w, p - x 0⟫ ≥ 0` and `⟪w, g - x 0⟫ ≥ 0`. A suitable weighted sum of these two is
`δ ⟪w, w⟫ + (δ t - c) ⟪w, e⟫` with `δ = (1 - J - k) / (1 + t m / b) ≤ 0`. It is negative because
`BipyApicesAreAboveInViewsAlongRingEdge` with `z = 0` gives `⟪w, e⟫ > 0`. -/
def BipyramidWithQuadViewInFacePlaneLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 F I G N t : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 →
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 ≤ s1 →
    k * F = 1 - J - c → J * I = 1 - c - k → G * (b * f - d * m) = b * (1 - i) - d * (a - 1) → N * (i * b - d) = b * (1 - f) + d * (m - a) →
    m * G < a - 1 → N + m < a → f < 1 - i + d → b * (J + c + k - 1) < c * (a - 1 + b - m) →
    0 < t → t ≤ 1 → t < b →
    1 - t + F * (t * (m / b)) < 0 → I + t * (m / b - 1) < 0 → 0 < H + t * (m / b - s0) → 0 < (b - t) * N + t * a →
    1 - J ≤ k → k ≤ 1 + J * (t * (m / b)) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

open scoped RealInnerProductSpace in
/-- **A view tilted from a ring edge towards an apex.** A bipyramid over a pentagon with the faces and the nine numbers of
`BipyApicesAreAboveInViewsAlongRingEdge`. The face `016` has the value `H` on `p` and contains the direction `s0 g - e`, the
face `015` contains the direction `s1 g - e` with `0 < s1` and `b s1 < m`. Let `G (b f - d m) = b (1 - i) - d (a - 1)` and
`N (i b - d) = b (1 - f) + d (m - a)`. Assume `m G < a - 1`, `N + m < a`, `f < 1 - i + d` and `0 < b (1 - i) - d (a - 1)`, and that
a number `z ≥ 0` satisfies `(m G + 1 - a) / b + G z ≤ 0`, `(N + m - a) / b + z ≤ 0`, `0 ≤ 1 + z (1 - J - c) / k` and
`((1 - i + d) s0 + z (1 - i)) (m - b s1) + z d s1 (a - 1) < f (s1 + z) (a - 1)`. Then every linear image of the solid is locally
Rupert.

An example is `J = 50/112`, `c = 95/112`, `k = 60/112`, `i = 38/112`, `d = 18/112`, `f = 75/112`, `a = 204/112`, `b = 112/112`,
`m = 79/112` with `z = 1/16`.

Why: Let `3` be the origin. `BipyApicesAreAboveInViewsAlongRingEdge` gives `⟪e, e⟫ ≤ ⟪e, p⟫` (from the view `e`) and
`⟪e + z g, p - x 1⟫ ≥ 0`. With the bounds on the heights along the edge `36` (`ApexEdgeHeights.heights`) these contradict the last
inequality. -/
def BipyramidViewTiltedFromRingEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 G N z : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 →
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 < s1 → b * s1 < m →
    G * (b * f - d * m) = b * (1 - i) - d * (a - 1) → N * (i * b - d) = b * (1 - f) + d * (m - a) →
    m * G < a - 1 → N + m < a → f < 1 - i + d → 0 < b * (1 - i) - d * (a - 1) →
    0 ≤ z → (m * G + 1 - a) / b + G * z ≤ 0 → (N + m - a) / b + z ≤ 0 → 0 ≤ 1 + (1 - J - c) / k * z →
    ((1 - i + d) * s0 + z * (1 - i)) * (m - b * s1) + z * d * s1 * (a - 1) < f * (s1 + z) * (a - 1) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

end StoppedWall

open scoped RealInnerProductSpace in
/-- **Three slides along an edge of the base.** Seven points: the tip `x 6`, `x 0`, `x 1`, `x 2`, and `x (3 + o) - x 6 = ∑ l, q o l • (x l - x 6)`,
with `x 0 - x 6`, `x 1 - x 6`, `x 2 - x 6` independent. No faces are assumed. (This is the form of the solids with ten faces in
`NoAcuteAngleAtTipOfNotLocally`.)
For distinct `i`, `j`, `k` let `P = x i - x 6`, `Q = x j - x 6`, `R = x k - x 6`, `X = x (3 + i) - x 6`, `Z = x (3 + k) - x 6`, and look along `Q -
R`. Heights are the products with `Q - R`. On the screen with basis (`Q` or `R`, `P`) the shadow is the pentagon `(0,0)`, `(1,0)`, `(bc, a)`, `(st,
l)`, `(0,1)`. It is assumed strictly convex, and `x (3 + j)` strictly inside. Then each of the following makes the solid locally Rupert:
* `m < A`, `x i` is above the tip and below `X` and `Z`, and `R` is below `x i`.
* `m < 0`, `x i` is below the tip, and `X`, `Z`, `Q` are above it.
* `0 < m`, and `Z` is above the tip and `x i` and below `X` and `Q`.
* `m < 0`, `x i` is at the height of the tip, `⟪P, Q⟫ < 0`, and `X`, `Z`, `Q` are above it.
* `m < A`, `x i` is at the height of the tip, `0 < ⟪P, Q⟫`, `R` is below it, and `X`, `Z` are above it.
In particular: if `Q` is above the tip and `R` below, `X` and `Z` are above the tip and `x i`, `m < A`, `x i` is above the tip or `m < 0`, and `⟪P, Q⟫
≠ 0` in case `x i` is at the height of the tip, then the solid is locally Rupert.

Why: the view is tilted such that only one of `x j`, `x k` is a corner, and there is a rigid motion whose velocities point into the pentagon at its
five corners. -/
def ThreeSlidesAlongABaseEdge : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    (∀ o, ![x 3, x 4, x 5] o - x 6 = ∑ l, q o l • (![x 0, x 1, x 2] l - x 6)) → det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) ≠ 0 →
    let P := ![x 0, x 1, x 2] i - x 6
    let Q := ![x 0, x 1, x 2] j - x 6
    let R := ![x 0, x 1, x 2] k - x 6
    let X := ![x 3, x 4, x 5] i - x 6
    let Z := ![x 3, x 4, x 5] k - x 6
    let a := q i i
    let bc := q i j + q i k
    let l := q k i
    let st := q k j + q k k
    let y := q j j + q j k
    let z := q j i
    let A := a / (bc - 1)
    let m := (l - 1) / st
    let h := fun V : ℝ³ => ⟪Q - R, V⟫
    0 < a → 0 < st → 1 < bc → st < bc → a < l → 0 < (bc - st) * (l - 1) + st * (l - a) →
    0 < z → 0 < (bc - 1) * z - a * (y - 1) → 0 < (st - bc) * (z - a) - (l - a) * (y - bc) → 0 < -(st * (z - l)) - (1 - l) * (y - st) → 0 < y →
    (m < A ∧ 0 < h P ∧ h P < h X ∧ h P < h Z ∧ h R < h P) ∨
      (m < 0 ∧ h P < 0 ∧ 0 < h X ∧ 0 < h Z ∧ 0 < h Q) ∨
      (0 < m ∧ 0 < h Z ∧ h P < h Z ∧ h Z < h X ∧ h Z < h Q) ∨
      (m < 0 ∧ h P = 0 ∧ ⟪P, Q⟫ < 0 ∧ 0 < h X ∧ 0 < h Z ∧ 0 < h Q) ∨
      (m < A ∧ h P = 0 ∧ 0 < ⟪P, Q⟫ ∧ h R < 0 ∧ 0 < h X ∧ 0 < h Z) →
    IsLocallyRupert (Finset.univ.image x)

open scoped RealInnerProductSpace in
/-- **Two comparisons of slopes at an edge of the base.** The points, `P`, `Q`, `R`, the view `Q - R`, the heights and the pentagon are those of
`ThreeSlidesAlongABaseEdge`, with `X = x (3 + i) - x 6`, `Z = x (3 + k) - x 6`. This is a case where its slides do not apply: `x i` is at most as
high as the tip, and `0 < m = (l - 1) / st`.
For a vector `V` let `H V` be `⟪Q, V⟫` minus the multiple of the height of `V` which makes `H Q = 0`. Let `F = Q + m • P` and
`lam = 1 - m / (a / (bc - 1))`. Assume `0 ≤ q k k` and `a * q k k ≤ q i k * l` (both hold if the faces at the tip are those of a solid with these ten faces), the heights of `Z` above the tip,
of `X` below `Z` and of `Z` below `Q`, and `0 < H Z`. Then two inequalities between slopes of `⟪F, ·⟫` along the heights, one from the tip and one
from `P`, make the solid locally Rupert. The second one is not needed if `0 ≤ ⟪F, h Z • P - h P • Z⟫`, where `h` is the height.

Why: at the views next to `Q - R`, with `x j` as the corner, there is a rigid motion whose velocities point into the pentagon at its five corners.
It turns at unit speed, and the two inequalities say that there is room for the one remaining number of the motion. -/
def TwoComparisonsAtABaseEdge : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    (∀ o, ![x 3, x 4, x 5] o - x 6 = ∑ l, q o l • (![x 0, x 1, x 2] l - x 6)) → det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) ≠ 0 →
    let P := ![x 0, x 1, x 2] i - x 6
    let Q := ![x 0, x 1, x 2] j - x 6
    let R := ![x 0, x 1, x 2] k - x 6
    let X := ![x 3, x 4, x 5] i - x 6
    let Z := ![x 3, x 4, x 5] k - x 6
    let a := q i i
    let bc := q i j + q i k
    let l := q k i
    let st := q k j + q k k
    let y := q j j + q j k
    let z := q j i
    let m := (l - 1) / st
    let lam := 1 - m / (a / (bc - 1))
    let F := Q + m • P
    let h := fun V : ℝ³ => ⟪Q - R, V⟫
    let H := fun V : ℝ³ => ⟪Q, V⟫ - h V / h Q * ⟪Q, Q⟫
    0 < a → 0 < st → 1 < bc → st < bc → a < l → 0 < (bc - st) * (l - 1) + st * (l - a) →
    0 < z → 0 < (bc - 1) * z - a * (y - 1) → 0 < (st - bc) * (z - a) - (l - a) * (y - bc) → 0 < -(st * (z - l)) - (1 - l) * (y - st) → 0 < y →
    0 ≤ q k k → a * q k k ≤ q i k * l → 1 < l →
    h P ≤ 0 → 0 < h Z → h X < h Z → h Z < h Q → 0 < H Z →
    h Z * (⟪F, X⟫ - lam * H X) < h X * ⟪F, Z⟫ →
    (h Z - h P) * (⟪F, X - P⟫ - lam * H X) < (h X - h P) * ⟪F, Z - P⟫ ∨ 0 ≤ ⟪F, h Z • P - h P • Z⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **A pentagon and a quadrilateral.** A bipyramid over a pentagon: the pentagon is `0 1 2 3 4` and the apices are `5` and `6`, with the ten faces
and the outward normals `U`, `V`. Write `p`, `e`, `g` for the vectors from `3` to `5`, `4`, `6`. Eight numbers describe the solid: `p = a (x 2 - x 3)
+ b e - m g`, `x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`. The face `015` contains the direction `s1 g - e`. The condition `b (1 - i)
≤ d (a - 1)` says that the face `125` is not visible in the view along `g`. Under it and the other sign conditions below, every linear image of the
solid is locally Rupert.

Why: Otherwise, the views in the plane of the face `015` and the view perpendicular to `g` give `e·g > 0` and `(e·p) (g·g) ≤ (e·g) (p·g)`. The
quadrilateral `1 5 4 6` is a shadow near the view `e`, so `e·e ≤ e·p`. The pentagon `1 2 5 4 6` is a shadow near the view `g`, so `p·g ≤ e·g`.
Together `(e·e) (g·g) ≤ (e·g)²`, but `e` is not a multiple of `g`. -/
def BipyramidFaceHiddenAlongApexEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 < s1 →
    b * (1 - i) ≤ d * (a - 1) → f + i < d + 1 → J + c ≤ 1 → 1 < b → 1 + i * m < f + a * i →
    b * (i * (1 - k) - J * (1 - f)) < m * (c * i + d * J) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **A bipyramid over a pentagon: an explicit inequality from four rows.** The pentagon is `x 0 … x 4`, the apices are `x 5` and `x 6`, and `U`, `V`
are outer normals of the ten faces. `p`, `e`, `g` are the vectors from `x 3` to `x 5`, `x 4`, `x 6`. The numbers `a b m J c k i d f` write `x 2`, `x
0`, `x 1` in this basis. `s1`, `R` belong to the face `015` (its normal has the values `R`, `s1`, `1` on `p`, `e`, `g`, up to a factor), `H`, `s0` to
the face `016` (values `H`, `s0`, `1`) and `I` to the face `046` (values `I`, `1`, `1`). Put `n = m - b s1`, `w = b - m - I`, `ν = n / R`, `κ = (1 -
c) / b`, `l = max 0 ((b - m) / (-I))`, `pp = (ν J - l (J - ν κ)) / ((a - 1) (1 + l) - l)` and `τ = ((1 + ν) J - ν κ - pp) / (1 + l)`. Under the sign
conditions below (among them `0 ≤ pp`, `κ ≤ pp`, `0 ≤ τ`), if `(1 - J) R - s1 < pp (n + w)` and three more inequalities `E2`, `E3`, `E4` between these
numbers hold, then every linear image of the solid is locally Rupert. Neither `1 < b` nor `1 ≤ J + c` is assumed.

Why: Suppose it is not, and let `g` have length `1`. The views along the edge `36` and next to it order the heights: `0 ≤ p·g`, `s1 ≤ e·g ≤ s0` and
`(a - 1) (p·g) ≤ n - b (e·g - s1)`. Three comparisons of depths on quadrilateral outlines follow: `0 5 2 6` in the view `p - b e + (b - I) g`, and `0
5 3 4` in the views `ν p + b e - m g` and `l p + b e - m g`. Add them with the weights `pp`, `1`, `τ`, and add `pp - κ` times `‖b (e - s1 g)‖² ≥ 0`.
All scalar products except `p·g` and `e·g` cancel. The sum is affine in these two, and the four inequalities say that it is negative at the four
corners of the trapezoid that the heights allow. -/
def BipyramidWithFourConstantRowsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R H s0 n w I ν κ l pp τ c0 cx cD : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) →
    IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) →
    IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 < s1 → b * s1 < m →
    d * (a - 1) < b * (1 - i) → (1 - i) * R = f - d * s1 → b * (1 - J) * (R - 1) < c * (a - 1 - (m - b * s1)) →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 →
    I * J = 1 - c - k → I < 0 → n = m - b * s1 → w = b - m - I → ν * R = n → κ * b = 1 - c → 0 ≤ w → R * (b - m) < n * (-I) →
    0 < H + m - b * s0 + w → (1 - b) * k + (b - I) * (1 - J - c) < 0 →
    l = max 0 ((b - m) / (-I)) → pp * ((a - 1) * (1 + l) - l) = ν * J - l * (J - ν * κ) → τ * (1 + l) = (1 + ν) * J - ν * κ - pp →
    0 ≤ pp → 0 ≤ τ → κ ≤ pp →
    (1 - J) * R - s1 < pp * (n + w) →
    c0 = n * ((1 - J) * R - s1 - pp * (n + w)) →
    cx = pp * (a - 1) * w - ν * ((1 - J) * R - s1 - n * κ) →
    cD = pp * (2 * n + w) - ((1 - J) * R - s1) - n * κ →
    c0 + b * (s0 - s1) * cD < 0 → c0 + n / (a - 1) * cx < 0 → c0 + b * (s0 - s1) * cD + (n - b * (s0 - s1)) / (a - 1) * cx < 0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **A bipyramid over a pentagon: five rows with constant weights.** The pentagon is `x 0 … x 4`, the apices are `x 5` and `x 6`, and `U`, `V` are
outer normals of the ten faces. `p`, `e`, `g` are the vectors from `x 3` to `x 5`, `x 4`, `x 6`. The numbers `a b m J c k i d f` write `x 2`, `x 0`,
`x 1` in this basis. `s1`, `R` belong to the face `015` (its normal has the values `R`, `s1`, `1` on `p`, `e`, `g`, up to a factor), `H`, `s0` to the
face `016` (values `H`, `s0`, `1`) and `I` to the face `046` (values `I`, `1`, `1`). `N`, `v` belong to the face `126` (values `N`, `v`, `1`). Put `n
= m - b s1`, `w = b - m - I`, `ν = n / R`, `κ = (1 - c) / b`. Let `0 ≤ l`, `R l ≤ n`, `I l + b - m ≤ 0`, and let the weights `pp`, `τ`, `σ`, `pp + σ -
κ` be nonnegative with `(a - 1) pp + l τ = ν J + σ (1 + λ)` and `(1 + l) τ = (1 + ν) J - ν κ - pp - σ`. Either `σ = 0`, or `λ` satisfies the listed
conditions. If the affine function `c0 + cx x + cD y` is negative at the four points `(x, y) = (0, 0)`, `(0, b (s0 - s1))`, `(n / (a - 1), 0)`, `((n -
b (s0 - s1)) / (a - 1), b (s0 - s1))`, then every linear image of the solid is locally Rupert.

Why: As in `BipyramidWithFourConstantRowsLocally`, which is the case `σ = 0`. The fifth row, with the weight `σ`, compares `x 6` and `x 2` on
the outline `0 5 2 6` in the view `(1 + λ) p - b e + m g`. Here `x = p·g` and `y = b (e·g - s1)` for `g` of length `1`. -/
def BipyramidWithFiveConstantRowsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R H s0 n w I ν κ l N v pp τ σ lam c0 cx cD : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) →
    IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) →
    IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 < s1 → b * s1 < m →
    d * (a - 1) < b * (1 - i) → (1 - i) * R = f - d * s1 → b * (1 - J) * (R - 1) < c * (a - 1 - (m - b * s1)) →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 →
    I * J = 1 - c - k → I < 0 → n = m - b * s1 → w = b - m - I → ν * R = n → κ * b = 1 - c → 0 ≤ w → R * (b - m) < n * (-I) →
    0 < H + m - b * s0 + w → (1 - b) * k + (b - I) * (1 - J - c) < 0 →
    i * N - d * v + f = 1 → N - b * v + m = a → 0 ≤ l → R * l ≤ n → I * l + b - m ≤ 0 →
    0 ≤ pp → 0 ≤ τ → 0 ≤ σ → 0 ≤ pp + σ - κ →
    (a - 1) * pp + l * τ = ν * J + σ * (1 + lam) → (1 + l) * τ = (1 + ν) * J - ν * κ - pp - σ →
    (σ = 0 ∨ (0 < w ∧ 0 ≤ H + m - b * s0 ∧ (1 - b) * k + m * (1 - J - c) < 0 ∧ 0 ≤ lam ∧
      (1 + lam - b) * k + m * (1 - J - c) ≤ 0 ∧ 0 ≤ a + N * lam ∧ 0 ≤ H + m - b * s0 + H * lam)) →
    c0 = n * ((1 - J) * R - s1 - pp * (n + w) + σ * (a - n)) →
    cx = pp * (a - 1) * w - ν * ((1 - J) * R - s1 - n * κ) + σ * a * (1 + lam) →
    cD = pp * (2 * n + w) - ((1 - J) * R - s1) - n * κ + σ * (2 * n - a) →
    c0 < 0 → c0 + b * (s0 - s1) * cD < 0 → c0 + n / (a - 1) * cx < 0 → c0 + b * (s0 - s1) * cD + (n - b * (s0 - s1)) / (a - 1) * cx < 0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

open scoped RealInnerProductSpace in
/-- **A side of the pentagon that is parallel to two faces.** The solid is a bipyramid over the
pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces
at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`. Let
`d = x 2 - x 3`. Suppose that:
* The side `23` is parallel to the faces `015` and `046`: `⟪U 0, d⟫ = 0` and `⟪V 4, d⟫ = 0`.
* In the view `d`, the face `016` is visible and the face `045` is hidden.
* `M = x 3 + t • d` is a point of the side `23`, and
  `x 0 - M = α • (x 5 - M) + β • (x 6 - M)` with `1 < α` and `1 < β`. So the plane of `0`, `5`, `6`
  meets the side in `M`, and the segments `M 0` and `56` do not meet: `0` is beyond the line `56`.

Then the solid is locally Rupert, and so is every image of it under a linear bijection `A`. So this
is true for every choice of the lengths and angles.

An example is given by the points `(6, 3, 0)`, `(6, -2, 0)`, `(-4, -6, 2)`, `(-5, 5, 2)`,
`(1, 10, 3)`, `(-6, 6, 0)`, `(-2, -5, 6)` with `t = 31/129`, `α = 87` and `β = 43`. -/
def BipyramidSideParallelToTwoFacesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (t α β : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) →
    IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) →
    IsOuterNormal x {0, 4, 5} (U 4) → IsOuterNormal x {0, 1, 6} (V 0) →
    IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) →
    IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    ⟪U 0, x 2 - x 3⟫ = 0 → ⟪V 4, x 2 - x 3⟫ = 0 →
    0 < ⟪V 0, x 2 - x 3⟫ → ⟪U 4, x 2 - x 3⟫ < 0 → 0 ≤ t → t ≤ 1 →
    x 0 - (x 3 + t • (x 2 - x 3)) =
      α • (x 5 - (x 3 + t • (x 2 - x 3))) + β • (x 6 - (x 3 + t • (x 2 - x 3))) →
    1 < α → 1 < β →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **A bipyramid over a pentagon: two views in the plane of a face.** The pentagon is `x 0 … x 4`,
the apices are `x 5` and `x 6`, and `U`, `V` are outer normals of the ten faces. `p`, `e`, `g` are
the vectors from `x 3` to `x 5`, `x 4`, `x 6`, and `z` is the vector from `x 3` to `x 2`.
The numbers `a b m J c k i d f` write `x 2`, `x 0`, `x 1` in this basis, so `a z = p - b e + m g`.
If `a < m` and
the five inequalities below hold, then every linear image of the solid is locally Rupert.

Why: Suppose it is not. In the view `p - b e + m g`, which lies in the plane of the face `236`, and
next to it the outline is the quadrilateral `0 5 2 6`. This gives `z·z ≤ z·g`. Next to the view
`p - b e`, in the same plane, the outline is the quadrilateral `1 2 3 5`, which gives
`m (z·g) ≤ a (z·z)`. Together `m ≤ a`. -/
def BipyramidWithViewsInFacePlaneLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) →
    IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) →
    IsOuterNormal x {0, 4, 5} (U 4) → IsOuterNormal x {0, 1, 6} (V 0) →
    IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) →
    IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 → a < m →
    c * (1 + m - a) < b * (1 - J - k) →
    m * (b * (1 - i) + d) < a * b * f →
    (1 - b) * k + m * (1 - J - c) < 0 →
    1 - c - k < (b - m) * J →
    b * (i * (1 - k) - J * (1 - f)) ≤ d * (1 - k) + c * (1 - f) + m * (c * i + d * J) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **A labeled numbering of a bipyramid over a pentagon.** The pentagon is `0 1 2 3 4`, the apices are `5` and `6`. Write `p`, `e`, `g` for the vectors from `3` to `5`, `4`, `6`. The nine numbers
describe the solid: `p = a (x 2 - x 3) + b e - m g`, `x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`. The number `s1` says that the face `015` contains the direction `s1 g - e`. The rest are
sign conditions on these numbers. -/
def LabelOnABipyramid (x : Fin 7 → ℝ³) (a b m i d f J c k s1 : ℝ) : Prop :=
  x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) ∧
  x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) ∧
  x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) ∧
  0 < c ∧ 0 < d ∧ i < J ∧ J < 1 ∧
  s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k ∧ 0 < s1 ∧ b * s1 < m ∧
  (a - 1) * f ≤ (1 - i) * m ∧ i * (m - a + 1) ≤ f - 1 + i ∧ d + 1 < i + f

/-- **Two mirror labels.** A bipyramid over a pentagon: the pentagon is `0 1 2 3 4` and the apices are `5` and `6`, with the ten faces and the outward normals `U`, `V`. Renaming the pentagon
`0 1 2 3 4` to `3 2 1 0 4` and exchanging the two apices gives another numbering of the same kind. If the solid carries a label (`LabelOnABipyramid`) in both numberings, each with its own nine numbers and
its own `s1`, then every linear image of the solid is locally Rupert. A label includes three sign conditions (the last line of `LabelOnABipyramid`), one of them
part of the balance of the vertex `4`. Nothing else about the center, the balance or the shape is assumed beyond the two labels.

Why: Comparing the two numberings gives sign conditions on each. If the solid is not locally Rupert, the heights of `HeightsInTheViewsInAFacePlane` in both numberings, added with the scalar product of the
two apex edges as the coefficient, give `e·p < e·g` in both. Then three shadow outlines in one of the two numberings give rows that contradict each other. -/
def BipyramidWithTwoMirrorLabelsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 a' b' m' i' d' f' J' c' k' s1' : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    LabelOnABipyramid x a b m i d f J c k s1 →
    LabelOnABipyramid (x ∘ ![3, 2, 1, 0, 4, 6, 5]) a' b' m' i' d' f' J' c' k' s1' →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **A bipyramid over a pentagon with a small coefficient at one apex edge.** The pentagon is `x 0 … x 4`, the apices are `x 5` and `x 6`, and `U`, `V`
are outer normals of the ten faces. `p`, `e`, `g` are the vectors from `x 3` to `x 5`, `x 4`, `x 6`. The numbers `a b m J c k i d f` write `x 2`, `x
0`, `x 1` in this basis, and the face `015` contains the direction `s1 g - e`. Let `s0 = (i (1 - k) - J (1 - f)) / (J d + i c)`, so that the face `016`
contains the direction `s0 g - e`. If `0 ≤ s1 < s0`, `k < J m`, `c (1 - i) < J d`, `1 < b J + c` and `(b J + c) s0 ≤ 1`, then every linear image of the
solid is locally Rupert.

Why: Suppose it is not. Let `h = 1` if `i m < f`, and `h = b s0 / (H + k / J)` otherwise, where `H` is the value of the face `016` on `p`, so that
`0 < h ≤ 1`. In the view `y = h p - b e + h (k / J) g` the outline is the quadrilateral `5 0 6 3` with the diagonal `56` in front, so `6` is at least
as high as `0` and `3`. The view `w` slightly below `(R - ε) g - (x 0 - x 3)`, where `1 / R` is the value of the face `015` on `g`, has the pentagon
as its outline, and all five turns of this pentagon agree weakly with those in the direction `-y`. Hence `w · y < 0`. But `w · y` is a positive
combination of the two heights of the first view. -/
def BipyramidWithSmallCoeffAtApexEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 ≤ s1 →
    s1 * (J * d + i * c) < i * (1 - k) - J * (1 - f) → k < J * m → c * (1 - i) < J * d → 1 < b * J + c →
    (b * J + c) * (i * (1 - k) - J * (1 - f)) ≤ J * d + i * c →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **A bipyramid over a pentagon with the ring against a quadrilateral.** The vertices `x 0, …, x 4` form the ring and `x 5`, `x 6` are the apices. The ten faces have the outer normals `U i` (at `x 5`) and
`V i` (at `x 6`). The nine numbers are the coordinates of `x 5`, `x 0`, `x 1` in the frame at `x 3`, and `H`, `s0`, `s1` are given by three linear equations (`H`, `s0` describe the face `016`, and `s1` the face
`015`). Suppose that `0 ≤ s1`, `b s1 ≤ m`, the four inequalities
`(1 - b) k + m (1 - J - c) < 0`, `1 - c - k + J m < J b`, `b s0 ≤ H + m`, `b (J + c + k - 1) < c (a - 1 + b - m)`,
and the two inequalities `J m ≤ k` and `c (1 - i) ≤ J d`. Then every image of the solid under a linear bijection is locally Rupert.

Why: Suppose it is not. The outline `0 5 2 6` in the view along the edge `23`, `u = x 5 - x 3 - b (x 4 - x 3) + m (x 6 - x 3)`, gives by `ConsecutiveCornersOfAnOutline` that `x 6` is at least as high as `x 0`
and as `x 2` in the direction `u`. The pentagon `0 1 2 3 4`, seen near the view `x 6 - x 3 - ρ (x 0 - x 3)` (where `ρ < 1`), has no turn against the view `-u`, so `x 0` is then higher. This is a contradiction. -/
def BipyramidRingAgainstQuadrilateralLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k →
    0 ≤ s1 → b * s1 ≤ m →
    (1 - b) * k + m * (1 - J - c) < 0 → 1 - c - k + J * m < J * b → b * s0 ≤ H + m → b * (J + c + k - 1) < c * (a - 1 + b - m) →
    J * m ≤ k → c * (1 - i) ≤ J * d →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **A bipyramid over a pentagon with a ring row against a quadrilateral.** The solid and the numbers are as in `BipyramidRingAgainstQuadrilateralLocally`. Suppose that the same four inequalities
hold, that `0 < s1`, `b s1 < m`, `1 - f - i (a - m) < (i b - d) s1`, `0 < b (1 - i) - d (a - 1)`, `J m < k`, `J d < c (1 - i)`, `1 ≤ b` and `1 ≤ J + c`. Let `(1 - J) R = k + c s1`,
`J W = J (b - m) - (1 - c - k)`, `c w = (1 - J) b`, `n = m - b s1`, and suppose that
`max 1 w · a n (a - 1 - n - (R - 1)) < W w ((a - 1) R - n)`.
Then every image of the solid under a linear bijection is locally Rupert.

Why: Suppose it is not. Let `u = x 5 - x 3 - b (x 4 - x 3) + m (x 6 - x 3)`. The outline `0 5 2 6` gives rows in the views `u` and `u + W (x 6 - x 3)` (`ConsecutiveCornersOfAnOutline`). The view from `5` to `1` gives a
row of the ring `0 1 2 3 4`. The heights along the edge `36` are bounded by the views along the edge `01`. These inequalities contradict the last hypothesis. -/
def BipyramidWithRingRowAgainstQuadLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 R W w : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k →
    0 < s1 → b * s1 < m → 1 - f - i * (a - m) < (i * b - d) * s1 →
    (1 - b) * k + m * (1 - J - c) < 0 → 1 - c - k + J * m < J * b → b * s0 ≤ H + m → b * (J + c + k - 1) < c * (a - 1 + b - m) →
    0 < b * (1 - i) - d * (a - 1) → J * m < k → J * d < c * (1 - i) → 1 ≤ b → 1 ≤ J + c →
    (1 - J) * R = k + c * s1 → J * W = J * (b - m) - (1 - c - k) → c * w = (1 - J) * b →
    max 1 w * (a * (m - b * s1) * (a - 1 - (m - b * s1) - (R - 1))) < W * w * ((a - 1) * R - (m - b * s1)) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

open scoped RealInnerProductSpace in
/-- **A side of a bipyramid that is parallel to a face.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with
the apexes `5` and `6`; `U i` and `V i` are outer normals of the faces at the side `i, i+1` with `5` and with `6`.
The plane of `0`, `5`, `6` meets the side `23` in the point `M = x 3 + t • (x 2 - x 3)`, and
`x 0 - M = α • (x 5 - M) + β • (x 6 - M)`. Suppose that:
* the side `23` is parallel to the face `015`, and the other three faces at `0` are not parallel to it, with the
  signs shown;
* `1 < α`.

Then the solid is locally Rupert, for every scalar product. -/
def BipyramidSideParallelToOneFaceLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (t α β : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) →
    IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) →
    IsOuterNormal x {0, 4, 5} (U 4) → IsOuterNormal x {0, 1, 6} (V 0) →
    IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) →
    IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    ⟪U 0, x 2 - x 3⟫ = 0 → 0 < ⟪V 0, x 2 - x 3⟫ → ⟪U 4, x 2 - x 3⟫ < 0 → ⟪V 4, x 2 - x 3⟫ < 0 →
    0 ≤ t → t ≤ 1 →
    x 0 - (x 3 + t • (x 2 - x 3)) =
      α • (x 5 - (x 3 + t • (x 2 - x 3))) + β • (x 6 - (x 3 + t • (x 2 - x 3))) →
    1 < α →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

open scoped RealInnerProductSpace in
/-- **A bipyramid with two parallel sides of the ring.** The notation is as in
`BipyramidSideParallelToOneFaceLocally`. Suppose that the side `23` is parallel to both faces `015` and
`016` (so it is parallel to the side `01`), that the faces `045` and `046` are not parallel to it, with the signs shown,
and that `0 < t`. Then the solid is locally Rupert, for every scalar product. There is no condition on `α` and `β`. -/
def BipyramidWithTwoParallelRingSidesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (t α β : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) →
    IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) →
    IsOuterNormal x {0, 4, 5} (U 4) → IsOuterNormal x {0, 1, 6} (V 0) →
    IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) →
    IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    ⟪U 0, x 2 - x 3⟫ = 0 → ⟪V 0, x 2 - x 3⟫ = 0 → ⟪U 4, x 2 - x 3⟫ < 0 → ⟪V 4, x 2 - x 3⟫ < 0 →
    0 < t → t ≤ 1 →
    x 0 - (x 3 + t • (x 2 - x 3)) =
      α • (x 5 - (x 3 + t • (x 2 - x 3))) + β • (x 6 - (x 3 + t • (x 2 - x 3))) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

open scoped RealInnerProductSpace in
/-- **Two parallel faces that lie far apart.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`,
given by outer normals of its ten triangles. With the vertex `3` as origin and `p = x 5 - x 3`, `e = x 4 - x 3`, `g = x 6 - x 3`, the
vertices `0`, `1`, `2` are given by the first three equations. The second and third equation say that the faces `125` and `346` lie in the
planes with first coordinate `1` and `0`. Then, with `0 < c`, `0 < d < b`, `d < f`, `m < f`, `1 + d * m / b < f` and
`J + k ≤ 1 + J * f`, the solid is locally Rupert for every metric.

Why it works: Suppose that it is not. Views next to `e` with a quadrilateral and a pentagon as outline show that `e` is perpendicular to
`n = x 1 - x 6`, and that `⟪n, g⟫ ≥ 0`. At a suitable small tilt of the view `n` the outline is a pentagon or a quadrilateral, and
the heights of its corners show that all peaks lie on two neighboring corners, so the shadow has only one peak. -/
def BipyramidWithTwoFarParallelFacesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (J c k d f b m : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) →
    IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) → IsOuterNormal x {0, 1, 6} (V 0) →
    IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) →
    IsOuterNormal x {0, 4, 6} (V 4) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    x 2 - x 3 = (x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3) →
    0 < c → 0 < d → d < b → d < f → m < f → 1 + d * m / b < f → J + k ≤ 1 + J * f →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **Two parallel faces that have no vertex in common.** The coordinates are those of
`BipyramidWithTwoFarParallelFacesLocally`. With `0 < c`, `0 < d < b`, `d < f`, `m < b`, `m < f` and `J + k < 1 + J * f` the
solid is locally Rupert for every metric. There is no upper bound on `f`: for `f < m + 1` this uses other views than for
`m + 1 ≤ f`, where the faces are far apart in the sense of the previous statement. -/
def BipyramidWithParallelFacesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (J c k d f b m : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) →
    IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) → IsOuterNormal x {0, 1, 6} (V 0) →
    IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) →
    IsOuterNormal x {0, 4, 6} (V 4) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    x 2 - x 3 = (x 5 - x 3) - b • (x 4 - x 3) + m • (x 6 - x 3) →
    0 < c → 0 < d → d < b → d < f → m < b → m < f → J + k < 1 + J * f →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

open scoped RealInnerProductSpace in
/-- **A side of the pentagon that is parallel to two faces, with small coefficients.** The solid is
a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer
normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the
apex `6`. Let `d = x 2 - x 3`. Suppose that:
* The side `23` is parallel to the faces `015` and `046`: `⟪U 0, d⟫ = 0` and `⟪V 4, d⟫ = 0`.
* In the view `d`, the face `016` is visible and the face `045` is hidden.
* `M = x 3 + t • d` is an inner point of the side `23`, and
  `x 0 - M = α • (x 5 - M) + β • (x 6 - M)` with `α ≤ 1` and `β ≤ 1`.

Then the solid is locally Rupert, and so is every image of it under a linear bijection `A`. So this
is true for every choice of the lengths and angles. The faces imply `0 < α`, `0 < β` and
`1 < α + β`.

An example is given by the points `(0, 6, 6)`, `(2, 7, 3)`, `(2, 0, 0)`, `(-2, 0, 0)`,
`(-2, 3, 7)`, `(0, 8, 0)`, `(0, 0, 8)` with `t = 1/2` and `α = β = 3/4`. -/
def BipySideParToTwoFacesSmallCoeffsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (t α β : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) →
    IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) →
    IsOuterNormal x {0, 4, 5} (U 4) → IsOuterNormal x {0, 1, 6} (V 0) →
    IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) →
    IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    ⟪U 0, x 2 - x 3⟫ = 0 → ⟪V 4, x 2 - x 3⟫ = 0 →
    0 < ⟪V 0, x 2 - x 3⟫ → ⟪U 4, x 2 - x 3⟫ < 0 → 0 < t → t < 1 →
    x 0 - (x 3 + t • (x 2 - x 3)) =
      α • (x 5 - (x 3 + t • (x 2 - x 3))) + β • (x 6 - (x 3 + t • (x 2 - x 3))) →
    α ≤ 1 → β ≤ 1 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end MinimalityExtra
