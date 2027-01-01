module

public import MinimalityExtra

/-!
# Statements about pentagonal bipyramids (type 33), part 1 of 4

Definitions of propositions (`def ... : Prop`) in the namespace and the style of `MinimalityExtra.lean`, which has the general
terms and the main results. The proofs are in other modules of `MinimalityExtra/`. Sections:

* The view perpendicular to a plane through vertices
* Solids of a given combinatorial type
* Caps near a hub
* A cap that is not beyond the middle corner
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

section WidestPair

/-! ## The view perpendicular to a plane through vertices -/

/-- **A straight bipyramid is locally Rupert, with one kind of exception.** All vertices except `p` and `q` lie in a
plane perpendicular to `pq`, and this plane meets the segment `pq` in an inner point `A`. (`A` need not be the midpoint,
and it may be inside or outside the polygon of the other vertices, or on its boundary.) Let `B` be a vertex in the
plane such that the line through `B` perpendicular to `AB` has all other vertices of the plane strictly on the side of
`A`. For example, `B` is the only vertex farthest from `A`. Then the solid is locally Rupert, except possibly in this case: The line `BA` meets the opposite
side of the polygon at a right angle in an inner point. In the statement, the opposite side has the ends `c` and `e`.

So for a straight bipyramid that is not locally Rupert, the opposite side is perpendicular to `AB` for every such vertex
`B`. An example of the exception is an acute triangle with the orthocenter `A`; whether these solids are locally Rupert is not
said here. A regular polygon with center `A` is an exception if the number of its sides is odd, but not if it is even.

Why: Look along a direction in the plane, almost perpendicular to `AB`. In the shadow, `p` and `q` are the
left and the right end, `B` is at the top, and one vertex is lowest. If `B` is a little deeper than `A`, then we want the
lowest vertex to be less deep, and conversely (`WidestPairLocally`). This fails for both senses of the small angle only if two lowest vertices are on
different sides of the line `AB`. -/
def StraightBipyramidLocally : Prop :=
  ∀ (V : Finset ℝ³) (p q A B : ℝ³), p ∈ V → q ∈ V → p ≠ q → A ∈ openSegment ℝ p q →
    (∀ v ∈ V, v ≠ p → v ≠ q → ⟪q - p, v - A⟫ = 0) →
    B ∈ V → B ≠ p → B ≠ q → B ≠ A → (∀ v ∈ V, v ≠ B → ⟪B - A, v - A⟫ < ⟪B - A, B - A⟫) →
    (∀ c ∈ V, ∀ e ∈ V, c ≠ p → c ≠ q → e ≠ p → e ≠ q → c ≠ e →
      (∀ w ∈ V, ⟪B - A, c⟫ ≤ ⟪B - A, w⟫) → ⟪B - A, e - c⟫ = 0 →
      ∀ t : ℝ, A + t • (B - A) ∉ openSegment ℝ c e) →
    IsLocallyRupert V

end WidestPair

section SolidTypes

/-! ## Solids of a given combinatorial type -/

/-- **Bipyramids over a pentagon with an edge with two rising faces.** Take a solid with the faces of a bipyramid over a pentagon, with the
ring `0, 1, 2, 3, 4` and the poles `5` and `6`, in general position and without vertices at the same height. If the faces `236` and `046`
rise along the edge from `1` to `5`, then the solid is locally Rupert.

Why: These are the faces beyond the sides `26` and `06` of the triangles at `1`, so by `EdgeWithTwoRisingFacesLocally` only the
case is left where `0` and `2` are higher than `5` and `6`. For this case we have no short reason. As for
`TwoUnlevelTypesLocally`, if no view close to some `n i × n j` is good, then the signs contradict each other. -/
def BipyramidWithRisingFacesLocally : Prop :=
  ∀ (p : Fin 7 → ℝ³) (a : Fin 10 → ℝ³ →ᵃ[ℝ] ℝ),
    IsSolid ![{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {4, 0, 5}, {1, 0, 6}, {2, 1, 6}, {3, 2, 6}, {4, 3, 6}, {0, 4, 6}]
      p a → InGeneralPosition a → HasNoLevelVertices p a →
    a 7 (p 1) < a 7 (p 5) → a 9 (p 1) < a 9 (p 5) → IsLocallyRupert (univ.image p)

end SolidTypes

section TricappedNoperts

section PairOfOutlines

/-! ## Caps near a hub

Let `0123` be a tetrahedron with caps `4`, `5`, `6` on its three faces at the vertex `0`, the *hub*. The face `123` is the *base*. A cap
is a vertex of degree 3. -/

open scoped RealInnerProductSpace EuclideanGeometry

open scoped EuclideanGeometry

/-- The apexes `(0, 0, 1)` and `(0, 0, -1)` (the last two points) and the pentagon `(-1, 1, 0)`, `(0, k, d)`, `(1, 1, 0)`, `(r, -b, 0)`, `(-l, -b, 0)`. The pentagon is flat only for `d = 0`. -/
noncomputable def foldedBipyramid (r l b k d : ℝ) : Fin 7 → ℝ³ :=
  ![!₂[-1, 1, 0], !₂[0, k, d], !₂[1, 1, 0], !₂[r, -b, 0], !₂[-l, -b, 0], !₂[0, 0, 1], !₂[0, 0, -1]]

/-- **Bipyramids over a pentagon that is not flat.** All linear images of the solids `foldedBipyramid` are locally Rupert, for `0 < r < 1`, `0 < l < 1`, `b ≥ 1`, `0 ≤ d < 1` and `k > 1 + d`.
No symmetry is assumed. For `d > 0` the five vertices of the pentagon are not in a plane.

Why: Use `TwoOutlinesWithOppositeTurnsLocally`. Along `v = (0, 1, 0)` the outline is the quadrilateral `0, 5, 2, 6`. Along `(0, 1, c)` with `c > 1` it is the pentagon, and `w = (0, 1, 1)` is the limit. -/
def BipyramidOverFoldedPentagonLocally : Prop :=
  ∀ r l b k d : ℝ, 0 < r → r < 1 → 0 < l → l < 1 → 1 ≤ b → 0 ≤ d → d < 1 → 1 + d < k →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (foldedBipyramid r l b k d i))

end PairOfOutlines

section TripleOfOutlines

/-- A bipyramid over a pentagon that is not flat. The apexes are the last two points. -/
noncomputable def bipyramidWithThreeOutlines : Fin 7 → ℝ³ :=
  ![!₂[21, 0, 2], !₂[1, -19, -1], !₂[-21, 0, 2], !₂[-13, 3, 20], !₂[13, -3, 22], !₂[0, 21, 0], !₂[0, -21, 0]]

/-- **A bipyramid that needs three outlines.** All linear images of the solid `bipyramidWithThreeOutlines` are locally Rupert.

Why: Use the cycle in `SeveralOutlinesWithBalancedTurnsLocally`. The views are `u = (21, 26, -2)` with the pentagon `0, 1, 2, 3, 4` as the outline, `v = (18, -1, -2)` with the quadrilateral `1, 5, 4, 6`, and
`w = (26, -6, 3)` with the quadrilateral `1, 5, 3, 6`. All turns of the first outline are positive at `u` and at `v - w`, and so on.

Two outlines are not enough for this solid: For any two of its outlines there is a symmetric bilinear form that is positive on all pairs that are allowed for them, so such pairs are never balanced. (This was computed with exact integers.
It is not part of the Lean proof.) -/
def BipyramidWithThreeOutlinesLocally : Prop :=
  ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (bipyramidWithThreeOutlines i))

end TripleOfOutlines

section CrossingOnASegment

/-- A bipyramid over a pentagon that is not flat. The apexes are the last two points. -/
noncomputable def bipyramidWithACrossing : Fin 7 → ℝ³ :=
  ![!₂[19, -2, 2], !₂[0, -21, -1], !₂[-20, -3, 1], !₂[-16, -2, 17], !₂[15, -3, 21], !₂[2, 19, 1], !₂[-1, -22, 0]]

/-- **A bipyramid that needs a crossing.** All linear images of the solid `bipyramidWithACrossing` are locally Rupert.

Why: Use `CrossingFromRowsLocally` for the outline `1, 2, 5, 4, 6` and the segment from `w₀ = (293, -68, -19)` to `w₁ = (8, -1, -1)`. The corner `4` passes between `5` and `6`. The rows are from three other outlines: the pentagon
`0, 1, 2, 3, 4` and the quadrilaterals `0, 5, 2, 6` and `1, 5, 4, 6`. Three of the comparisons are sums of six rows. The comparison of `4` and `6` at `w₀` is a row itself.

Rows alone are not enough for this solid. Take the symmetric matrix `G` with the diagonal `90, 110, 497` and the other entries `G₁₂ = -23`, `G₁₃ = -3`, `G₂₃ = -23`. It is positive definite, and `uᵀ G z > 0` for all rows `(u, z)` with
`u ≠ 0` and `z ≠ 0`, for all outlines of the solid. So the sum of such rows is never zero, and `SeveralOutlinesWithBalancedTurnsLocally` cannot be used. (This was computed with exact integers. It is not part of the Lean proof.) -/
def ABipyramidWithACrossingLocally : Prop :=
  ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (bipyramidWithACrossing i))

end CrossingOnASegment

/-- **Quadrilateral shadows of a bipyramid over a pentagon.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. The pentagon does not have to be
flat. Then for at least two vertices `k` of the pentagon there is a view in which the four neighbors of `k` are the outline, and the other three vertices are strictly inside. If
the solid is not locally Rupert, then in all these views the two apexes are both at least as high as the two neighbors of `k` in the pentagon, or both at most as high.

Why: Among five points there is an affine relation. The faces show that it has the form `p x₁ + q x₃ = a x₂ + b x₄ + c x₀`, up to a rotation of the labels, with
`p, q, a > 0`, `b, c ≥ 0` and `p + q = a + b + c`. If `a < q`, look along `(b + c) x₁ - b x₄ - c x₀`. This is a view for `k = 1`. If `a > q`, look along `c x₀ + (p - c) x₄ - p x₁`. This is
a view for `k = 4`. (If `a = q` or `b = 0`, turn the first view a little toward `x₁ - x₂`.) The mirror image of this argument gives `k = 3` or `k = 0`. -/
def BipyramidHasQuadrilateralShadows : Prop :=
  ∀ x : Fin 7 → ℝ³, Function.Injective x →
    (∀ t ∈ ({{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    ∃ i j : Fin 5, i ≠ j ∧ ∀ k ∈ ({i, j} : Finset (Fin 5)),
      let l := Fin.castAdd 2 (k - 1)
      let r := Fin.castAdd 2 (k + 1)
      (∃ u, HasOutline x u ![l, 5, r, 6]) ∧
      (¬ IsLocallyRupert (Finset.univ.image x) → ∀ u, HasOutline x u ![l, 5, r, 6] →
        max ⟪x l, u⟫ ⟪x r, u⟫ ≤ min ⟪x 5, u⟫ ⟪x 6, u⟫ ∨ max ⟪x 5, u⟫ ⟪x 6, u⟫ ≤ min ⟪x l, u⟫ ⟪x r, u⟫)

/-- **Five radii of a bipyramid over a pentagon.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. The pentagon does not have
to be flat. The *radius* `r i` is the part of `x i - x 6` that is perpendicular to the axis `a` from `6` to `5`. Suppose that the line through `r 0` has `r 1` and `r 2` on one side, and
`r 3` and `r 4` on the other. Suppose also that the angles from `r 0` to `r 1` and to `r 2` are both acute or both obtuse, and the same for `r 3` and `r 4`. Then the solid is locally
Rupert, with one possible exception: The edge `23` is perpendicular to the plane through `5`, `6` and `0`. Every vertex of the pentagon can have the name `0`.

These are conditions on the angles between the radii only, except for the exception. Faces may be perpendicular to the plane `560`, and the solid may have parallel edges and other
coincidences. An example is given by the apexes `(0, 0, ±10)` and the pentagon `(10, 0, 0)`, `(-1, 15, 0)`, `(-10, 10, 0)`, `(-12, -10, 0)`, `(-1, -15, 0)`.

Why: Look perpendicular to the plane `560`. Then `1` and `2` are higher than `0`, `5`, `6`, and `3` and `4` are lower. If `1` and `2` are corners of the shadow, they are neighbors: Both are
on the same side of the line `56` on the screen, so otherwise one of them is in the triangle of the other one, `5` and `6`. The same holds for `3` and `4`. A small tilt gives
`0`, `5` and `6` different heights in any order that we want. If `0` is on the same side of the line `56` as `1` and `2`, we put it above `5` and `6`. If it is alone on its side, we put it
between `5` and `6`. One of these two orders fits the outline. Then the outline is unimodal at every view near this tilt. (In the exception the edge `23` is a point on the
screen, and it can happen that no order fits.) -/
def BipyramidWithSplitRadiiLocally : Prop :=
  ∀ x : Fin 7 → ℝ³, Function.Injective x →
    (∀ f ∈ ([{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}] : List (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) →
    let a := x 5 - x 6
    let r := fun i => x i - x 6 - (⟪x i - x 6, a⟫ / ⟪a, a⟫) • a
    0 < det3 a (r 0) (r 1) * det3 a (r 0) (r 2) → 0 < det3 a (r 0) (r 3) * det3 a (r 0) (r 4) →
    0 < ⟪r 0, r 1⟫ * ⟪r 0, r 2⟫ → 0 < ⟪r 0, r 3⟫ * ⟪r 0, r 4⟫ →
    ¬ (⟪x 2 - x 3, a⟫ = 0 ∧ ⟪x 2 - x 3, x 0 - x 6⟫ = 0) →
    IsLocallyRupert (univ.image x)

end TricappedNoperts

section TwoFacesAtAPole

/-- **A large box of pentagonal bipyramids that are locally Rupert.** The nine numbers of `twoFacesAtAPole` vary independently in wide intervals, `k` is any positive number, and the lengths and angles
of `A`, `D`, `W` are arbitrary. If `0 < h`, the solids are pentagonal bipyramids with the poles `P`, `Q` and the ring `A, B, C, D, E`: The faces are the ten triangles of a pole and two neighbors in
the ring. (This explains what the solids are. It is not used, and it is not a part of the statement.)

Why: `E` is closer to `P` than `Q` in both coordinates of the shadow along `W`: `l < u` and `t < v`. So it is inside the quadrilateral. Also `1 < l + t`. The other conditions of
`TwoFacesAtAPoleLocally` follow from the bounds. -/
def BoxOfPentagonalBipyramidsLocally : Prop :=
  ∀ (A D W : ℝ³) (m n r l t k u v h : ℝ), LinearIndependent ℝ ![A, D, W] → 13 / 20 ≤ m → m < 1 → 13 / 20 ≤ r → r < 1 → 3 / 4 ≤ n → n ≤ 3 / 2 →
    7 / 10 ≤ u → u ≤ 9 / 10 → 7 / 10 ≤ v → v ≤ 9 / 10 → 0 ≤ h → h < 1 / 5 → 1 / 2 < l → l < 7 / 10 → 1 / 2 < t → t < 7 / 10 → 0 < k →
    IsLocallyRupert (Finset.univ.image (twoFacesAtAPole A D W m n r l t k u v h))

end TwoFacesAtAPole

section LevelSideInAFacePlane

open scoped RealInnerProductSpace

/-- **A bipyramid seen along one of its faces.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. The view `d` is in the plane of the face `235` and perpendicular to the edge `35`. Call a face visible if its outer normal has a positive
product with `d`, and hidden if the product is negative. Suppose that `015`, `345`, `346` and `046` are visible, and `016`, `125` and `236` are hidden. Suppose also that `1` is lower than `5`, and `6` is at least as high as `5`. Then the solid is locally Rupert.

If `d` points away from the vertex `2`, then the last condition says that the angle at the edge `35` between the face `235` and the plane `356` is at least 90 degrees. The height of `0` does not matter. The faces `045` and `126` are not used.

An example is given by the points `(-5, 3, 5)`, `(-3, -4, 5)`, `(0, -4, 2)`, `(0, 0, 0)`, `(-1, 2, 1)`, `(0, 0, 3)`, `(-5, 0, 1)` and `d = (0, 1, 0)`. There `5` and `6` have the same height, so the angle is 90 degrees. With `(-3, 5, 5)`, `(2, 3, 5)`, `(5, -1, 2)`,
`(1, -4, -1)`, `(-1, -1, -3)`, `(2, 0, -1)`, `(-3, -4, 0)` and `d = (-52, 13, -51)` the angle is larger, and `0` is lower than `6`.

Why: If the view is tilted to the hidden side of the face `235`, the outline is the pentagon `0`, `1`, `5`, `3`, `6`. The rest is the argument of `LevelSideInAFacePlaneLocally`. -/
def BipyramidSeenAlongAFaceLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d n015 n125 n235 n345 n016 n236 n346 n046 : ℝ³),
    IsOuterNormal x {0, 1, 5} n015 → IsOuterNormal x {1, 2, 5} n125 → IsOuterNormal x {2, 3, 5} n235 → IsOuterNormal x {3, 4, 5} n345 →
    IsOuterNormal x {0, 1, 6} n016 → IsOuterNormal x {2, 3, 6} n236 → IsOuterNormal x {3, 4, 6} n346 → IsOuterNormal x {0, 4, 6} n046 →
    ⟪n235, d⟫ = 0 → ⟪x 5 - x 3, d⟫ = 0 →
    0 < ⟪n015, d⟫ → 0 < ⟪n345, d⟫ → 0 < ⟪n346, d⟫ → 0 < ⟪n046, d⟫ → ⟪n016, d⟫ < 0 → ⟪n125, d⟫ < 0 → ⟪n236, d⟫ < 0 →
    ⟪x 1, d⟫ < ⟪x 5, d⟫ → ⟪x 5, d⟫ ≤ ⟪x 6, d⟫ →
    IsLocallyRupert (Finset.univ.image x)

end LevelSideInAFacePlane

section TwoWalls

open scoped RealInnerProductSpace

/-- **A bipyramid with two walls.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`.
Look at the solid along the views `w r = r • (x 1 - x 5) - (x 2 - x 5)`. They are in the plane of the face `125` and turn about its normal. A face is visible if its normal has a positive product with the view, and hidden if the product is negative. Suppose that `0 < b < a < 1`, and:
* At `w a`, the face `345` is seen from the side, and `346` is hidden. The faces `045` and `046` are visible.
* At `w b`, the face `346` is seen from the side. The faces `016` and `046` are visible.
* The plane of `1`, `5`, `6` separates `4` from `2` and `3`.
* The determinant of the directions `5 → 3`, `5 → 1`, `4 → 6` or that of `5 → 3`, `6 → 1`, `4 → 6` has the same sign as the determinant of `5 → 2`, `5 → 1`, `5 → 6`.

All this does not change if a linear bijection `A` is applied to the solid. The statement is about all these images, so about every choice of the lengths and angles: The image is locally Rupert, or the angle at the edge `15` between the face `125` and the plane `156` is less than 90 degrees.

Why: Suppose that the image is not locally Rupert. Next to `w a` the outline is the quadrilateral `1 5 4 6`, and the diagonal `14` is in front, so `1` and `4` are at least as high as `5` and `6` there. Next to `w b` the outline is `1 5 3 6`, and now `56` is in front, so `5` is at least as high as `1` and `3`.
Therefore the view `w t` that is perpendicular to the edge `15` has `b ≤ t ≤ a`. If the angle is not less than 90 degrees, then `6` is at least as high as `1` and `5` in this view, and the five inequalities and the condition on the determinants show that `3` is lower than `5`, or `t = b`.
Now tilt the view a little to the hidden side of the face `125`, such that `1` is higher than `5`. The outline is `1 5 3 4 6` or `1 5 3 6` or `1 5 4 6`, with increasing heights from `5` to `1` to `6`. In the pentagon, `3` is lower than `5`. So the view is unimodal, whatever the height of `4` is.
If `t = b` and `3` has the same height as `5`, one can choose the tilt such that `3` becomes lower than `5` or that the outline is a quadrilateral.

An example is given by the points `(1, 0, 0)`, `(0, 2, 0)`, `(-1, 1, 1)`, `(-1, 0, 1)`, `(1, -1, 0)`, `(0, 0, 1)`, `(0, -1, -1)`, with `a = 1 / 3` and `b = 2 / 7`. There the angle is more than 90 degrees, so this solid is locally Rupert. -/
def BipyramidWithTwoWallsHasAnAcuteAngle : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let w := fun r : ℝ => r • (x 1 - x 5) - (x 2 - x 5)
    0 < b → b < a → a < 1 →
    ⟪U 3, w a⟫ = 0 → ⟪V 3, w a⟫ < 0 → 0 < ⟪U 4, w a⟫ → 0 < ⟪V 4, w a⟫ →
    ⟪V 3, w b⟫ = 0 → 0 < ⟪V 0, w b⟫ → 0 < ⟪V 4, w b⟫ →
    let o := det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
    det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * o < 0 → 0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) * o →
    (0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 4) * o ∨ 0 < det3 (x 3 - x 5) (x 1 - x 6) (x 6 - x 4) * o) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i)) ∨
      0 < ⟪cross (A (x 2 - x 5)) (A (x 1 - x 5)), cross (A (x 6 - x 5)) (A (x 1 - x 5))⟫

end TwoWalls

section EdgeViewOfABipyramid

open scoped RealInnerProductSpace

/-- **The heights in the view along an edge of a bipyramid.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`.
A face is visible in a view if its normal has a positive product with the view, and hidden if the product is negative. Suppose that:
* In the view `w = x 6 - x 3` along the edge `36`, the faces `015` and `125` are visible, and `045` is hidden. Then the outline next to this view is the pentagon `0 4 3 2 5`. (In the view `w` itself, `3` and `6` are the same point of the screen.)
* In the view `x 2 - x 3` along the edge `23`, the faces `015` and `016` are visible, and `045` and `046` are hidden. Then the outline next to this view is the quadrilateral `0 5 2 6`.

These conditions do not change if a linear bijection `A` is applied to the solid, and the statement is about all these images, so about every choice of the lengths and angles. The height of a vertex is its product with the view `w`. If the image is not locally Rupert, then:
* `2` is higher than `3`.
* If in the view `x 0 - x 4` the faces `125` and `126` are not hidden and the face `235` is not visible, then `0` is higher than `4`.
* If this is the case, or if the plane of `0`, `2`, `3` separates `4` from `6` (this means that in the view `w` the diagonal `03` of the pentagon passes in front of the diagonal `24`), then the apex `5` is not higher than `0`, and not higher than `2`.

Why: Next to the view `x 2 - x 3` the outline is the quadrilateral `0 5 2 6`. If this outline is never unimodal, then its views have a nonnegative product with each direction `z` for which its four corners turn to the left in the projection along `z`, and a positive product if all four turns are strict.
The direction `w` has this property: The turns at `6` and `2` are strict because `0` and `5` are behind the plane of the face `236`. The turns at `5` and `0` are strict because `0 4 3 2 5` is the outline next to `w`, and `2 5 0` and `5 0 3` are triangles of this pentagon.
So the product of `w` and `x 2 - x 3` is positive, and `2` is higher than `3`. The view `x 0 - x 4` is a limit of views with the outline `0 5 2 6`, too, if the condition in the second item is true. So `0` is higher than `4`.
Now suppose that `5` is higher than `0` or `2`. Tilt the view `w` a little, such that all heights are different. The outline `0 4 3 2 5` is not unimodal, so it has two peaks. `3` is not a peak, because it is lower than `2`, and `0` and `2` are not both peaks, because `5` is not lower than both.
If `4` and `5` are the peaks, both are higher than `0` and `3`. But the diagonal `03` passes in front of the edge `45`, because this edge is on the hidden side of the solid. At the crossing, the point in front is higher, a contradiction.
If `2` and `4` are the peaks, both are higher than `0` and `3`. Then `0` is not higher than `4`, and `03` does not pass in front of `24`.

An example is given by the points `(-2, 3, 3)`, `(-1, 0, -1)`, `(0, 0, -1)`, `(3, -3, 0)`, `(1, 0, 3)`, `(0, 2, 1)`, `(-1, -1, -1)`. It satisfies all conditions, also both in the third item. There `5` is higher than `2`, so this solid is locally Rupert. -/
def HeightsInTheViewAlongAnEdgeOfABipyramid : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    0 < ⟪U 0, x 6 - x 3⟫ → 0 < ⟪U 1, x 6 - x 3⟫ → ⟪U 4, x 6 - x 3⟫ < 0 →
    0 < ⟪U 0, x 2 - x 3⟫ → 0 < ⟪V 0, x 2 - x 3⟫ → ⟪U 4, x 2 - x 3⟫ < 0 → ⟪V 4, x 2 - x 3⟫ < 0 →
    let c := 0 ≤ ⟪U 1, x 0 - x 4⟫ ∧ 0 ≤ ⟪V 1, x 0 - x 4⟫ ∧ ⟪U 2, x 0 - x 4⟫ ≤ 0
    let front := det3 (x 2 - x 0) (x 3 - x 0) (x 4 - x 0) * det3 (x 2 - x 0) (x 3 - x 0) (x 6 - x 0) < 0
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, ¬ IsLocallyRupert (Finset.univ.image fun i => A (x i)) →
      let h := fun i => ⟪A (x 6) - A (x 3), A (x i)⟫
      h 3 < h 2 ∧ (c → h 4 < h 0) ∧ (c ∨ front → h 5 ≤ h 0 ∧ h 5 ≤ h 2)

/-- **Two products at an edge of a bipyramid.** This is the last part of `HeightsInTheViewAlongAnEdgeOfABipyramid` with other names of the vertices: The pentagon is `0 1 2 3 4`, the apexes are `5` and `6`, and the view is along the edge `26`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1`, with the apex `5` and with the apex `6`.
If an image of the solid under a linear bijection is not locally Rupert, then the direction from `6` to `2` has nonnegative products with the directions from `3` to `5` and from `0` to `5`.

Why: The names `0, 1, 2, 3, 4` here are the names `0, 4, 3, 2, 1` there. The two products are the differences of the heights of `3` and `5`, and of `0` and `5`, in the view from `2` to `6`. -/
def ProductsAtAnEdgeOfABipyramid : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    0 < ⟪U 4, x 6 - x 2⟫ → 0 < ⟪U 3, x 6 - x 2⟫ → ⟪U 0, x 6 - x 2⟫ < 0 →
    0 < ⟪U 4, x 3 - x 2⟫ → 0 < ⟪V 4, x 3 - x 2⟫ → ⟪U 0, x 3 - x 2⟫ < 0 → ⟪V 0, x 3 - x 2⟫ < 0 →
    (0 ≤ ⟪U 3, x 0 - x 1⟫ ∧ 0 ≤ ⟪V 3, x 0 - x 1⟫ ∧ ⟪U 2, x 0 - x 1⟫ ≤ 0) ∨
      det3 (x 3 - x 0) (x 2 - x 0) (x 1 - x 0) * det3 (x 3 - x 0) (x 2 - x 0) (x 6 - x 0) < 0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, ¬ IsLocallyRupert (Finset.univ.image fun i => A (x i)) →
      0 ≤ ⟪A (x 2) - A (x 6), A (x 5) - A (x 3)⟫ ∧ 0 ≤ ⟪A (x 2) - A (x 6), A (x 5) - A (x 0)⟫

end EdgeViewOfABipyramid

section AnglesAtAVertexOfABipyramid

open scoped RealInnerProductSpace

/-- **Two angles at a vertex of a bipyramid.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`.
A face is visible in a view if its normal has a positive product with the view, and hidden if the product is negative. Suppose that:
* In the view `x 1 - x 6` along the edge `16`, the face `235` is visible, and `345` and `045` are hidden. Then the outline next to this view is the pentagon `0 1 2 3 5`.
* In the view `x 3 - x 2` along the edge `23`, the faces `045` and `046` are visible, and `015` and `016` are hidden. Then the outline next to this view is the quadrilateral `0 5 3 6`.
* The view `x 0 - x 1` along the edge `01` is a limit of views with the outline `0 5 3 6`: The faces `345` and `346` are not hidden, and `235` and `236` are not visible.
* The plane of `0`, `5`, `6` does not separate `3` from `1`. This means that in these views the edge from `5` to `6` passes in front of the one from `0` to `3`.

These conditions do not change if a linear bijection `A` is applied to the solid, and the statement is about all these images, so about every choice of the lengths and angles. If the image is not locally Rupert, then the plane of `1`, `5`, `6` forms an angle of less than 90 degrees with the face `015` at the edge `15`,
and also with the face `016` at the edge `16`. (Each angle is measured between the face and the half-plane that contains the other apex. In the statement it is the angle between two cross products.) The first four products in the conclusion are used in the proof.

Why: If the outline `0 5 3 6` is never unimodal, then `5` and `6` are at least as high as `0` and `3` in all limits of these views. So the product of `x 0 - x 1` with `x 5 - x 0` and with `x 6 - x 0` is not negative.
The product of `x 6 - x 1` with these limits is positive, because in the projection along `16` the quadrilateral `0 5 3 6` is a part of the pentagon `0 1 2 3 5`, so it turns to the same side at each corner. Therefore in the view along `16`, from `6` to `1`, `1` is higher than `0`, and `2` is higher than `3`.
If `0` were higher than `5`, then `5`, `0`, `1` go up and `2`, `3` go down, so the pentagon would be unimodal. So `5` is at least as high as `0`. The rest is `TwoAnglesFromThreeProducts` for the vectors from `1` to `0`, `5` and `6`.

An example is given by the points `(0, 1, 2)`, `(0, 1, 0)`, `(1, 0, -2)`, `(1, -2, -1)`, `(0, -1, 2)`, `(2, 1, 0)`, `(-1, -2, 2)`. -/
def TwoAnglesAtAVertexOfABipyramid : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    0 < ⟪U 2, x 1 - x 6⟫ → ⟪U 3, x 1 - x 6⟫ < 0 → ⟪U 4, x 1 - x 6⟫ < 0 →
    0 < ⟪U 4, x 3 - x 2⟫ → 0 < ⟪V 4, x 3 - x 2⟫ → ⟪U 0, x 3 - x 2⟫ < 0 → ⟪V 0, x 3 - x 2⟫ < 0 →
    0 ≤ ⟪U 3, x 0 - x 1⟫ → 0 ≤ ⟪V 3, x 0 - x 1⟫ → ⟪U 2, x 0 - x 1⟫ ≤ 0 → ⟪V 2, x 0 - x 1⟫ ≤ 0 →
    0 < det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, ¬ IsLocallyRupert (Finset.univ.image fun i => A (x i)) →
      let y := fun i => A (x i)
      0 ≤ ⟪y 0 - y 1, y 5 - y 0⟫ ∧ 0 ≤ ⟪y 0 - y 1, y 6 - y 0⟫ ∧ 0 ≤ ⟪y 1 - y 6, y 5 - y 0⟫ ∧ 0 < ⟪y 3 - y 2, y 6 - y 1⟫ ∧
      0 < ⟪cross (y 0 - y 1) (y 5 - y 1), cross (y 6 - y 1) (y 5 - y 1)⟫ ∧ 0 < ⟪cross (y 0 - y 1) (y 6 - y 1), cross (y 5 - y 1) (y 6 - y 1)⟫

/-- **Bipyramids that are locally Rupert for every choice of the lengths and angles.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`, as in `BipyramidWithTwoWallsHasAnAcuteAngle` and `TwoAnglesAtAVertexOfABipyramid`. Suppose that it satisfies the hypotheses of both, with the numbers `a` and `b` for the two walls.
(Three of them are not in the list below, because they follow from the others: `a < 1`, the plane of `1`, `5`, `6` does not separate `2` from `3`, and the plane of `0`, `5`, `6` does not separate `1` from `3`.)
Take the vertex `1` as the origin, and the vectors from `1` to `0`, `5`, `6` as a basis. `c`, `d`, `e` are the coordinates of `2`, `3`, `4`. (So a point is on the same side of the plane of `0`, `5`, `6` as `1` if the sum of its coordinates is less than one.) Suppose also that:
* `e 0 * c 1 * (1 - a - c 0 - c 1) < (1 - e 1) * -c 0 * (1 - a)`.
* There is a point on the edge from `3` to `4`, given by `t`, such that the plane of `0`, `5`, `6` does not separate it from `1`, and it is not farther from the plane of the face `015` than the apex `6`. (If `d 2 ≤ 1`, this is true for `t = 0`.)

Then the image of the solid under every linear bijection is locally Rupert.

Why: Suppose that an image is not locally Rupert. We show that the plane of `1`, `5`, `6` satisfies the hypotheses of `PlaneThroughTwoEdgesAtSmallAnglesLocally`. The angle with the face `125` is less than 90 degrees by `BipyramidWithTwoWallsHasAnAcuteAngle`. The angles with `015` and `016` are less than 90 degrees by `TwoAnglesAtAVertexOfABipyramid`.
For the angle with `126`, look at the solid along the edge `16`, and let `α`, `π` be the squares of the lengths of the shadows of the edges `10` and `15`, and `j` the product of these two shadows. By the products in `TwoAnglesAtAVertexOfABipyramid`, `α ≤ j`. In the view of the wall `a`, `4` is at least as high as `5`, and `1` is at least as high as `6`. This gives
`0 ≤ -c 0 * e 0 * α - (-c 0 * (1 - e 1) + (a + c 1 - 1) * e 0) * j + (a + c 1 - 1) * (1 - e 1) * π`. If the angle is not less than 90 degrees, then `c 1 * π ≤ -c 0 * j`, and the three inequalities contradict the condition on `c` and `e`.
It remains to exclude that an edge of the pentagon is perpendicular to the plane and forms angles of at least 90 degrees at both apexes. The edge `23` has a positive product with `x 6 - x 1`. If `04` is perpendicular, the angle at `5` is the one of the triangle with `0`, and it is less than 90 degrees because the foot of `0` on the edge `15` is between `1` and `5`.
If `34` is perpendicular, all its points have the same foot on the line `16`, and for the point given by `t` this foot is closer to `1` than `6`.

An example is given by the points `(0, 1, 2)`, `(0, 1, 0)`, `(1, 0, -2)`, `(1, -2, -1)`, `(0, -1, 2)`, `(2, 1, 0)`, `(-1, -2, 2)`, with `a = 3 / 4`, `b = 2 / 3` and `t = 0`. There `c = (-4/3, 2/3, 1/3)`, `d = (-3/2, 1, 1)`, `e = (1/3, 1/3, 2/3)`. -/
def BipyramidWithTwoWallsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b t : ℝ) (c d e : Fin 3 → ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    -- the two walls
    let w := fun r : ℝ => r • (x 1 - x 5) - (x 2 - x 5)
    0 < b → b < a →
    ⟪U 3, w a⟫ = 0 → ⟪V 3, w a⟫ < 0 → 0 < ⟪U 4, w a⟫ → 0 < ⟪V 4, w a⟫ →
    ⟪V 3, w b⟫ = 0 → 0 < ⟪V 0, w b⟫ → 0 < ⟪V 4, w b⟫ →
    let o := det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
    det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * o < 0 →
    (0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 4) * o ∨ 0 < det3 (x 3 - x 5) (x 1 - x 6) (x 6 - x 4) * o) →
    -- the views along the edges `16`, `23` and `01`
    0 < ⟪U 2, x 1 - x 6⟫ → ⟪U 3, x 1 - x 6⟫ < 0 → ⟪U 4, x 1 - x 6⟫ < 0 →
    0 < ⟪U 4, x 3 - x 2⟫ → 0 < ⟪V 4, x 3 - x 2⟫ → ⟪U 0, x 3 - x 2⟫ < 0 → ⟪V 0, x 3 - x 2⟫ < 0 →
    0 ≤ ⟪U 3, x 0 - x 1⟫ → 0 ≤ ⟪V 3, x 0 - x 1⟫ → ⟪U 2, x 0 - x 1⟫ ≤ 0 → ⟪V 2, x 0 - x 1⟫ ≤ 0 →
    -- the coordinates
    let y := fun p : Fin 3 → ℝ => p 0 • (x 0 - x 1) + p 1 • (x 5 - x 1) + p 2 • (x 6 - x 1)
    x 2 - x 1 = y c → x 3 - x 1 = y d → x 4 - x 1 = y e →
    e 0 * c 1 * (1 - a - c 0 - c 1) < (1 - e 1) * -c 0 * (1 - a) →
    0 ≤ t → t ≤ 1 → (1 - t) * (d 0 + d 1 + d 2) + t * (e 0 + e 1 + e 2) < 1 → (1 - t) * d 2 + t * e 2 ≤ 1 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **A second condition for bipyramids that are locally Rupert for every choice of the lengths and angles.** The solid is the one of `BipyramidWithTwoWallsLocally`, and the numbers `a`, `b`, `t`, `c`, `d`, `e` have the same meaning. Instead of the inequality between `c` and `e` there is a weaker condition. (That inequality says `q < k` in the notation below.
Then `near r m` is never true, so the last two conditions are empty.) The numbers `r` and `m` are the feet of `0` and `5` on the line `16`: `r = 0` or `m = 0` is the point `1`, and `r = 1` or `m = 1` is the point `6`. If the solid is not locally Rupert, and the angle at the edge `16` between the face `126` and the plane `156` is not less than 90 degrees, then `near r m` is true. Suppose that:
* `a < 1` and `c 1 ≤ 1`.
* If `near r m`, then in the view `r • (x 6 - x 1) - (x 0 - x 1)` the faces `235` and `236` are visible, and `345` and `346` are hidden. This view is perpendicular to the edge `16` and in the plane of the face `016`, and the outline next to it is the pentagon `3 5 2 1 6` or the quadrilateral `3 5 1 6`.
* `0 < d 0 + d 1`, or the following: In the view `x 5 - x 2` along the edge `25`, the faces `046` and `346` are visible and `016` is hidden, and the three inequalities at the end are true for all `r`, `m` with `near r m`.

Then the image of the solid under every linear bijection is locally Rupert.

Why: As before, we have to show that the angle with the face `126` is less than 90 degrees. Suppose that it is not. In the view of the second condition, `1` and `6` have the same height, and `5` is lower. `3` is lower than `1`, too: This follows from `α ≤ j` if `0 < d 0 + d 1`. Otherwise it follows from the product of `x 2 - x 5` with `x 6 - x 3`, which is not negative by
`ProductsAtAnEdgeOfABipyramid` with the names of the apexes exchanged. Now tilt the view a little, such that `016` is hidden and `1` is higher than `6`. The outline is `3 5 2 1 6` or `3 5 1 6`, and `6` is lower than `1`, `3` is lower than `6`, and `5` is lower than `2` and `1`. So the view is unimodal, whatever the height of `2` is.

An example is given by the points `(1, 1, 2)`, `(0, -1, 3)`, `(-3, -3, 1)`, `(-2, 0, -1)`, `(2, 0, -1)`, `(-2, 3, 0)`, `(3, -2, -1)`, with `a = 9 / 13`, `b = 1 / 3` and `t = 0`. There `d 0 + d 1 < 0`, and `r` is between 0.21 and 0.24 if `near r m`.
With `(-1, 3, 2)`, `(-2, 1, 0)`, `(-1, -3, -2)`, `(1, -1, 1)`, `(1, 1, 2)`, `(0, 1, 3)`, `(3, -1, -2)`, and `a = 4 / 5`, `b = 3 / 4`, `t = 0`, we have `0 < d 0 + d 1`. Both solids do not satisfy the inequality in `BipyramidWithTwoWallsLocally`. -/
def BipyramidWithTwoWallsAndLowCornerLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b t : ℝ) (c d e : Fin 3 → ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    -- the two walls
    let w := fun r : ℝ => r • (x 1 - x 5) - (x 2 - x 5)
    0 < b → b < a → a < 1 →
    ⟪U 3, w a⟫ = 0 → ⟪V 3, w a⟫ < 0 → 0 < ⟪U 4, w a⟫ → 0 < ⟪V 4, w a⟫ →
    ⟪V 3, w b⟫ = 0 → 0 < ⟪V 0, w b⟫ → 0 < ⟪V 4, w b⟫ →
    let o := det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
    det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * o < 0 →
    (0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 4) * o ∨ 0 < det3 (x 3 - x 5) (x 1 - x 6) (x 6 - x 4) * o) →
    -- the views along the edges `16`, `23` and `01`
    0 < ⟪U 2, x 1 - x 6⟫ → ⟪U 3, x 1 - x 6⟫ < 0 → ⟪U 4, x 1 - x 6⟫ < 0 →
    0 < ⟪U 4, x 3 - x 2⟫ → 0 < ⟪V 4, x 3 - x 2⟫ → ⟪U 0, x 3 - x 2⟫ < 0 → ⟪V 0, x 3 - x 2⟫ < 0 →
    0 ≤ ⟪U 3, x 0 - x 1⟫ → 0 ≤ ⟪V 3, x 0 - x 1⟫ → ⟪U 2, x 0 - x 1⟫ ≤ 0 → ⟪V 2, x 0 - x 1⟫ ≤ 0 →
    -- the coordinates
    let y := fun p : Fin 3 → ℝ => p 0 • (x 0 - x 1) + p 1 • (x 5 - x 1) + p 2 • (x 6 - x 1)
    x 2 - x 1 = y c → x 3 - x 1 = y d → x 4 - x 1 = y e → c 1 ≤ 1 →
    0 ≤ t → t ≤ 1 → (1 - t) * (d 0 + d 1 + d 2) + t * (e 0 + e 1 + e 2) < 1 → (1 - t) * d 2 + t * e 2 ≤ 1 →
    -- the numbers `r` and `m`
    let k := (1 - e 1) * -c 0 * (1 - a) + e 0 * c 1 * (a + c 1 - 1)
    let q := e 0 * c 1 * -c 0
    let g := fun r m : ℝ => c 0 * r + (a + c 1 - 1) * m + c 2
    let near := fun r m : ℝ => 0 < r ∧ r < 1 ∧ m ≤ r ∧ k * (r - m) ≤ (q - k) * (1 - r) ∧ 0 ≤ g r m ∧ c 1 * g r m * (e 0 * r + (e 1 - 1) * m + e 2) ≤ (q - k) * (r * (1 - r))
    (∀ r m, near r m → let v := r • (x 6 - x 1) - (x 0 - x 1); 0 < ⟪U 2, v⟫ ∧ 0 < ⟪V 2, v⟫ ∧ ⟪U 3, v⟫ < 0 ∧ ⟪V 3, v⟫ < 0) →
    (0 < d 0 + d 1 ∨ 0 < ⟪V 4, x 5 - x 2⟫ ∧ 0 < ⟪V 3, x 5 - x 2⟫ ∧ ⟪V 0, x 5 - x 2⟫ < 0 ∧ ∀ r m, near r m →
      let p := m - c 0 * r - c 1 * m - c 2
      let p' := 1 - d 0 * r - d 1 * m - d 2
      0 < p ∧ 0 < p' ∧ (1 - c 1) * (c 1 * d 0 - c 0 * d 1) * -d 0 * (r * (1 - r)) < c 1 * d 1 * (p * p')) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end AnglesAtAVertexOfABipyramid

section WallsInTheOtherOrder

open scoped RealInnerProductSpace

/-- **A bipyramid with two walls in the other order.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`.
As in `BipyramidWithTwoWallsHasAnAcuteAngle`, look at the solid along the views `w r = r • (x 1 - x 5) - (x 2 - x 5)`, which are in the plane of the face `125`. A face is visible if its normal has a positive product with the view, and hidden if the product is negative.
There, `346` was seen from the side at a smaller `r` than `345`. Here the order is the other one. Suppose that `a < b < 1`, and:
* At `w a`, the face `345` is seen from the side. The faces `346` and `016` are visible.
* At `w b`, the face `346` is seen from the side. The face `045` is visible.
* The plane of `1`, `5`, `6` separates `4` from `2` and `3`.

All this does not change if a linear bijection `A` is applied to the solid. The statement is about all these images, so about every choice of the lengths and angles: The image is locally Rupert, or the angle at the edge `15` between the face `125` and the plane `156` is at least 90 degrees.
So the conclusion is the opposite of the one in `BipyramidWithTwoWallsHasAnAcuteAngle`.

Why: Suppose that the image is not locally Rupert. Next to `w a` the outline is the quadrilateral `1 5 3 6`, and the diagonal `56` is in front, so `5` is at least as high as `1` there. Next to `w b` the outline is `1 5 4 6`, and the diagonal `14` is in front, so `1` is at least as high as `5`.
Therefore the view `w t` that is perpendicular to the edge `15` has `a ≤ t ≤ b`. Suppose that the angle is less than 90 degrees. Then `6` is lower than `1` and `5` in this view.
Now compare `3` and `4`. From `a < b` it follows that `4` is closer to the plane of the face `125` than `3`. So the direction from `4` to `3` is `p • (x 2 - x 5) + q • (x 6 - x 5)` plus a multiple of the edge `15`, with positive `p` and `q`. In the view `w t`, `2` is lower than `5`, and `6` is lower than `5`. So `3` is lower than `4`.
Tilt the view a little to the hidden side of the face `125`, such that `5` is higher than `1`. The outline is `1 5 4 3 6`. If `t = a` it can also be `1 5 3 6`, and if `t = b` it can also be `1 5 4 6`. The heights satisfy `6 < 1 < 5` and `3 < 4`. So the view is unimodal, and its top is `5` or `4` or `3`.

An example is given by the points `(1, 1, 0)`, `(-1, 2, 0)`, `(-2, 1, -2)`, `(0, 0, -2)`, `(1, 1, -1)`, `(1, 2, -2)`, `(0, -2, 1)`, with `a = 5 / 6` and `b = 6 / 7`. There the angle is less than 90 degrees, so this solid is locally Rupert. -/
def BipyTwoWallsInOtherOrderHasLargeAngle : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let w := fun r : ℝ => r • (x 1 - x 5) - (x 2 - x 5)
    a < b → b < 1 →
    ⟪U 3, w a⟫ = 0 → 0 < ⟪V 3, w a⟫ → 0 < ⟪V 0, w a⟫ →
    ⟪V 3, w b⟫ = 0 → 0 < ⟪U 4, w b⟫ →
    let o := det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
    det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * o < 0 → 0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) * o →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i)) ∨
      ⟪cross (A (x 2 - x 5)) (A (x 1 - x 5)), cross (A (x 6 - x 5)) (A (x 1 - x 5))⟫ ≤ 0

end WallsInTheOtherOrder

section PerpendicularSide

open scoped RealInnerProductSpace

/-- **A side of the pentagon that is perpendicular to a plane.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`. A face is visible in a view if its normal has a positive product with the view, and hidden if the product is negative. Suppose that:
* In the view `x 2 - x 3` along the side `23`, the faces `015` and `016` are visible, and `045` and `046` are hidden.
* The plane of `0`, `5`, `6` does not have `2` and `3` strictly on the same side.

These conditions do not change if a linear bijection `A` is applied to the solid, and the statement is about all these images, so about every choice of the lengths and angles: The image is locally Rupert, or the side `23` is perpendicular to the plane of `0`, `5`, `6`.

Why: Next to the view `x 2 - x 3` the outline is the quadrilateral `0 6 2 5`, and next to the opposite view `x 3 - x 2` it is `0 5 3 6`. The side `23` crosses the plane of `0`, `5`, `6`. So in the first view the diagonal `02` passes in front of `56`, because `2` is on the side of the viewer, and in the second view `03` passes in front of `56`.
If the image is not locally Rupert, then the diagonal in front has the higher ends. So `0` is at least as high as `5` and `6` in both views. But the views are opposite, so `0`, `5` and `6` have the same height.

An example is given by the points `(-2, 1, -1)`, `(-1, -1, 1)`, `(1, -1, 1)`, `(1, 1, -2)`, `(-1, 2, -2)`, `(-1, -2, -2)`, `(-1, 2, 0)`. There the side `23` is not perpendicular to the plane, so this solid is locally Rupert. -/
def SideOfABipyramidIsPerpendicularToAPlane : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    0 < ⟪U 0, x 2 - x 3⟫ → 0 < ⟪V 0, x 2 - x 3⟫ → ⟪U 4, x 2 - x 3⟫ < 0 → ⟪V 4, x 2 - x 3⟫ < 0 →
    det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) ≤ 0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i)) ∨
      ⟪A (x 2 - x 3), A (x 5 - x 0)⟫ = 0 ∧ ⟪A (x 2 - x 3), A (x 6 - x 0)⟫ = 0

end PerpendicularSide

section ThreeWalls

open scoped RealInnerProductSpace

/-- **A bipyramid with three walls.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`.
As in `BipyTwoWallsInOtherOrderHasLargeAngle`, look at the solid along the views `w r = r • (x 1 - x 5) - (x 2 - x 5)`, which are in the plane of the face `125`. A face is visible if its normal has a positive product with the view, and hidden if the product is negative.
Suppose that `a < b < c < 1`, and:
* The three walls: The face `345` is seen from the side at `w a`, the face `346` at `w b`, and the face `046` at `w c`. Also, `016` is visible at `w a`, and `045` is visible at `w c`.
* In the view `x 0 - x 1` along the side `01`, the faces `235` and `236` are hidden, and `345` is not hidden.
* The plane of `1`, `5`, `6` has `2` and `4` on different sides. The plane of `0`, `5`, `6` has `1` and `3` on the same side.
* An inequality for three ratios. `p` compares the distances of `6` and `0` from the plane of the face `125`. `q` compares the distances of `6` and `2` from the plane of the face `015`. `l` is the number such that `x 0 - l • w c` is on the line `46`. The inequality says that the walls `b` and `c` are not too close to each other.

All this does not change if a linear bijection `A` is applied to the solid. So the solid is locally Rupert for every choice of the lengths and angles.

Why: Suppose that the image is not locally Rupert. By `BipyTwoWallsInOtherOrderHasLargeAngle`, the angle at the edge `15` between the face `125` and the plane `156` is at least 90 degrees, and the view `w t` perpendicular to `15` has `a ≤ t ≤ b`. Now look along this edge.
First, `0` is higher than `6` in the view `x 1 - x 5`. Otherwise we have a contradiction as follows. Next to the view `x 0 - x 1` the outline is the quadrilateral `5 3 6 0` with the diagonal `56` in front. So `5` is at least as high as `0`, and this says that `0` is in the ball with the diameter `15`. Next to `w c` the outline is `1 5 4 6` with the diagonal `14` in front, so `4` is at least as high as `6`.
Because of the angle, `0` is higher than `5` in the view `w t`, by some `W`. The second row says that `(1 - l * p / q) * W` is at least `l * (c - t) ^ 2` times the square of the edge `15`. But `0` is in the ball, so `W` is at most `p / (4 * q)` times this square. This contradicts the inequality.
Second, tilt the view `x 1 - x 5` a little, such that the faces `015` and `125` are hidden. The outline is `1 0 6 3 2` or `1 0 6 2`. Here `1` is higher than `0`, `0` is higher than `6`, and `1` is higher than `2`. So the only possible second peak has the top `3`, and `3` is at least as high as `2` and `6`. But then the edge `26` is visible, so it passes in front of the diagonal `13`, and a point of `26` is higher than a point of `13`. This is a contradiction, because `1` and `3` are at least as high as `2` and `6`. So the view is unimodal.

An example is given by the points `(0, 2, 0)`, `(-1, 0, 3)`, `(0, -2, 1)`, `(1, -1, -1)`, `(-1, 1, -2)`, `(-2, 1, -2)`, `(3, 0, 0)`, with `a = 1 / 3`, `b = 4 / 9`, `c = 25 / 27`. There `p = 51 / 29`, `q = 37 / 29`, `l = 9 / 13`. -/
def BipyramidWithThreeWallsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b c : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let w := fun r : ℝ => r • (x 1 - x 5) - (x 2 - x 5)
    a < b → b < c → c < 1 →
    ⟪U 3, w a⟫ = 0 → 0 < ⟪V 0, w a⟫ → ⟪V 3, w b⟫ = 0 → ⟪V 4, w c⟫ = 0 → 0 < ⟪U 4, w c⟫ →
    ⟪U 2, x 0 - x 1⟫ < 0 → ⟪V 2, x 0 - x 1⟫ < 0 → 0 ≤ ⟪U 3, x 0 - x 1⟫ →
    det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0 →
    0 < det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0) * det3 (x 3 - x 0) (x 5 - x 0) (x 6 - x 0) →
    let p := ⟪U 1, x 6 - x 1⟫ / ⟪U 1, x 0 - x 1⟫
    let q := ⟪U 0, x 6 - x 1⟫ / ⟪U 0, x 2 - x 1⟫
    let l := ⟪V 3, x 0 - x 6⟫ / ⟪V 3, w c⟫
    p * (q - l * p) < 4 * l * (q * (c - b)) ^ 2 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end ThreeWalls

section TwoEdgeViews

open scoped RealInnerProductSpace

/-- **A bipyramid, seen along two edges.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`.
A face is visible if its normal has a positive product with the view, and hidden if the product is negative. Suppose that:
* The hypotheses of `BipyTwoWallsInOtherOrderHasLargeAngle` hold, with the walls `a < b < 1` and the views `w r = r • (x 1 - x 5) - (x 2 - x 5)`. Here `2` and `3` on the same side of the plane of `1`, `5`, `6` is not needed. Instead, `1` and `3` are on the same side of the plane of `0`, `5`, `6`.
* In the view `x 0 - x 1` along the side `01`, the faces `235` and `236` are hidden, and `345` is not hidden.
* In the view `x 4 - x 6` along the edge `46`, the face `235` is visible.
* The view `v = s • (x 6 - x 1) - (x 2 - x 1)` is in the planes of the faces `126` and `346`, and `015` is visible there.
* Four inequalities for the coordinates of `6`, `4` and `3`. The origin is `1`. The letters `m`, `f` and `n` are only used to write the coordinates.

All this does not change if a linear bijection `A` is applied to the solid. So the solid is locally Rupert for every choice of the lengths and angles. In `BipyramidWithThreeWallsLocally` the walls `b` and `c` must not be too close to each other. This is not needed here.

Why: Suppose that the image is not locally Rupert. By `BipyTwoWallsInOtherOrderHasLargeAngle`, the angle at the edge `15` between the face `125` and the plane `156` is at least 90 degrees, and the view `w t` perpendicular to `15` has `a ≤ t ≤ b`.
There are three quadrilateral outlines. In the view `x 0 - x 1`, `5` and `6` are at least as high as `0`. In the views `w b` and `v`, `4` is at least as high as `6`. In the view along `15`, `0` is not higher than `6`, because otherwise the view is unimodal, as in `BipyramidWithThreeWallsLocally`.
Now look along `x 4 - x 6`, with a small tilt such that `346` and `046` are hidden. The outline is the pentagon `0 1 2 3 4`.
First, `4` is higher than `3`. The points `3`, `4`, `6` and the view `w b` are in one plane, so this follows from the row at `w b`.
Second, `4` is higher than `0`. This follows from the row at `x 0 - x 1`, the angle, and the inequality with `(p + 2)`.
Third, `2` is not both at least as high as `1` and at least as high as `3`. Otherwise the row at `v` and the inequality for `α` show that `5` is not higher than `1`. But `5` is higher than `1`: `0` is in the ball with the diameter `15`, and it is not higher than `6` in the view along `15`.
Fourth, `1` is not both at least as high as `0` and at least as high as `2`. Otherwise the angle and the ball contradict the last inequality.
So `4` is the only top, and the view is unimodal.

An example is given by the points `(0, 2, 0)`, `(-1, 0, 3)`, `(0, -2, 2)`, `(1, -1, -1)`, `(-1, 1, -2)`, `(-2, 1, -2)`, `(3, 0, 0)`, with `a = 5 / 9`, `b = 2 / 3`, `s = 3 / 10`. There `p = 47 / 26`, `q = 37 / 26`, `j = 36 / 47`, `e = 78 / 1739`, `α = 20 / 47`, `γ = 33 / 47`. -/
def BipyramidWithTwoEdgeViewsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b s p q m j e f α γ n : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let w := fun r : ℝ => r • (x 1 - x 5) - (x 2 - x 5)
    let v := s • (x 6 - x 1) - (x 2 - x 1)
    a < b → b < 1 →
    ⟪U 3, w a⟫ = 0 → 0 < ⟪V 3, w a⟫ → 0 < ⟪V 0, w a⟫ → ⟪V 3, w b⟫ = 0 → 0 < ⟪U 4, w b⟫ →
    det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5) < 0 →
    0 < det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0) * det3 (x 3 - x 0) (x 5 - x 0) (x 6 - x 0) →
    ⟪U 2, x 0 - x 1⟫ < 0 → ⟪V 2, x 0 - x 1⟫ < 0 → 0 ≤ ⟪U 3, x 0 - x 1⟫ → 0 < ⟪U 2, x 4 - x 6⟫ →
    ⟪V 3, v⟫ = 0 → 0 < ⟪U 0, v⟫ →
    x 6 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) - m • (x 5 - x 1) →
    x 4 - x 6 = f • (x 5 - x 1) - j • (x 6 - x 1) - (e * q) • (x 2 - x 1) →
    x 3 - x 1 = α • (x 6 - x 1) + γ • (x 2 - x 1) + n • (x 5 - x 1) →
    0 < j - (p - 1) * e → (1 - (j + e)) * (p + 2) * (j + e) ^ 2 ≤ (j - (p - 1) * e) ^ 2 → (1 - γ) * s ≤ α → p * (p - 1) * e ≤ q * (1 - b) * (j - (p - 1) * e) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end TwoEdgeViews

section FourWalls

open scoped RealInnerProductSpace

/-- **A bipyramid with four walls.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`.
As in `BipyramidWithThreeWallsLocally`, look at the solid along the views `w r = r • (x 1 - x 5) - (x 2 - x 5)`, which are in the plane of the face `125`. A face is visible if its normal has a positive product with the view, and hidden if the product is negative.
Suppose that `a < b < c < 1`, and:
* The face `345` is seen from the side at `w a`, and the face `346` at `w b`. The face `016` is visible at `w b`, and `045` is visible at `w c`. (In `BipyramidWithThreeWallsLocally`, `016` had to be visible at `w a`, too. Here its wall can be anywhere before `b`.)
* The plane of `1`, `5`, `6` separates `4` from `2` and `3`.
* `p`, `q`, `m` are the coordinates of `6`: `x 6 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + m • (x 1 - x 5)`.
* The point `x 0 - l • w c` is on the line `46`, and `l` is positive. (So `046` is seen from the side at `w c`.)
* There is a number `ρ ≥ 0` with the following property. The view `v = (x 0 - x 1) + ρ • (x 5 - x 1)` is in the plane of the face `015`, and it is the view along the side `01` if `ρ = 0`. The faces `235` and `236` are hidden there, `345` is not hidden, and the plane of `0`, `5`, `6` has `1` and `3` on the same side.
  Or `235` and `236` are not hidden there, and the plane of `0`, `5`, `6` has `1` and `2` on the same side.
* An inequality with two variables `t` and `z`, on a polygon. It is linear in `ρ` and quadratic in `t` and `z`. It is true, for example, if `p * (q - l * p) * (1 + ρ) ^ 2 ≤ 4 * l * (q * (c - b)) ^ 2`.

All this does not change if a linear bijection `A` is applied to the solid. So the solid is locally Rupert for every choice of the lengths and angles.

Why: Suppose that the image is not locally Rupert. Let `w t` be the view perpendicular to the edge `15`. As in `BipyTwoWallsInOtherOrderHasLargeAngle`, `1` is at least as high as `5` at `w b`, and this gives `t ≤ b`. So `1` is higher than `2` in the view along the edge `15`.
First, tilt this view a little, such that the faces `015` and `125` are hidden. The outline is `1 0 6 3 2` or `1 0 6 2`. In the first case the edge `26` is visible. It passes in front of the diagonals `13` and `03`, so the ends of such a diagonal are not both higher than `2` and `6`. If `0` is higher than `6`, or at least as high as `1`, then it follows that the view is unimodal.
(If `0` and `1` have the same height, then choose the tilt such that `0` is higher.) So `0` is lower than `1`, and `6` is at least as high as `0`.
Second, `p` is larger than `1`, because `016` is visible at `w b`. With the heights of the first step it follows that `016` is visible at `w t`, too. Now the proof of `BipyTwoWallsInOtherOrderHasLargeAngle` works: `a ≤ t`, and the angle at the edge `15` between the face `125` and the plane `156` is at least 90 degrees.
Third, there are two more quadrilateral outlines. Next to `w c` it is `1 5 4 6` with the diagonal `14` in front, so `1` and `4` are at least as high as `6`. Next to `v` it is `5 3 6 0` or `5 2 6 0` with the diagonal `56` in front, so `5` is at least as high as `0`. Let `z` be the height of `1` above `0` in the view along `15`, divided by the height of `1` above `5`.
In the view `w t`, `0` is higher than `1` by some `W`. The angle and the heights at `w c` say that `W` is large. The heights at `v` say that `0` is in a ball, so `W` is small. Together this contradicts the inequality at `t` and `z`.

An example with small numbers is given by the points `(1, 1, -5)`, `(1, 0, 0)`, `(-5, 1, -1)`, `(-4, 1, -4)`, `(-2, -2, -5)`, `(-2, -3, -4)`, `(-2, 4, -5)`, with `a = 1 / 13`, `b = 3 / 11`, `c = 3 / 4`, `p = 4 / 3`, `q = 17 / 21`, `m = 13 / 21`, `l = 4 / 7`, `k = 1 / 3`, `ρ = 0`.
There `016` is hidden at `w a`, and `235` and `236` are visible at `v`. So `BipyramidWithThreeWallsLocally` can't be used with these names of the vertices. -/
def BipyramidWithFourWallsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b c p q m l k ρ : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let w := fun r : ℝ => r • (x 1 - x 5) - (x 2 - x 5)
    a < b → b < c → c < 1 →
    ⟪U 3, w a⟫ = 0 → ⟪V 3, w b⟫ = 0 → 0 < ⟪V 0, w b⟫ → 0 < ⟪U 4, w c⟫ →
    let o := det3 (x 2 - x 5) (x 1 - x 5) (x 6 - x 5)
    det3 (x 4 - x 5) (x 1 - x 5) (x 6 - x 5) * o < 0 → 0 < det3 (x 3 - x 5) (x 1 - x 5) (x 6 - x 5) * o →
    x 6 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + m • (x 1 - x 5) →
    0 < l → x 0 - x 6 = l • w c + k • (x 4 - x 6) →
    let v := (x 0 - x 1) + ρ • (x 5 - x 1)
    let e := det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0)
    0 ≤ ρ →
    (⟪U 2, v⟫ < 0 ∧ ⟪V 2, v⟫ < 0 ∧ 0 ≤ ⟪U 3, v⟫ ∧ 0 < e * det3 (x 3 - x 0) (x 5 - x 0) (x 6 - x 0)) ∨
      (0 ≤ ⟪U 2, v⟫ ∧ 0 ≤ ⟪V 2, v⟫ ∧ 0 < e * det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0)) →
    (∀ t z, a ≤ t → t ≤ b → 0 < z → z < 1 →
      let n := m - q * (1 - t)
      (p - 1) * z ≤ n → n ≤ p * z →
      p * (q - l * p) * ((1 - z) * (z + ρ)) ≤ q ^ 2 * (l * (c - t) ^ 2 + (c - t) * (n - (p - 1) * z))) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end FourWalls

section SectionOfABipyramid

/-! ## A cap that is not beyond the middle corner

The solid is a tetrahedron with three caps with the labels of the section above: the hub `0`, the base `123`, the caps `4` on `012`, `5` on `023` and `6` on `013`, and the numbers of the caps of
`IsCapWithNumbers`. -/

open scoped RealInnerProductSpace

/-- **A side of the pentagon that crosses a plane.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`. A face is visible in a view if its normal has a positive product with the view, and hidden if the product is negative. Suppose that:
* In the view `x 2 - x 3` along the side `23`, the faces `015` and `016` are visible, and `045` and `046` are hidden.
* The plane of `0`, `5`, `6` does not have `2` and `3` strictly on the same side.

Then the solid is locally Rupert. A linear bijection `A` does not change the hypotheses, so this is true for every choice of the lengths and angles. These are the hypotheses of `SideOfABipyramidIsPerpendicularToAPlane`. The exception in that statement, a side that is perpendicular to the plane, is not needed.

For example, `RegularPentagonalBipyramidLocally`. There the side `23` is perpendicular to the plane of `0`, `5`, `6`.

Why: Suppose that the solid is not locally Rupert. Then the side `23` is perpendicular to the plane, by `SideOfABipyramidIsPerpendicularToAPlane`. It meets the plane in a point `M`, and the plane cuts the solid in the quadrilateral `0 5 M 6`.
* The angles of this quadrilateral at `5` and `6` are at least 90 degrees. Otherwise tilt the view `x 2 - x 3` such that `235` and `236` are hidden and `5` is higher than `0`. The outline is `0 5 2 6`, with the top `2`, and `0` is lower than `5`. That is unimodal. (If `2` is in the plane, use the opposite view.)
* Now take the views in the plane where all faces at `5` are visible and all faces at `6` are hidden. The outline is the pentagon, and `2` and `3` have the same height. By `PentagonNextToPerpSideHasTwoPeaks`, `1` and `4` are both not higher than `0` and `2`, or both not lower. If both cases occur, then all five have the same height in some view between, and the outline is flat. So it is always the same case. Exchange `5` and `6` if necessary, so that it is the first case.
* The segment `14` crosses the plane in a point `K` inside the quadrilateral, and `K` is not higher than `0` and `M` in all these views. At an end of this set of views the direction is `M → 5`, `6 → 0` or `6 → M`. There it follows from the two angles that `K` is higher than `M`, higher than `M`, or higher than `0`. This is a contradiction. -/
def BipyramidWithSideAcrossPlaneLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    0 < ⟪U 0, x 2 - x 3⟫ → 0 < ⟪V 0, x 2 - x 3⟫ → ⟪U 4, x 2 - x 3⟫ < 0 → ⟪V 4, x 2 - x 3⟫ < 0 →
    det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) ≤ 0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **A bipyramid with two views at a vertex of the pentagon.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`. A face is visible in a view if its normal has a positive product with the view, and hidden if the product is negative. Suppose that:
* The plane of `0`, `5`, `6` separates `1` and `2` from `3` and `4`.
* There is a view `r • (x 6 - x 0) - (x 1 - x 0)` with `r > 0`, in the plane of the face `016`, such that `235` is seen from the side, `236` is hidden, and `346` and `045` are visible.
* In the view `x 6 - x 0`, the faces `235` and `345` are visible.
* The same is true if the pentagon is read in the other direction and the apexes are exchanged: There is a view `t • (x 5 - x 0) - (x 4 - x 0)` with `t > 0`, in the plane of the face `045`, such that `236` is seen from the side, `235` is hidden, and `125` and `016` are visible. In the view `x 5 - x 0`, the faces `236` and `126` are visible.

Then the solid is locally Rupert, and so is every image of it under a linear bijection.

The condition that `345` is visible in the view `x 6 - x 0` does not follow from the others, and neither does its mirror image. The proof needs both: Without them the outline in this view can have one more corner, `3`, and two peaks. Nothing is said here about these solids.

An example is given by the points `(0, 0, 0)`, `(0, 3, 0)`, `(2, 1, 1)`, `(1, -1, 3)`, `(1, -2, 1)`, `(3, 0, 0)`, `(0, 0, 3)`, with `r = 1 / 3` and `t = 1 / 6`.

Why: Put the vertex `0` at the origin, and write `p`, `q`, `e`, `c` for the vertices `5`, `6`, `1`, `4`. Suppose that the solid is not locally Rupert. All views are in the plane of `016`, or close to it.
* `e · q ≥ r (q · q) > 0`. Otherwise the outline `5 3 6 0`, for a slightly smaller `r`, is unimodal.
* `p · q ≤ c · q` and `c · q > 0`. Otherwise look from `6` to `0`. The outline is `4 0 1 5` or `4 0 1 2 5`, and it is unimodal.
* Let `s = (e · q) / (q · q)`, so that `0` and `6` have the same height in the view `s q - e`. Then `s < 1`, and `e · p ≤ s (p · q)`. Otherwise the outline next to this view is `5 2 6 0` or `5 2 3 6 0`, and it is unimodal.

The second fact for the other direction of the pentagon is `p · q ≤ e · p` and `e · p > 0`. So `0 < e · p ≤ s (p · q) < p · q ≤ e · p`, a contradiction. -/
def BipyramidWithTwoViewsAtVertexLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (r t : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let o := fun i => det3 (x 5 - x 0) (x 6 - x 0) (x i - x 0)
    0 < o 1 * o 2 → 0 < o 4 * o 3 →
    let v := r • (x 6 - x 0) - (x 1 - x 0)
    0 < r → ⟪U 2, v⟫ = 0 → ⟪V 2, v⟫ < 0 → 0 < ⟪V 3, v⟫ → 0 < ⟪U 4, v⟫ → 0 < ⟪U 2, x 6 - x 0⟫ → 0 < ⟪U 3, x 6 - x 0⟫ →
    let w := t • (x 5 - x 0) - (x 4 - x 0)
    0 < t → ⟪V 2, w⟫ = 0 → ⟪U 2, w⟫ < 0 → 0 < ⟪U 1, w⟫ → 0 < ⟪V 0, w⟫ → 0 < ⟪V 2, x 5 - x 0⟫ → 0 < ⟪V 1, x 5 - x 0⟫ →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end SectionOfABipyramid

section ViewAlongAnApexEdge

open scoped RealInnerProductSpace

/-- **A bipyramid and the view along an edge at an apex.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`. A face is visible in a view if its normal has a positive product with the view, and hidden if the product is negative. Suppose that:
* There is a view `v` in which the four faces at the vertex `1` are hidden, and the faces at the sides `23` and `40` are visible. Then the outline is `0 5 2 6`. The plane of `0`, `5`, `6` has `1` and `2` strictly on the same side. This means that the diagonal `56` passes in front of `02`.
* There is a view `(x 3 - x 2) - m • (x 6 - x 2)` with `m > 0` that is a limit of views with this outline: No face at `1` is visible, and no face at `23` and `40` is hidden.
* There is a view `(x 2 - x 1) + a • (x 5 - x 1)` with `a ≥ 0` that is a limit of views with this outline.
* In the view `x 6 - x 2` along the edge `26`, the face `015` is visible, and `345` is hidden.

Then the solid is locally Rupert, and so is every image of it under a linear bijection.

For the two limits only the signs are assumed that do not follow from the position of the faces. Nothing is said about the views `x 3 - x 2` (`m = 0`) and `x 5 - x 1` (without `x 2 - x 1`). If such a view is a limit of views with the outline `0 5 2 6`, and the faces at the side `40` are visible in it, then a view close to it satisfies the condition above.

An example is given by the points `(1, -1, 0)`, `(-2, -2, -1)`, `(-2, 0, 0)`, `(0, 1, 1)`, `(1, 1, 1)`, `(1, -1, 1)`, `(-1, 0, -1)`, with `v = (1, 2, 1)`, `m = 1 / 4` and `a = 0`.

Why: Suppose that the solid is not locally Rupert. In a view with the outline `0 5 2 6` and `56` in front, `5` and `6` are not lower than `0` and `2`. (Otherwise the outline is unimodal.) This is true for limits of such views, too. So `x 6 - x 2` has products `≥ 0` with the two limits. Now look along the edge `26`, and measure heights from the point where `2` and `6` are.
* From the first limit it follows that `3` is higher than `2`.
* From the second limit it follows that `1` is not higher than both `2` and `5`.
* The face `045` is visible, and `x 4 - x 2 = α • (x 6 - x 2) + β • (x 3 - x 2) + γ • (x 5 - x 2)` with `α > 0`, `β ≥ 0`, `0 < γ < 1` and `β + γ > 1`. This follows from the faces and from the first limit. The height of `x 6 - x 2` is positive. If `4` is not higher than `3` and `5`, then the equation shows first that its height is negative, and then that it is positive. So `4` is higher than `3` or `5`.

Tilt the view such that `2` is a corner of the outline and `6` is not, and such that `2` is higher than `1` if they had the same height. The outline is `2 3 4 5 1`. The vertex `2` is not a peak, because `3` is higher, and `1` is not a peak, because `2` or `5` is higher. The vertex `4` is higher than `3` or `5`, so only one of `3`, `4`, `5` is a peak. That is unimodal. -/
def BipyramidWithViewAlongApexEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (v : ℝ³) (m a : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let o := fun i => det3 (x 5 - x 0) (x 6 - x 0) (x i - x 0)
    0 < o 1 * o 2 →
    ⟪U 0, v⟫ < 0 → ⟪V 0, v⟫ < 0 → ⟪U 1, v⟫ < 0 → ⟪V 1, v⟫ < 0 → 0 < ⟪U 2, v⟫ → 0 < ⟪V 2, v⟫ → 0 < ⟪U 4, v⟫ → 0 < ⟪V 4, v⟫ →
    let u := (x 3 - x 2) - m • (x 6 - x 2)
    0 < m → ⟪U 0, u⟫ ≤ 0 → ⟪V 0, u⟫ ≤ 0 → ⟪U 1, u⟫ ≤ 0 → 0 ≤ ⟪U 4, u⟫ → 0 ≤ ⟪V 4, u⟫ →
    let w := (x 2 - x 1) + a • (x 5 - x 1)
    0 ≤ a → 0 ≤ ⟪V 2, w⟫ → 0 ≤ ⟪U 4, w⟫ → 0 ≤ ⟪V 4, w⟫ →
    0 < ⟪U 0, x 6 - x 2⟫ → ⟪U 3, x 6 - x 2⟫ < 0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **A bipyramid with three views at a side of the pentagon.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`. A face is visible in a view if its normal has a positive product with the view, and hidden if the product is negative. Suppose that:
* There is a view `v` in which the four faces at the vertex `0` are hidden, and the faces at the sides `12` and `34` are visible. Then the outline is `4 5 1 6`. The plane of `1`, `5`, `6` has `0` and `4` strictly on the same side. This means that the diagonal `56` passes in front of `41`.
* There is a view `(x 1 - x 0) + c • (x 6 - x 0)` with `c ≥ 0`, in the plane of the face `016`, that is a limit of views with this outline: `125`, `345` and `346` are not hidden in it. (The other signs follow.)
* In the view `x 5 - x 1`, the faces `236` and `046` are visible.

Then the solid is locally Rupert, and so is every image of it under a linear bijection.

An example is given by the points `(-2, -1, -2)`, `(-1, -2, -1)`, `(1, -2, 0)`, `(1, 0, 1)`, `(0, 1, 0)`, `(0, 0, 1)`, `(0, 0, -2)`, with `v = (3, -1, 2)` and `c = 0`.

Why: Suppose that the solid is not locally Rupert. If the outline of a view is a quadrilateral, then the ends of the diagonal in front are not lower than the two other corners. (Otherwise the outline is unimodal.) This is true for limits of such views, too. Write `p`, `q`, `e` for the vertices `5`, `6`, `0`, and put the vertex `1` at the origin.
* The view `p` is a limit of views with the outline `0 1 2 6`. There `02` passes in front of `16`, because `16` is an edge between two hidden faces. So `(e - q) · p ≥ 0`.
* The view `p - y e` is a limit of views with this outline, too, if `y > 0` is small. So `e · (p - y e) ≥ 0`, and `e · p > 0`.
* In the view `-e + c (q - e)` the vertex `5` is not lower than `1`. So `-(e · p) - c ((e - q) · p) ≥ 0`.

These three inequalities contradict each other. -/
def BipyramidWithThreeViewsAtSideLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (v : ℝ³) (c : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let o := fun i => det3 (x 5 - x 1) (x 6 - x 1) (x i - x 1)
    0 < o 0 * o 4 →
    ⟪U 4, v⟫ < 0 → ⟪V 4, v⟫ < 0 → ⟪U 0, v⟫ < 0 → ⟪V 0, v⟫ < 0 → 0 < ⟪U 1, v⟫ → 0 < ⟪V 1, v⟫ → 0 < ⟪U 3, v⟫ → 0 < ⟪V 3, v⟫ →
    let w := (x 1 - x 0) + c • (x 6 - x 0)
    0 ≤ c → 0 ≤ ⟪U 1, w⟫ → 0 ≤ ⟪U 3, w⟫ → 0 ≤ ⟪V 3, w⟫ →
    0 < ⟪V 2, x 5 - x 1⟫ → 0 < ⟪V 4, x 5 - x 1⟫ →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end ViewAlongAnApexEdge

section CentersOfABipyramid

open scoped RealInnerProductSpace

/-- **Quadrilateral outlines on both sides of a vertex of the pentagon.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`. Suppose that:
* The plane of `0`, `5`, `6` separates `1` and `2` from `3` and `4`.
* There is a view with the outline `3 5 0 6` (the neighbors of `4`), and there is a view with the outline `0 5 2 6` (the neighbors of `1`).
* `⟪V 0, x 2 - x 3⟫ < 0`: The vertex `2` has a larger distance than `3` from the plane of the face `016`.

Then one of the two views in `BipyramidWithTwoViewsAtVertexLocally` exists: There is a view `r • (x 6 - x 0) - (x 1 - x 0)` with `r > 0`, in the plane of the face `016`, such that `235` is seen from the side, `236` is hidden, and `346` and `045` are visible. Or there is a view `t • (x 5 - x 0) - (x 4 - x 0)` with `t > 0`, in the plane of the face `045`, such that `236` is seen from the side, `235` is hidden, and `125` and `016` are visible.

No length and no angle occurs in this statement. An example is given by the points `(5, 1, 3)`, `(2, 3, 3)`, `(-2, 1, 0)`, `(-1, -1, -3)`, `(2, -2, 0)`, `(0, 0, 6)`, `(0, 0, -6)`. Here the first view exists and the second one does not.

Why: Put the vertex `0` at the origin, and write `p`, `q`, `e`, `c` for the vertices `5`, `6`, `1`, `4`. In the view `w` with the outline `3 5 0 6`, all faces at `4` are hidden and all others are visible (or the other way round in the opposite view). So `w = e - h p - k q` with `h, k > 0`, up to a positive factor.
* The normal `U 2` has a positive product with `q`. Otherwise it follows from the sign of `⟪V 0, x 2 - x 3⟫` that `235` and `236` cannot both be visible in the view `w`. So there is a number `r > 0` such that `235` is seen from the side in the view `r q - e`. The faces `236` and `346` have the correct signs in this view.
* If `045` is visible in the view `r q - e`, then this is the first view. Otherwise `⟪U 4, x 3 - x 2⟫ < 0`. This is the third condition for the other direction of the pentagon, with the apexes exchanged. So there is a number `t > 0` such that `236` is seen from the side in the view `t p - c`, and `235` and `125` have the correct signs. The face `016` is visible in it, because `045` is not visible in the first view. -/
def OutlinesOnBothSidesOfAVertexGiveAView : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let o := fun i => det3 (x 5 - x 0) (x 6 - x 0) (x i - x 0)
    0 < o 1 * o 2 → 0 < o 4 * o 3 →
    (∃ u, HasOutline x u ![3, 5, 0, 6]) → (∃ u, HasOutline x u ![0, 5, 2, 6]) →
    ⟪V 0, x 2 - x 3⟫ < 0 →
    (∃ r : ℝ, 0 < r ∧ let v := r • (x 6 - x 0) - (x 1 - x 0)
      ⟪U 2, v⟫ = 0 ∧ ⟪V 2, v⟫ < 0 ∧ 0 < ⟪V 3, v⟫ ∧ 0 < ⟪U 4, v⟫) ∨
    (∃ t : ℝ, 0 < t ∧ let w := t • (x 5 - x 0) - (x 4 - x 0)
      ⟪V 2, w⟫ = 0 ∧ ⟪U 2, w⟫ < 0 ∧ 0 < ⟪U 1, w⟫ ∧ 0 < ⟪V 0, w⟫)

/-- **Exactly two quadrilateral outlines around vertices of the pentagon.** The solid is a bipyramid over a pentagon `y 0`, `y 1`, `y 2`, `y 3`, `y 4` with the apexes `x 5` and `x 6`. The indices are numbers modulo 5. `U i` and `V i` are the outer normals of the faces at the side from `y i` to `y (i + 1)`, with the apex `x 5` and with the apex `x 6`. Suppose that for every `k`:
* The plane of `y k`, `x 5`, `x 6` separates `y (k + 1)` and `y (k + 2)` from `y (k + 3)` and `y (k + 4)`.
* One of the four faces at the two sides of the pentagon at `y k` has the wrong order of distances: Of the two vertices `y (k + 2)` and `y (k + 3)`, the one that is next to the side has the larger distance.
* None of the four views at `y k` in `OutlinesOnBothSidesOfAVertexGiveAView` exists. (There are two views in that statement, and two more if the apexes are exchanged.)

Then there are two neighbors `y k` and `y (k + 1)` in the pentagon such that the outline `y (j - 1)`, `x 5`, `y (j + 1)`, `x 6` occurs in a view for `j = k` and for `j = k + 1`, and for no other `j`.

No length and no angle occurs in this statement. An example is given by the pentagon `(1, -1, -1)`, `(1, 3, 0)`, `(-2, 5, 0)`, `(-2, 0, 4)`, `(0, -2, -4)` and the apexes `(0, 0, 6)`, `(0, 0, -6)`.

Why: The outline occurs for at least two numbers `j`, by `BipyramidHasQuadrilateralShadows`. It does not occur for both `k - 1` and `k + 1`, by `OutlinesOnBothSidesOfAVertexGiveAView`. Two different numbers modulo 5 have the difference 1 or 2. So any two of these numbers are neighbors, and three numbers modulo 5 are not all neighbors of each other. -/
def BipyramidHasTwoNeighboringQuadOutlines : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    (∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} (U i)) →
    (∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} (V i)) →
    let y := fun i : Fin 5 => x (Fin.castAdd 2 i)
    let o := fun k i => det3 (x 5 - y k) (x 6 - y k) (y i - y k)
    (∀ k, 0 < o k (k + 1) * o k (k + 2) ∧ 0 < o k (k + 4) * o k (k + 3)) →
    (∀ k, ⟪V k, y (k + 2) - y (k + 3)⟫ < 0 ∨ ⟪U k, y (k + 2) - y (k + 3)⟫ < 0 ∨ 0 < ⟪V (k + 4), y (k + 2) - y (k + 3)⟫ ∨ 0 < ⟪U (k + 4), y (k + 2) - y (k + 3)⟫) →
    (∀ k, ∀ r : ℝ, 0 < r →
      let v := r • (x 6 - y k) - (y (k + 1) - y k)
      let v' := r • (x 5 - y k) - (y (k + 1) - y k)
      let w := r • (x 6 - y k) - (y (k + 4) - y k)
      let w' := r • (x 5 - y k) - (y (k + 4) - y k)
      ¬ (⟪U (k + 2), v⟫ = 0 ∧ ⟪V (k + 2), v⟫ < 0 ∧ 0 < ⟪V (k + 3), v⟫ ∧ 0 < ⟪U (k + 4), v⟫) ∧
      ¬ (⟪V (k + 2), v'⟫ = 0 ∧ ⟪U (k + 2), v'⟫ < 0 ∧ 0 < ⟪U (k + 3), v'⟫ ∧ 0 < ⟪V (k + 4), v'⟫) ∧
      ¬ (⟪U (k + 2), w⟫ = 0 ∧ ⟪V (k + 2), w⟫ < 0 ∧ 0 < ⟪V (k + 1), w⟫ ∧ 0 < ⟪U k, w⟫) ∧
      ¬ (⟪V (k + 2), w'⟫ = 0 ∧ ⟪U (k + 2), w'⟫ < 0 ∧ 0 < ⟪U (k + 1), w'⟫ ∧ 0 < ⟪V k, w'⟫)) →
    ∃ k : Fin 5, ∀ j : Fin 5, (∃ u, HasOutline x u ![Fin.castAdd 2 (j - 1), 5, Fin.castAdd 2 (j + 1), 6]) ↔ j = k ∨ j = k + 1

end CentersOfABipyramid

section OneBalancedVertex

open scoped RealInnerProductSpace

/-- **Two quadrilateral outlines with a common diagonal, and no lengths or angles.** The solid has any number of vertices. The outline of the view `v` is the quadrilateral `a p b q`, and the outline of the view `w` is `c p d q`. So `p q` is a diagonal of both. The plane through `p` and `q` that contains the direction of a view divides the other vertices into two sides. On the screen, this is the line through `p` and `q`. Suppose that:
* In the view `v`, `a` and `c` are on one side of the line, and `b` and `d` are on the other side.
* In the view `w`, `a` and `d` are on one side of the line, and `b` and `c` are on the other side.

Points on the line are allowed on both sides. Then the solid is locally Rupert, and so is every image of it under a linear bijection.

In the statement, the sign of `s u i` is the side of the vertex `i` in the view `u`.

An example is given by the points `(1, 0, 0)`, `(0, -3, -1)`, `(-1, -2, 2)`, `(0, 1, 1)`, `(1, 2, 0)`, `(0, 0, 3)`, `(0, 0, -3)` with the numbers `0` to `6`, where `a`, `b`, `c`, `d`, `p`, `q` are `1`, `3`, `4`, `2`, `5`, `6`, and `v = (1, 2, 0)`, `w = (1, -3, -2)`. The points `4` and `2` are on the line in the view `v`.

Why: Use `TwoOutlinesWithOppositeTurnsLocally`. Replace `v` and `w` by the opposite views, if necessary, such that `a p b q` in the view `v` and `c p d q` in the view `w` are counterclockwise. In the view `v`, the points `c` and `d` are in the convex quadrilateral `a p b q`, on the sides of `a` and `b`. So the path `c p d q` does not turn to the right in the view `v`. In the view `w`, `b` and `a` are in the quadrilateral `c p d q`, on the sides of `c` and `d`. So the path `b p a q` does not turn to the right in the view `w`, and `a p b q` does not turn to the left. Therefore the views `v` and `-w` satisfy the conditions for the two outlines. -/
def TwoQuadrilateralsCommonDiagonalLocally : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (a b c d p q : Fin n) (v w : ℝ³), Function.Injective ![a, p, b, q] → Function.Injective ![c, p, d, q] →
    HasOutline x v ![a, p, b, q] → HasOutline x w ![c, p, d, q] →
    let s := fun (u : ℝ³) (i : Fin n) => det3 (x q - x p) (x i - x p) u
    0 ≤ s v a * s v c → 0 ≤ s v b * s v d → 0 ≤ s w c * s w b → 0 ≤ s w d * s w a →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **A quadrilateral outline next to a wide angle.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. The pentagon does not have to be flat. Suppose that the plane of `1`, `5`, `6` does not have `0` and `4` strictly on the same side. This means: In the projection along the line `56`, this line is a point, and the angle at this point from `1` over `0` to `4` is at least 180 degrees. Then at least one of the two neighbors of `0` in the pentagon has a view in which its four neighbors are the outline:
* There is a view with the outline `0 5 2 6`, around `1`.
* Or there is a view with the outline `3 5 0 6`, around `4`, and its direction is the line from `4` to a point between `5` and `6`.

The labels can be reversed. So if there is no such outline around `4`, then the view around `1` can be chosen along a line from `1` to a point between `5` and `6`.

Without the wide angle this is false: For the points `(1, -1, 0)`, `(2, 0, 0)`, `(1, 3, -2)`, `(-1, 0, 0)`, `(-1, -2, -1)`, `(0, 0, 1)`, `(0, 0, -3)` there are such outlines around `2` and `3` only.

An example with an angle of exactly 180 degrees is given by the points `(1, 2, 0)`, `(1, 3, 0)`, `(0, 2, 0)`, `(-2, -2, 1)`, `(-1, -3, -2)`, `(0, 0, 2)`, `(0, 0, -2)`.

Why: Divide the normals of the faces by their products with `x 5 - x 6`, up to the sign. Then the difference of the normals of two neighboring faces is a positive multiple of a determinant with the vertex between them. The vertices `1`, `2`, `3`, `4` are in this order in an angle of at most 180 degrees. So for the faces at the sides `01`, `12` the conditions for a view in the plane of `4`, `5`, `6` follow from those for the opposite side `23`. These say that the line `23` meets the plane of `4`, `5`, `6` on the other side of the line `56` than `4`. The same is true for `1` with the plane of `1`, `5`, `6`. Suppose that both conditions are false. In the view along the edge `23`, the two faces at this edge are seen from the side, the faces at the edges `12` and `01` are on one side of the outline, and those at `34` and `40` are on the other side. Tilt the view such that both faces at `23` become visible, or both hidden. One of these views has the outline around `1`, and the other one has the outline around `4`. -/
def BipyramidHasQuadOutlineNextToWideAngle : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let o := fun k i => det3 (x 5 - x k) (x 6 - x k) (x i - x k)
    o 1 0 * o 1 4 ≤ 0 →
    (∃ u, HasOutline x u ![0, 5, 2, 6]) ∨ ∃ s : ℝ, 0 < s ∧ s < 1 ∧ HasOutline x (x 4 - (s • x 5 + (1 - s) • x 6)) ![3, 5, 0, 6]

/-- **An edge next to a wide angle.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. The pentagon does not have to be flat. Suppose that:
* The plane of `0`, `5`, `6` does not have `1` and `2` strictly on the same side. So it meets the edge `12`. In the projection along the line `56`, this line is a point, and the angle at this point from `0` over `1` to `2` is at least 180 degrees.
* The plane that contains the line `56` and is parallel to the edge `12` does not separate `4` strictly from this edge.

Then the solid is locally Rupert, and so is every image of it under a linear bijection. No length and no angle in space occurs in this statement, and no view has to be found.

An example is given by the points `(0, 1, -2)`, `(-2, -1, 2)`, `(1, -2, 1)`, `(2, -2, 0)`, `(2, -1, 0)`, `(0, 0, 3)`, `(0, 0, -3)`.

The two conditions imply that the angle at `0`, from `4` over `0` to `1`, is also larger than 180 degrees. So the plane of `3`, `5`, `6` separates `4` and `0` from `1` and `2`, and no other vertex of the pentagon has this property.

Why: Use `EdgeThroughPlaneOfItsShadowLocally` for the edge `12`.
* The two angles from `0` over `1` to `2` and from `2` to `0` the other way are together 360 degrees. So `2`, `3`, `4` are in this order in an angle of less than 180 degrees.
* In the view from `1` to `2`, the faces at `12` are seen from the side, and the faces at `01` are hidden, because `2` is strictly behind their planes. The faces at `23` are visible, because `1` is strictly behind their planes. Go on around the pentagon. The faces at `34` are visible because `3` is on the side of `2` of the plane in the second condition, and those at `40` are visible because `4` is not on the other side of it.
* So the shadow along the edge `12` is the quadrilateral of `1`, `5`, `0`, `6`, and `3` and `4` are strictly inside. By the first condition, the plane of `5`, `0`, `6` meets the edge. -/
def BipyramidWithEdgeAtWideAngleLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let o := fun k i => det3 (x 5 - x k) (x 6 - x k) (x i - x k)
    o 0 1 * o 0 2 ≤ 0 →
    0 ≤ det3 (x 5 - x 6) (x 1 - x 2) (x 4 - x 6) * det3 (x 5 - x 6) (x 1 - x 2) (x 1 - x 6) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **Two neighboring wide angles.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. The pentagon does not have to be flat. Suppose that:
* The plane of `1`, `5`, `6` does not have `2` and `3` strictly on the same side, and the plane of `4`, `5`, `6` does not have `3` and `2` strictly on the same side. So both planes meet the edge `23`. In the projection along `56`, the angles from `1` over `2` to `3` and from `2` over `3` to `4` are at least 180 degrees.
* The outlines `0 5 2 6` and `3 5 0 6`, around `1` and `4`, do not both occur.

Then the solid is locally Rupert, and so is every image of it under a linear bijection. No length and no angle in space occurs in this statement. So if the first condition is true and the solid is not locally Rupert, then `1` and `4` both have such an outline.

An example is given by the points `(1, 0, 0)`, `(0, -3, -1)`, `(-1, -2, 2)`, `(0, 1, 1)`, `(1, 2, 0)`, `(0, 0, 3)`, `(0, 0, -3)`. Here only `4` does not have an outline. For the points `(2, 1, 0)`, `(2, 2, -1)`, `(-1, 2, -1)`, `(0, -2, 1)`, `(1, -1, 1)`, `(0, 0, 2)`, `(0, 0, -2)`, `4` does not have one either.

Why: The conditions do not change if the pentagon is reversed. So suppose that `4` does not have an outline. If the plane that contains the line `56` and is parallel to the edge `34` does not separate `1` strictly from this edge, use `BipyramidWithEdgeAtWideAngleLocally` for the edge `34`. Now suppose that it does.
* By the proof of `BipyramidHasQuadOutlineNextToWideAngle` for the angle at `3`, there is a view in the plane of `2`, `5`, `6` with the outline `1 5 3 6`, around `2`. In this view, `2` is on the line `56` on the screen, `1`, `0` and `4` are on one side of it, or on it, and `3` is on the other side.
* Take the views in the plane of `1`, `5`, `6`, from a point of the line `56` to `1`. The faces at `40` and `01` are visible if the point is between `5` and `6`. If the plane parallel to the edge `40` separates `1` strictly from this edge, there is such a point for which all other faces are hidden. So the outline is `0 5 2 6`, around `1`.
* If it does not, there is a point on the line `56` such that the faces at `23` and `34` are hidden and all others are visible. So the outline is `2 5 4 6`, around `3`. In the case between these two, change the direction a little to the direction of `4`.
* In both cases, this outline and the one around `2` satisfy the conditions of `TwoQuadrilateralsCommonDiagonalLocally`. -/
def BipyramidWithTwoWideAnglesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let o := fun k i => det3 (x 5 - x k) (x 6 - x k) (x i - x k)
    o 1 2 * o 1 3 ≤ 0 → o 4 3 * o 4 2 ≤ 0 →
    ¬ ((∃ u, HasOutline x u ![0, 5, 2, 6]) ∧ ∃ u, HasOutline x u ![3, 5, 0, 6]) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end OneBalancedVertex

section OutlineOverASide

open scoped RealInnerProductSpace

/-- **Views from two neighboring vertices of the pentagon to the two apexes.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. The pentagon does not have to be flat. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`. A face is visible in a view if the product of its outer normal and the direction of the view is positive. Suppose that:
* The plane of `1`, `5`, `6` does not separate `2` and `3` strictly.
* In the view from `2` to `6`, the faces `015` and `345` are visible, or they are seen from the side.
* In the view from `1` to `5`, the faces `236` and `046` are visible.

Then the solid is locally Rupert, and so is every image of it under a linear bijection. No length and no angle in space occurs in this statement.

An example is given by the points `(-1, -2, 1)`, `(2, -1, 2)`, `(1, 1, -2)`, `(-2, 2, -1)`, `(-2, 0, 0)`, `(0, 0, 2)`, `(0, 0, -2)`.

Two more conditions follow from these. In the view from `2` to `6` the face `405` is also visible or seen from the side, because `2` is not between `4` and `0` in the projection along `56`. In the same way, the face `346` is visible in the view from `1` to `5`. It also follows that there is a view with the outline `1 5 3 6`, around `2`.

Why: Use `TwoOutlinesWithOppositeTurnsLocally`.
* The first view goes from `1` to `5`, and a little in the direction from `3` to `5`. Only the faces `016` and `126` are hidden, so the outline is `0 1 2 6`.
* The second view goes from `6` to `2`. The faces `126` and `236` are seen from the side. If the direction is changed a little to the direction from `5` to `6`, the four faces at `12` and `23` are visible and all others are hidden, so the outline is `1 5 3 6`.
* In the second view, the path `0 1 2 6` has two corners at which it does not turn, because `2` and `6` are one point on the screen. At the other two corners it turns to the same side as in the first view.
* The first view is a sum of positive multiples of the directions from `1` to `5` and from `3` to `5`. By the first condition, the path `1 5 3 6` does not turn to the side to which it turns in the views near the second one. -/
def BipyramidWithViewsToBothApexesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let o := fun k i => det3 (x 5 - x k) (x 6 - x k) (x i - x k)
    0 ≤ o 1 2 * o 1 3 →
    0 ≤ ⟪U 0, x 6 - x 2⟫ → 0 ≤ ⟪U 3, x 6 - x 2⟫ →
    0 < ⟪V 2, x 5 - x 1⟫ → 0 < ⟪V 4, x 5 - x 1⟫ →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **An outline around a side of the pentagon.** The solid and the words are those of `BipyramidWithViewsToBothApexesLocally`. Suppose that:
* `u` is a direction in the planes of the faces `345` and `125`. So these faces are seen from the side in the view `u`. The face `235` is hidden, and the face `236` is hidden or seen from the side. The faces `346` and `126` are visible.
* In the view `u`, the pentagon turns to the same side at its corners `4` and `0`.
* There is a point `T` on the edge `23` such that in the view from `T` to `5` all faces at `6` are hidden, or seen from the side.

Then the solid is locally Rupert, and so is every image of it under a linear bijection.

An example is given by the points `(-1, 2, 1)`, `(-2, 0, 2)`, `(-2, -1, 2)`, `(2, 0, -2)`, `(0, 2, 0)`, `(0, 0, 1)`, `(0, 0, -1)`, with `u = (-2, 4, 1)` and `T = x 3`.

Why: In the view `u`, the vertices `3` and `4` are on one side of the line `56` on the screen, and `1` and `2` are on the other side. So the other faces at `4`, `0` and `1` are visible.
* Change `u` a little in the direction from `6` to `5`. Then only the two faces at the edge `23` are hidden, and the outline is `2 5 3 6`.
* At each of the corners `1`, `2`, `3`, `4` of the pentagon, one face with the apex `5` is seen from the side in the view `u`, and the face below it is visible. This fixes the side to which the pentagon turns there. By the second condition it is the same side at `0`.
* The view from `T` to `5` is the limit of views in which all faces at `5` are visible and all faces at `6` are hidden, so that the outline is the pentagon. In these views the pentagon turns to the other side.
* The view from `T` to `5` is between the views from `2` to `5` and from `3` to `5`. In such a view, the path `2 5 3 6` does not turn to the side opposite to that near `u`.

So the conditions of `TwoOutlinesWithOppositeTurnsLocally` hold. -/
def BipyramidWithOutlineAroundSideLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    ∀ u : ℝ³, ⟪U 3, u⟫ = 0 → ⟪U 1, u⟫ = 0 → ⟪U 2, u⟫ < 0 → ⟪V 2, u⟫ ≤ 0 → 0 < ⟪V 3, u⟫ → 0 < ⟪V 1, u⟫ →
    0 < det3 (x 4 - x 3) (x 0 - x 4) u * det3 (x 0 - x 4) (x 1 - x 0) u →
    (∃ T ∈ segment ℝ (x 2) (x 3), ∀ i, ⟪V i, x 5 - T⟫ ≤ 0) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **Outlines around a side of the pentagon, without a condition about the bends of the pentagon.** The solid and the words are those of `BipyramidWithViewsToBothApexesLocally`. Suppose that:
* The plane that contains the line `56` and is parallel to the edge `34` does not separate `1` strictly from this edge.
* In the view from `2` to `1`, the faces `345` and `346` are visible.
* There is a point `T` on the edge `23` such that in the view from `T` to `6` all faces at `5` are hidden, or seen from the side.
* There is a point `T` on the edge `23` such that in the view from `T` to `5` all faces at `6` are hidden, or seen from the side.

Then the solid is locally Rupert, and so is every image of it under a linear bijection.

An example is given by the points `(2, 1, 0)`, `(2, 2, -1)`, `(-1, 2, -1)`, `(0, -2, 1)`, `(1, -1, 1)`, `(0, 0, 2)`, `(0, 0, -2)`. Here `T = x 3` in both conditions.

Why: Let `u` be the direction in the planes of `345` and `125` in which `235` is hidden, and let `u'` be the same for the apex `6`. All conditions of `BipyramidWithOutlineAroundSideLocally` hold for `u`, except possibly for the one about the corners `4` and `0`. The same is true for `u'` with exchanged apexes.
* The first two conditions imply that the angle from `1` over `2` to `3` is at least 180 degrees in the projection along `56`. From this and the first condition, `346` is visible in the view `u`.
* `126` is visible in the view `u` if and only if `345` is visible in the view from `2` to `1`.
* `236` is not visible in the view `u`, because of the point `T` for the apex `6`.

The plane of a vertex of the pentagon and its two neighbors in the pentagon meets the line `56`. Compare the heights of this point for the vertices `4` and `0`. If it is not higher for `0`, then the pentagon turns to the same side at `4` and `0` in the view `u`. If it is not lower for `0`, this is true for `u'`. So one of the two views can be used. -/
def BipyramidTwoOutlinesAroundSideLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    0 ≤ det3 (x 5 - x 6) (x 3 - x 4) (x 1 - x 6) * det3 (x 5 - x 6) (x 3 - x 4) (x 3 - x 6) →
    0 < ⟪U 3, x 1 - x 2⟫ → 0 < ⟪V 3, x 1 - x 2⟫ →
    (∃ T ∈ segment ℝ (x 2) (x 3), ∀ i, ⟪U i, x 6 - T⟫ ≤ 0) →
    (∃ T ∈ segment ℝ (x 2) (x 3), ∀ i, ⟪V i, x 5 - T⟫ ≤ 0) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end OutlineOverASide

section OutlineWithOneApex

open scoped RealInnerProductSpace

/-- **An outline with one apex, and a quadrilateral outline.** The solid is a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. The pentagon does not have to be flat. `U i` and `V i` are the outer normals of the faces at the side from `i` to `i + 1` of the pentagon, with the apex `5` and with the apex `6`. A face is visible in a view if the product of its outer normal and the direction of the view is positive, and hidden if it is negative. If it is zero, the face is seen from the side. Suppose that:
* In the view `z`, the outline is `4 5 1 6`, around the vertex `0`, and the face `015` is hidden. So exactly the four faces at `0` are hidden.
* In the view `v`, the face `125` is hidden, and the faces `405` and `016` are visible.
* At each corner of the path `4 5 1 6`, the turn in the view `v` is zero or has the same sign as in the view `z`.
* `T` is a point of the edge `15`. In the view from `0` to `T`, the faces `345`, `126`, `346` are not hidden.
* The face `235` is not hidden in the view `v`, or the turn of the pentagon at `2` does not have the same sign in the view `v` and in the view from `0` to `T`.

Then the solid is locally Rupert, and so is every image of it under a linear bijection. No length and no angle in space occurs in this statement.

An example is given by the points `(2, 2, 0)`, `(2, -2, 0)`, `(0, -2, 0)`, `(-1, 0, 0)`, `(-1, 1, 0)`, `(0, 0, 2)`, `(0, 0, -1)`, with `z = (-4, -4, -1)`, `v = (-3, 3, -4)` and `T = (1, -1, 1)`. Here `235` is hidden in the view `v`.

The other signs follow from these. In the view `v`, the face `015` is hidden, and `345` and all faces at `6` are visible. In the view from `0` to `T`, the faces `235` and `236` are not hidden. Here one uses the order of the vertices around the line `56`.

If the last condition is true for a point `T` of the edge, then it is also true for `T = x 5`, because `5` is farther from the plane of `1`, `2`, `3` than all other points of the edge. But the faces `126` and `346` can be hidden in the view from `0` to `5` and not in the view from `0` to `T`.

Why: Use `TwoOutlinesWithOppositeTurnsLocally`.
* Change `v` a little in the direction `z`. Then no face is seen from the side, and `235` is visible if it was not hidden before. So the outline is `0 1 2 5`, or `0 1 2 3 5` if `235` is hidden. This path turns to the same side at all corners.
* The view from `0` to `T` is a limit of views in which exactly the four faces at `0` are hidden. It is in the plane of the face `015`. In this view, the first path does not turn to that side at any corner. At `0` it does not turn at all. At `1`, the turn is a combination of the products with the normals of `015` and `016`. These are zero and not positive. At the last corner before `5`, the turn is given by the face `125` or `235`, and this face is not hidden. At `5`, it is given by the side of the plane of `015` on which the solid lies. At `2`, if this is not the last corner, use the last condition.
* By the third condition, `4 5 1 6` does not turn to the wrong side in the view `v`. -/
def BipyramidWithOutlineWithOneApexLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let r : Fin 4 → Fin 7 := ![4, 5, 1, 6]
    let b := fun i => det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r (i + 1)))
    let t := det3 (x 2 - x 1) (x 3 - x 2)
    ∀ z v : ℝ³, HasOutline x z r → ⟪U 0, z⟫ < 0 →
    ⟪U 1, v⟫ < 0 → 0 < ⟪U 4, v⟫ → 0 < ⟪V 0, v⟫ → (∀ i, 0 ≤ b i z * b i v) →
    ∀ T ∈ segment ℝ (x 5) (x 1), 0 ≤ ⟪U 3, T - x 0⟫ → 0 ≤ ⟪V 1, T - x 0⟫ → 0 ≤ ⟪V 3, T - x 0⟫ →
    0 ≤ ⟪U 2, v⟫ ∨ t v * t (T - x 0) ≤ 0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **Views from two neighboring vertices to different apexes.** This is the most explicit case of `BipyramidWithOutlineWithOneApexLocally`. The solid and the words are the same, but no view has to be found. Suppose that:
* The plane of `1`, `5`, `6` does not separate `0` and `4` strictly.
* In the view from `0` to `5`, the faces `126` and `346` are not hidden.
* In the view from `1` to `6`, the face `405` is visible.
* One of these conditions is true:
  - In the view from `1` to `6`, the face `235` is visible.
  - In the view from `1` to `6`, the face `235` is seen from the side, and it is not hidden in the view from `4` to `6`.
  - Consider the direction perpendicular to the plane of `1`, `2`, `3` in which `6` is lower than this plane. In this direction, `0` is not higher than `5`.

Then the solid is locally Rupert, and so is every image of it under a linear bijection. No length and no angle in space occurs in this statement.

An example with the last condition only is given by the points `(1, -1, 0)`, `(2, 2, -2)`, `(1, 2, -1)`, `(-1, 0, 0)`, `(-1, -1, 0)`, `(0, 0, 2)`, `(0, 0, -2)`.

The case that `235` is visible in the view from `1` to `6` is `BipyramidWithViewsToBothApexesLocally`, with other labels. With the last condition, this face may be hidden.

Two more signs follow from these conditions. In the view from `0` to `5`, the face `236` is not hidden, because `0` is not between `2` and `3` in the projection along `56`. In the view from `1` to `6`, the face `345` is visible.

Why: Use `BipyramidWithOutlineWithOneApexLocally`.
* `T` is `x 5`. The view from `0` to `5` is in the planes of `015` and `405`, and the faces `016` and `406` are hidden. If the direction is changed a little to the direction from `5` to `6`, exactly the four faces at `0` are hidden. This is the view `z`.
* The view `v` goes from `1` to `6`, and a little in the direction from `4` to `6`. By the first condition, the path `4 5 1 6` does not turn to the wrong side in this view.
* The third of the last conditions is the one about the turn at `2`, because the direction from `1` to `6` is in the plane of `126`, on the hidden side of `125`. -/
def BipyViewsFromNeighborsToApexesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    let o := fun k i => det3 (x 5 - x k) (x 6 - x k) (x i - x k)
    let t := det3 (x 2 - x 1) (x 3 - x 2)
    0 ≤ o 1 0 * o 1 4 →
    0 ≤ ⟪V 1, x 5 - x 0⟫ → 0 ≤ ⟪V 3, x 5 - x 0⟫ →
    0 < ⟪U 4, x 6 - x 1⟫ →
    0 < ⟪U 2, x 6 - x 1⟫ ∨ (⟪U 2, x 6 - x 1⟫ = 0 ∧ 0 ≤ ⟪U 2, x 6 - x 4⟫) ∨ t (x 6 - x 1) * t (x 5 - x 0) ≤ 0 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **One view that belongs to two outlines.** The solid has any number of vertices. Let `u` be a limit of views with the outline `r`, and also a limit of views with the outline `r'`. For example, `u` is the direction of an edge, and a small change of the direction gives the one or the other outline. As in `ConsecutiveCornersOfAnOutline`, the numbers `b i` are the signed areas for three consecutive corners of `r`, and `b' i` are those for `r'`. Let `z` be a vector such that:
* In the views with the outline `r` near `u`, no turn of `r` has the sign opposite to that in the view `z`.
* In the views with the outline `r'` near `u`, no turn of `r'` has the same sign as in the view `z`.

Let `A` be a linear bijection. If the image of the solid under `A` is not locally Rupert, then `A u` is perpendicular to `A z`. The statement says this the other way around.

In `TwoOutlinesWithOppositeTurnsLocally`, one of the two views has its outline strictly, and then the solid is locally Rupert for every `A`. Here both may be limits. So only one equation for `A` is left, for each `z`.

Why: Suppose that the image is not locally Rupert. By `ConsecutiveCornersOfAnOutline` for `r` and `z`, the inner product of `A u` and `A z` is not negative. By the same statement for `r'` and `-z`, it is not positive. -/
def TwoOutlinesWithCommonViewLocally : Prop :=
  ∀ (n k l : ℕ) (x : Fin n → ℝ³) (r : Fin (k + 3) → Fin n) (r' : Fin (l + 3) → Fin n) (u z : ℝ³), Function.Injective r → Function.Injective r' →
    let b := fun i => det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r (i + 1)))
    let b' := fun i => det3 (x (r' (i + 1)) - x (r' i)) (x (r' (i + 2)) - x (r' (i + 1)))
    u ∈ closure {u' | HasOutline x u' r ∧ ∀ i, 0 ≤ b i u' * b i z} →
    u ∈ closure {u' | HasOutline x u' r' ∧ ∀ i, b' i u' * b' i z ≤ 0} →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, ⟪A u, A z⟫ ≠ 0 → IsLocallyRupert (Finset.univ.image fun i => A (x i))

end OutlineWithOneApex

section FiveWrongOrders

open scoped RealInnerProductSpace

/-- **Bipyramids over a pentagon with a wrong order of distances at every balanced vertex.** The solid is a bipyramid over a pentagon `y 0`, `y 1`, `y 2`, `y 3`, `y 4` with the apexes `x 5` and `x 6`. The pentagon does not have to be flat. The indices are numbers modulo 5. `U i` and `V i` are the outer normals of the faces at the side from `y i` to `y (i + 1)`, with the apex `x 5` and with the apex `x 6`. A vertex `y k` is balanced if the plane of `y k`, `x 5`, `x 6` separates `y (k + 1)` and `y (k + 2)` from `y (k + 3)` and `y (k + 4)`. Suppose that for every balanced vertex `y k`:
* One of the four faces at the two sides of the pentagon at `y k` has the wrong order of distances: Of the two vertices `y (k + 2)` and `y (k + 3)`, the one that is next to the side has the larger distance.
* None of the four views at `y k` in `OutlinesOnBothSidesOfAVertexGiveAView` exists. (There are two views in that statement, and two more if the apexes are exchanged.)

Then the solid is locally Rupert, and so is every image of it under a linear bijection. No length and no angle in space occurs in this statement. Nothing is assumed about the number of balanced vertices, and faces without a common vertex may be parallel.

Examples, each with the pentagon first and then the two apexes:
* One balanced vertex, `y 0`: `(1, 0, 0)`, `(0, -3, -1)`, `(-1, -2, 2)`, `(0, 1, 1)`, `(1, 2, 0)`, `(0, 0, 3)`, `(0, 0, -3)`.
* Three balanced vertices, `y 0`, `y 2` and `y 3`: `(0, -1, -3)`, `(1, 0, -2)`, `(1, 1, -1)`, `(-1, 3, 2)`, `(-2, 0, 3)`, `(0, 0, 3)`, `(0, 0, -3)`.
* Five balanced vertices: `(1, -1, -1)`, `(1, 3, 0)`, `(-2, 5, 0)`, `(-2, 0, 4)`, `(0, -2, -4)`, `(0, 0, 6)`, `(0, 0, -6)`.
* Five balanced vertices, and the faces `U 4` and `V 2` are parallel: `(1, -2, -1)`, `(2, 1, -1)`, `(2, 3, 0)`, `(-2, 3, 4)`, `(-3, -4, -1)`, `(0, 0, 4)`, `(0, 0, -4)`.

Why: **Five balanced vertices.** By `BipyramidHasTwoNeighboringQuadOutlines` there are two neighbors, say `y 0` and `y 1`, such that a view exists in which exactly the faces at this vertex are hidden. No such view exists for `y 2`, `y 3` and `y 4`. The other direction of the pentagon and the exchange of the apexes are symmetries. So we can assume that the wrong order at `y 3` is the one for the face `V 2`: The vertex `y 1` has a larger distance from it than `y 0`.
* The plane of `y 3`, `y 0`, `y 1` separates `x 5` and `y 4` from `x 6` and `y 2`, or the same is true after an exchange of the apexes. Otherwise there is a view between the directions `y 0 - y 1` and `y 1 - y 2` in which exactly the faces at `y 2` are hidden.
* There is a view in the plane of the face `V 0` that is a limit of views with the faces at `y 0` hidden. This follows because no such view exists for `y 2`, and because none of the four views at `y 1` exists. In the same way, with `y 4` and `y 0` in place of `y 2` and `y 1`, there is a view in the plane of the face `U 0` that is a limit of views with the faces at `y 1` hidden.
* The face `V 4` is visible in the view from `y 1` to `x 5`, or `U 1` is visible in the view from `y 0` to `x 6`, or these two faces are parallel. Otherwise the faces at `y 3` are the only hidden ones in a view between `y 0 - y 3` and `y 1 - y 3`.
* Suppose that `V 4` is visible in the view from `y 1` to `x 5`. If `V 2` is visible in it, too, then `BipyramidApexEdgeAtNarrowVertexLocally` applies to the edge from `y 1` to `x 5`. If it is not, then `BipyramidWithViewAlongApexEdgeLocally` applies to the edge from `y 2` to `x 6`. Its conditions follow again because no view with one of `y 2` and `y 3` hidden exists. If `V 0` and `U 3` are parallel, one also needs the wrong order at `y 1`.
* If `U 1` is visible in the view from `y 0` to `x 6`, then the same argument for the other direction of the pentagon, with the apexes exchanged, is used.
* Suppose that `U 1` and `V 4` are parallel. If `V 2` is not visible in the view from `y 1` to `x 5`, or `U 3` is not visible in the view from `y 0` to `x 6`, then the argument is the same as before. Otherwise `BipyramidApexEdgeAtNarrowVertexLocally` applies to the edge from `y 0` to `x 5` or to the edge from `y 1` to `x 6`:
  - `V 3` is visible in the view from `y 0` to `x 5`. If it is not, then there is a view close to the direction from a point of the plane of `y 3`, `x 5`, `x 6` to `y 4` in which exactly the faces at `y 2` or exactly the faces at `y 4` are hidden. In the same way, `U 2` is visible in the view from `y 1` to `x 6`.
  - `V 1` is visible in the view from `y 0` to `x 5`, or `U 4` is visible in the view from `y 1` to `x 6`. This follows from the wrong order at `y 2`.

**A vertex that is not balanced.** Then the angle at one of its neighbors is at least 180 degrees in the projection along the line of the apexes. Write `A`, `B`, `C`, `D`, `E` for the pentagon such that this is the angle at `A`, and `P`, `Q` for the apexes. If `A` is not balanced, then the angle at `B` or `E` is at least 180 degrees, too, and only the opposite vertex is balanced. By `OutlinesOnBothSidesOfAVertexGiveAView`, its two neighbors do not both have an outline, so `BipyramidWithTwoWideAnglesLocally` applies. Now let `A` be balanced. Then `C` and `D` are balanced, too, and `B` and `E` are not. By `BipyramidHasQuadOutlineNextToWideAngle`, there is a view in which exactly the faces at `B` are hidden, or one for `E`. By `OutlinesOnBothSidesOfAVertexGiveAView` for the vertex `A`, there are not both. The other direction of the pentagon is a symmetry, so suppose that there is one for `B`. Then there is none for `D`, by the same theorem for `C`. The exchange of the apexes is a symmetry, too. So we can assume that the bend of the solid at the edge `BP`, divided by the bend at `BQ`, is not larger than the same quotient for `C`.
* If two faces are visible in the view from `B` to `Q` or from `C` to `P`, then `BipyramidApexEdgeAtNarrowVertexLocally` applies. Suppose that this is not so.
* Let `w` be the view in the planes of the faces `CDP` and `BCQ`. If `EAQ` is hidden in it, take the views in the plane of `EAQ`. One of them gives a view in which exactly the faces at `D` are hidden, or it is one of the four views at `C`. Both are excluded.
* If `EAQ` and `EAP` are not hidden in the view `w`, then `w` is a limit of views in which the faces at `B` are hidden. The second view is from a point of `AC` near `C` to `P`. It has the outline `B C D E Q` or `B C D Q`. In all the cases here and below, two such views satisfy the conditions of `TwoOutlinesWithOppositeTurnsLocally`.
* If `EAP` is hidden in the view `w`, use the view in the planes of `CDP` and `EAP`, and the pentagon as the second outline, in a view from a point of `AC` to `P`. This is possible if `DEQ` is not visible in the view from `A` to `P`.
* If it is visible, use the view in the planes of `CDP` and `ABQ`, and the outline `B P E Q` in the view from `A` to a point between `P` and `Q`. If there is no such point, then there is again a view in which exactly the faces at `D` are hidden. -/
def BipyramidWithWrongOrdersLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    (∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} (U i)) →
    (∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} (V i)) →
    let y := fun i : Fin 5 => x (Fin.castAdd 2 i)
    let o := fun k i => det3 (x 5 - y k) (x 6 - y k) (y i - y k)
    let balanced := fun k => 0 < o k (k + 1) * o k (k + 2) ∧ 0 < o k (k + 4) * o k (k + 3)
    (∀ k, balanced k → ⟪V k, y (k + 2) - y (k + 3)⟫ < 0 ∨ ⟪U k, y (k + 2) - y (k + 3)⟫ < 0 ∨ 0 < ⟪V (k + 4), y (k + 2) - y (k + 3)⟫ ∨ 0 < ⟪U (k + 4), y (k + 2) - y (k + 3)⟫) →
    (∀ k, balanced k → ∀ r : ℝ, 0 < r →
      let v := r • (x 6 - y k) - (y (k + 1) - y k)
      let v' := r • (x 5 - y k) - (y (k + 1) - y k)
      let w := r • (x 6 - y k) - (y (k + 4) - y k)
      let w' := r • (x 5 - y k) - (y (k + 4) - y k)
      ¬ (⟪U (k + 2), v⟫ = 0 ∧ ⟪V (k + 2), v⟫ < 0 ∧ 0 < ⟪V (k + 3), v⟫ ∧ 0 < ⟪U (k + 4), v⟫) ∧
      ¬ (⟪V (k + 2), v'⟫ = 0 ∧ ⟪U (k + 2), v'⟫ < 0 ∧ 0 < ⟪U (k + 3), v'⟫ ∧ 0 < ⟪V (k + 4), v'⟫) ∧
      ¬ (⟪U (k + 2), w⟫ = 0 ∧ ⟪V (k + 2), w⟫ < 0 ∧ 0 < ⟪V (k + 1), w⟫ ∧ 0 < ⟪U k, w⟫) ∧
      ¬ (⟪V (k + 2), w'⟫ = 0 ∧ ⟪U (k + 2), w'⟫ < 0 ∧ 0 < ⟪U (k + 1), w'⟫ ∧ 0 < ⟪V k, w'⟫)) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

end FiveWrongOrders

end MinimalityExtra
