module

public import MinimalityExtra

/-!
# Statements about pentagonal bipyramids (type 33), part 3 of 4

Definitions of propositions (`def ... : Prop`) in the namespace and the style of `MinimalityExtra.lean`, which has the general
terms and the main results. The proofs are in other modules of `MinimalityExtra/`. Sections:

* A cap that is not beyond the middle corner
* One wrong sign below the cap, and bipyramids squeezed by two labels
* Bipyramids over a pentagon: apex edges and slopes along a face plane
* Bipyramids over a pentagon: translated, limit and far views
* Bipyramids over a pentagon: two tests with free multipliers
* Bipyramids over a pentagon: tests by the heights along the short edge
* Bipyramids with two parallel faces that have no vertex in common
* A quadrilateral outline that lies in a plane
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

/-! ## A cap that is not beyond the middle corner

The solid is a tetrahedron with three caps with the labels of the section above: the hub `0`, the base `123`, the caps `4` on `012`, `5` on `023` and `6` on `013`, and the numbers of the caps of
`IsCapWithNumbers`. -/

open scoped RealInnerProductSpace in
/-- **A bipyramid over a pentagon with five balanced vertices and two parallel faces.** The pentagon is `x 0 … x 4`, the apexes
are `x 5` and `x 6`, and `U i`, `V i` are the outer normals of the faces at the side from `i` to `i + 1` with the apex `x 5` and
with the apex `x 6`. The vertex `y k` of the pentagon is balanced if the plane of `y k`, `x 5`, `x 6` separates `y (k + 1)` and
`y (k + 2)` from `y (k + 3)` and `y (k + 4)`. Suppose that:
* All five vertices of the pentagon are balanced.
* No view has one of the outlines `1 5 3 6`, `2 5 4 6` and `3 5 0 6`.
* The depth below the face `346` divided by the depth below the face `345` is smaller for `x 0` than for `x 1`, and the same
  holds for the faces `236` and `235`.
* `⟪V 2, x 0 - x 1⟫ > 0` or `⟪U 3, x 0 - x 1⟫ < 0`.
* Two faces without a common vertex are parallel: `016` and `345`, or `015` and `236`, or `125` and `046`.

Then the solid is locally Rupert, and so is every image of it under a linear bijection. So this is true for every choice of the
lengths and angles.

An example is given by the points `(0, 48, 0)`, `(0, 0, 0)`, `(48, -38, 3)`, `(48, -37, 45)`, `(42, 12, 104)`, `(0, 0, 48)`,
`(48, 0, 0)`. Here the faces `015` and `236` are parallel.

Why: Put the origin at a vertex of one of the two faces, with the edges to three of its neighbors as the basis. The faces are
parallel, so two of the coordinates of the pentagon vertices are `1`. Depending on the sign of one number,
`BipyramidWithParallelFacesLocally` or `BipyramidWithTwoFarParallelFacesLocally` applies to the solid or to the
solid with the pentagon reversed. In the remaining case the missing outline at one vertex gives an inequality, and then two mirror
labels or one of four tests on a single view apply. -/
def BipyFiveBalancedVertsTwoParFacesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    (∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} (U i)) →
    (∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} (V i)) →
    let y := fun i : Fin 5 => x (Fin.castAdd 2 i)
    let o := fun k i => det3 (x 5 - y k) (x 6 - y k) (y i - y k)
    (∀ k, 0 < o k (k + 1) * o k (k + 2) ∧ 0 < o k (k + 4) * o k (k + 3)) →
    (¬ ∃ u, HasOutline x u ![1, 5, 3, 6]) → (¬ ∃ u, HasOutline x u ![2, 5, 4, 6]) → (¬ ∃ u, HasOutline x u ![3, 5, 0, 6]) →
    ⟪V 3, x 0 - x 3⟫ * ⟪U 3, x 1 - x 3⟫ < ⟪U 3, x 0 - x 3⟫ * ⟪V 3, x 1 - x 3⟫ →
    ⟪V 2, x 0 - x 3⟫ * ⟪U 2, x 1 - x 3⟫ < ⟪U 2, x 0 - x 3⟫ * ⟪V 2, x 1 - x 3⟫ →
    0 < ⟪V 2, x 0 - x 1⟫ ∨ ⟪U 3, x 0 - x 1⟫ < 0 →
    (∃ z : ℝ, z < 0 ∧ (V 0 = z • U 3 ∨ U 0 = z • V 2 ∨ U 1 = z • V 4)) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

/-- **A selected label with a small sum.** The solid and the numbers are as in
`BipyramidRingAgainstQuadrilateralLocally`: `p`, `e`, `g` are the vectors from `x 3` to `x 5`, `x 4`, `x 6`,
`p = a (x 2 - x 3) + b e - m g`, `x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`, the face `016` has the value `H` on
`p` and contains the direction `s0 g - e`, and the face `015` contains the direction `s1 g - e`. Suppose that no view has the
outline `3 5 0 6`, that `b J + c ≤ 1 ≤ J + c`, and that the face `015` is high enough,
`d (a - 1) (c f + d k) ≤ (1 - i) b² ((1 - J) f - (1 - i) k)`, together with the other inequalities below. Then every linear image
of the solid is locally Rupert.

An example is given by the points `(20, 20, 35)`, `(15, -5, 55)`, `(32, -20, 8)`, `(0, 0, 0)`, `(0, 40, 0)`, `(40, 0, 0)`,
`(0, 0, 40)`, with `a = 5/4`, `b = 5/8`, `m = 1/4`, `i = 3/8`, `d = 1/8`, `f = 11/8`, `J = c = 1/2`, `k = 7/8`, `H = -11/16`,
`s0 = 15/16`, `s1 = 3/8`.

Why: The missing outline gives `m (1 - c) ≤ b k`: otherwise a small tilt of the direction from `x 0` to `x 4` has this outline.
Then `BipyramidWithViewBehindVertexLocally` applies, with the vertices renamed. -/
def BipyramidSelectedLabelAndSmallSumLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k →
    0 < s1 → s1 < s0 → s1 < 1 → b * s1 < m → 1 - f - i * (a - m) < (i * b - d) * s1 → 0 < b * (1 - i) - d * (a - 1) →
    m - b * s1 < a - 1 → d + 1 < i + f → 1 ≤ J + c → b * J + c ≤ 1 →
    d * (a - 1) * (c * f + d * k) ≤ (1 - i) * b ^ 2 * ((1 - J) * f - (1 - i) * k) →
    (¬ ∃ u, HasOutline x u ![3, 5, 0, 6]) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

open scoped RealInnerProductSpace in
/-- **A view along the edge from a base vertex to the other apex.** The pentagon is `0 1 2 3 4`, the apices are `5` and `6`. `p`, `e`, `g` are
the vectors from `3` to `5`, `4`, `6`, and `p = a (2 - 3) + b e - m g`, `0 - 3 = J p + c e + k g`, `1 - 3 = i p - d e + f g`. The numbers `H`, `s0` of the face
`x 0 x 1 x 6` and `s1` of the face `x 0 x 1 x 5` are given by three equations. Suppose `0 < s1 < s0`, `s1 < 1`, `1 - J < c s1 + k`, `b s1 < m`,
`1 - f - i (a - m) < (i b - d) s1`, `b J + c ≤ 1 ≤ J + c`, `d (a - 1) < b (1 - i)`, `m < b ≤ 1`, `a - 1 < m`, `(1 - J) (a - m + b s1) < k + c s1`, `J m < k`,
and either `1 - c - k ≤ J (b - m)`, or `J (b - m) < 1 - c - k`, `b J + c < 1` and `m (1 - c) < b k`. Then the solid is locally Rupert. Example:
`a = 6/5`, `b = 4/5`, `m = 2/5`, `i = 2/5`, `d = 1/5`, `f = 1`, `J = 3/5`, `c = 2/5`, `k = 3/5`, `H = 2/7`, `s0 = 4/7`, `s1 = 1/8`.

The inequalities are those of a solid with a label at `3` and without three quadrilateral outlines, see
`BipyLabelAndThreeMissingOutlinesLocally`.

Why: Look along the edge from `2` to `6`. The shadow is one of two pentagons, or at `b = 1 = J + c` a hexagon. If neither is unimodal, then in the first
case the views next to `p - b e + (b - I) g`, where `I = (1 - c - k) / J`, and in the second case the views next to `2 - 3` and the heights in a face plane
give a contradiction. -/
def BipyramidLabelAndEdgeToOtherApexLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k →
    0 < s1 → s1 < s0 → s1 < 1 → 1 - J < c * s1 + k → b * s1 < m → 1 - f - i * (a - m) < (i * b - d) * s1 →
    b * J + c ≤ 1 → 1 - J - c ≤ 0 → 0 < b * (1 - i) - d * (a - 1) → b ≤ 1 → m < b → a - 1 < m →
    (1 - J) * (a - m + b * s1) < k + c * s1 → J * m < k →
    (1 - c - k ≤ J * (b - m) ∨ J * (b - m) < 1 - c - k ∧ b * J + c < 1 ∧ m * (1 - c) < b * k) →
    IsLocallyRupert (Finset.univ.image x)

open scoped RealInnerProductSpace in
/-- **A label and three missing quadrilateral outlines.** The pentagon is `x 0 … x 4`, the apexes are `x 5` and `x 6`, and `U i`,
`V i` are the outer normals of the faces at the side from `i` to `i + 1` with the apex `x 5` and with the apex `x 6`. A vertex `y k`
of the pentagon is balanced if the plane of `y k`, `x 5`, `x 6` separates `y (k + 1)` and `y (k + 2)` from `y (k + 3)` and
`y (k + 4)`. Suppose that:
* The vertices `x 0` and `x 1` are balanced, and the plane of `x 2`, `x 5`, `x 6` has `x 3` and `x 4` on the same side.
* No view has one of the outlines `1 5 3 6`, `2 5 4 6` and `3 5 0 6`.
* There is a label at `x 1`: `⟪U 1, x 3 - x 4⟫ < 0`, and for some `r > 0` the direction `u = r (x 5 - x 1) - (x 2 - x 1)` has
  `⟪V 3, u⟫ = 0`, `⟪U 3, u⟫ < 0`, `⟪U 4, u⟫ > 0` and `⟪V 0, u⟫ > 0`.

Then the solid is locally Rupert, and so is every image of it under a linear bijection. So this is true for every choice of the
lengths and angles. If all five vertices are balanced, the second condition says that among the outlines around one vertex of the
pentagon only those around `x 0` and `x 1` may occur.

An example is given by the points `(16, -24, 16)`, `(0, 0, 0)`, `(0, 20, 0)`, `(5, 8, 14)`, `(3, -1, 21)`, `(0, 0, 20)`,
`(20, 0, 0)`. Here all five vertices are balanced and `r = 77 / 151` in the label.

Why: The label gives the faces in nine numbers. A missing outline at each of three vertices gives an inequality between them, and
then `BipyramidLabelAndEdgeToOtherApexLocally` applies. -/
def BipyLabelAndThreeMissingOutlinesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³),
    (∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} (U i)) →
    (∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} (V i)) →
    let y := fun i : Fin 5 => x (Fin.castAdd 2 i)
    let o := fun k i => det3 (x 5 - y k) (x 6 - y k) (y i - y k)
    (0 < o 0 1 * o 0 2 ∧ 0 < o 0 4 * o 0 3) → (0 < o 1 2 * o 1 3 ∧ 0 < o 1 0 * o 1 4) → 0 < o 2 3 * o 2 4 →
    (¬ ∃ u, HasOutline x u ![1, 5, 3, 6]) → (¬ ∃ u, HasOutline x u ![2, 5, 4, 6]) → (¬ ∃ u, HasOutline x u ![3, 5, 0, 6]) →
    ⟪U 1, x 3 - x 4⟫ < 0 →
    (∃ r : ℝ, 0 < r ∧ ⟪V 3, r • (x 5 - x 1) - (x 2 - x 1)⟫ = 0 ∧ ⟪U 3, r • (x 5 - x 1) - (x 2 - x 1)⟫ < 0 ∧
      0 < ⟪U 4, r • (x 5 - x 1) - (x 2 - x 1)⟫ ∧ 0 < ⟪V 0, r • (x 5 - x 1) - (x 2 - x 1)⟫) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

open scoped RealInnerProductSpace in
/-- **Three views that cancel, for a bipyramid over a pentagon.** The solid and the numbers `a, b, m, i, d, f, J, c, k, H, s0, s1` are as in
`BipyramidLabelAndEdgeToOtherApexLocally`. Suppose that `a > 1`, `b > 1`, `1 ≤ J + c`, `0 < s1 < s0 < 1`, `H < 1`, `b s1 < m`,
`1 - f - i (a - m) < (i b - d) s1`, `d (a - 1) < b (1 - i)`, `f (a - 1) < m (1 - i)`, `i m ≤ f`, `m - b s1 < a - 1`, `d + 1 < i + f` and `m ≤ b s0 - H`.
The last inequality holds if no view has the outline `3 5 0 6` (and `m ≤ b s0`). Let `δ = J + k + c (m - a + 1) / b - 1`. Suppose that `δ < 0`, or
`δ = 0`, or `m > a f` and
`d (1 - J) (b (s0 - s1) + 1 - H) (b - a d) < b c (1 - i) (s1 (b - a d) - (1 - a i + m - a f))`.
Then every linear image of the solid is locally Rupert.

Examples `(a, b, m, i, d, f, J, c, k, H, s0, s1)`: for `δ < 0` `(5/2, 21/4, 11/4, 1/4, 1/4, 5/4, 1/2, 1, 1/4, -1/6, 5/6, 1/2)`, for `δ = 0`
`(3, 27/4, 7/2, 1/4, 1/4, 5/4, 1/2, 3/2, 1/6, -1/3, 2/3, 2/5)`, for `δ > 0` `(2, 6, 7/2, 1/4, 1/4, 5/4, 1/2, 1, 1/4, -1/6, 5/6, 1/2)`.

Why: two views have the outline `1 5 3 6` and one has the outline `0 5 2 6`, and their rows cancel (`ThreeViewsThatCancelLocally`). For
`δ = 0` the two diagonals `02` and `56` of the last outline meet in space. -/
def BipyramidWithThreeViewsThatCancelLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k →
    1 < a → 1 < b → 1 ≤ J + c → 0 < s1 → s1 < s0 → s0 < 1 → H < 1 → b * s1 < m → 1 - f - i * (a - m) < (i * b - d) * s1 →
    0 < b * (1 - i) - d * (a - 1) → f * (a - 1) < m * (1 - i) → i * m ≤ f → m - b * s1 < a - 1 → d + 1 < i + f → m ≤ b * s0 - H →
    (J + k + c * ((m - a + 1) / b) - 1 ≤ 0 ∨ a * f < m ∧
      d * (1 - J) * (b * (s0 - s1) + 1 - H) * (b - a * d) < b * c * (1 - i) * (s1 * (b - a * d) - (1 - a * i + (m - a * f)))) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun i => A (x i))

section TiltedViews

open scoped RealInnerProductSpace

/-- The face signs of a view `w` in which the outline of the bipyramid is the quadrilateral `0 5 3 6`: `U j`, `V j` are the outer normals of the faces at `5` and at `6`. -/
def ShowsAPDQ (U V : Fin 5 → ℝ³) (w : ℝ³) : Prop :=
  ⟪U 0, w⟫ < 0 ∧ ⟪U 1, w⟫ < 0 ∧ ⟪U 2, w⟫ < 0 ∧ 0 < ⟪U 3, w⟫ ∧ 0 < ⟪U 4, w⟫ ∧
    ⟪V 0, w⟫ < 0 ∧ ⟪V 1, w⟫ < 0 ∧ ⟪V 2, w⟫ < 0 ∧ 0 < ⟪V 3, w⟫ ∧ 0 < ⟪V 4, w⟫

/-- The face signs of a view in which the outline is the quadrilateral `0 5 2 6`. -/
def ShowsAPCQ (U V : Fin 5 → ℝ³) (w : ℝ³) : Prop :=
  ⟪U 0, w⟫ < 0 ∧ ⟪U 1, w⟫ < 0 ∧ 0 < ⟪U 2, w⟫ ∧ 0 < ⟪U 3, w⟫ ∧ 0 < ⟪U 4, w⟫ ∧
    ⟪V 0, w⟫ < 0 ∧ ⟪V 1, w⟫ < 0 ∧ 0 < ⟪V 2, w⟫ ∧ 0 < ⟪V 3, w⟫ ∧ 0 < ⟪V 4, w⟫

/-- Face signs of a view in which the outline is the quadrilateral `1 5 4 6`. (The two faces `235`, `236` are not needed.) -/
def ShowsBPEQ (U V : Fin 5 → ℝ³) (w : ℝ³) : Prop :=
  0 < ⟪U 0, w⟫ ∧ ⟪U 1, w⟫ < 0 ∧ ⟪U 3, w⟫ < 0 ∧ 0 < ⟪U 4, w⟫ ∧ 0 < ⟪V 0, w⟫ ∧ ⟪V 1, w⟫ < 0 ∧ ⟪V 3, w⟫ < 0 ∧ 0 < ⟪V 4, w⟫

/-- The same signs, weakly. (The signs of the faces `345`, `346` are not listed: they say that the two tilts are nonnegative.) -/
def ShowsBPEQWeakly (U V : Fin 5 → ℝ³) (w : ℝ³) : Prop :=
  0 ≤ ⟪U 0, w⟫ ∧ ⟪U 1, w⟫ ≤ 0 ∧ 0 ≤ ⟪U 4, w⟫ ∧ 0 ≤ ⟪V 0, w⟫ ∧ ⟪V 1, w⟫ ≤ 0 ∧ 0 ≤ ⟪V 4, w⟫

/-- **Three tilted views that cancel.** A bipyramid over a pentagon: the pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`.
The nine letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`,
`x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`. Suppose that `(1 - i) k ≤ (1 - J) f`, that `1 < i + f < 1 + d`, and that `m (1 - i) < (a - 1) f` and `1 - f < i (a - m)` (at the view `e` both faces `125` and `126`
are seen from behind). Choose numbers `x`, `z`, `t`, `X`, `Z` such that
* the view `w = e - x p - z g` shows the outline `0 5 3 6`, or it shows `0 5 2 6` and `Δ = c (a - 1 - m) - b (J + k - 1) ≥ 0`;
* `x (i + f - 1) ≤ i (x + z)` and `z (i + f - 1) ≤ f (x + z)`;
* `0 ≤ t`, `0 ≤ X ≤ x`, `0 ≤ Z ≤ z`, `t + X + Z ≤ x + z - 1`;
* `0 ≤ c (X + Z) + (J + k - 1) ((x + z) d / (i + f - 1) - 1 - t)`;
* the view `t e + X p + Z g` shows `1 5 4 6`, weakly.
Then every image of the solid under a linear bijection is locally Rupert. No length or angle is involved.

Why: Suppose that the solid is not locally Rupert. Put `t' = (x + z) d / (i + f - 1) - 1`, `v' = t' e`, `v = t e + X p + Z g`. At `w` the direction `v' - v` rises: its weights on the two diagonals are nonnegative by
the fourth condition. So `⟪w, v' - v⟫ > 0`. In the closure of the cell of `1 5 4 6` the apices `5`, `6` are at least as high as `1`, `4`. At `v'` this gives `⟪v', -w - v⟫ ≥ 0`, because `-w - v` is a combination with
nonnegative coefficients of `p - e`, `g - e` and `e`. At `v` it gives `⟪v, v' + w⟫ ≥ 0`, by the second condition. But the three numbers add up to zero. -/
def BipyramidWithThreeTiltedViewsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k px pz t X Z : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    (1 - i) * k ≤ (1 - J) * f → 1 < i + f → i + f < 1 + d → m * (1 - i) < (a - 1) * f → 1 - f < i * (a - m) →
    ShowsAPDQ U V ((x 4 - x 3) - px • (x 5 - x 3) - pz • (x 6 - x 3)) ∨
      ShowsAPCQ U V ((x 4 - x 3) - px • (x 5 - x 3) - pz • (x 6 - x 3)) ∧ 0 ≤ c * (a - 1 - m) - b * (J + k - 1) →
    px * (i + f - 1) ≤ i * (px + pz) → pz * (i + f - 1) ≤ f * (px + pz) →
    0 ≤ t → 0 ≤ X → X ≤ px → 0 ≤ Z → Z ≤ pz → t + X + Z ≤ px + pz - 1 →
    0 ≤ c * (X + Z) + (J + k - 1) * ((px + pz) * d / (i + f - 1) - 1 - t) →
    ShowsBPEQWeakly U V (t • (x 4 - x 3) + X • (x 5 - x 3) + Z • (x 6 - x 3)) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **Two tilted views.** The solid and the letters are as in `BipyramidWithThreeTiltedViewsLocally`. Suppose that `(1 - i) k ≤ (1 - J) f` and `1 < i + f < 1 + d`. Choose numbers
`x`, `z`, `X`, `Z` with `x + z ≥ 1`, `X, Z ≥ 0` such that
* the view `w = e - x p - z g` shows the outline `0 5 3 6`, or it shows `0 5 2 6` and `b (X + Z) ≤ a - 1 - m`;
* the view `T = e + X p + Z g` shows `1 5 4 6`, weakly, and some view `e + α p + β g` shows it strictly (so `T` is a limit of such views);
* `c (X + Z) ≤ J + k - 1`, `c X ≤ J`, `c Z ≤ k`.
Then every image of the solid under a linear bijection is locally Rupert.

Why: Suppose that the solid is not locally Rupert. The last condition gives nonnegative weights on the two diagonals for the direction `T`, so it rises at `w`: `⟪w, T⟫ > 0`. But `-w = x p + z g - e` is a combination
with nonnegative coefficients of `p - e`, `g - e` and `e`, and at `T` the apices are at least as high as `1` and `4`: `⟪T, -w⟫ ≥ 0`. -/
def BipyramidWithTwoTiltedViewsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k px pz X Z α β : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    (1 - i) * k ≤ (1 - J) * f → 1 < i + f → i + f < 1 + d →
    ShowsAPDQ U V ((x 4 - x 3) - px • (x 5 - x 3) - pz • (x 6 - x 3)) ∨
      ShowsAPCQ U V ((x 4 - x 3) - px • (x 5 - x 3) - pz • (x 6 - x 3)) ∧ b * (X + Z) ≤ a - 1 - m →
    1 ≤ px + pz → 0 ≤ X → 0 ≤ Z →
    ShowsBPEQ U V ((x 4 - x 3) + α • (x 5 - x 3) + β • (x 6 - x 3)) →
    ShowsBPEQWeakly U V ((x 4 - x 3) + X • (x 5 - x 3) + Z • (x 6 - x 3)) →
    c * (X + Z) ≤ J + k - 1 → c * X ≤ J → c * Z ≤ k →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **The two diagonals of `0 5 2 6` cross in the view.** The solid and the letters are as in `BipyramidWithThreeTiltedViewsLocally`. Suppose that `c (a - 1 - m) = b (J + k - 1)` and that the view
`w = e - x p - z g` with `c (x + z) + J + k - 1 > 0` shows the outline `0 5 2 6`. Then every image of the solid under a linear bijection is locally Rupert.

Why: Both diagonals of the outline at `w` go through one point of the picture, at the same height. So each of them is in front: `x 0 - x 5` and `x 5 - x 0` both rise. -/
def BipyramidWithCrossingDiagonalsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k px pz : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    c * (a - 1 - m) = b * (J + k - 1) → 0 < c * (px + pz) + (J + k - 1) →
    ShowsAPCQ U V ((x 4 - x 3) - px • (x 5 - x 3) - pz • (x 6 - x 3)) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **Two quadrilateral views on one line of views.** A bipyramid over a pentagon: the pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V`
are the outer normals of the faces at `5` and at `6`. The nine letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis
`p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`, `x 0 - x 3 = J p + c e + k g`,
`x 1 - x 3 = i p - d e + f g`. Suppose that `(1 - i) k ≤ (1 - J) f` (the face `0 1 5` does not slope the other way), `J + k ≥ 1`, `a - 1 ≥ m` and `i + f < 1 + d`,
and that `a (b f - d m) + (b (1 - i) - d (a - 1)) (b - 1 - m) > 0`. Then every image of the solid under a linear bijection is locally Rupert. No length or angle is involved.

The last condition holds by itself if `b ≤ 1 + m`, and also if `b (1 - i) ≥ d (a - 1)`.

Why: Next to the view `e` the outline is `1 5 4 6`. There is a view `w = e - x p - z g` with `x, z > 0` and `x + z ≥ 1`, next to `x = min 1 (1 / b)`, where the outline
is the quadrilateral `0 5 3 6` (if `b < 1 + m`) or `0 5 2 6` (if `b ≥ 1 + m`). Now `BipyramidWithTwoTiltedViewsLocally` applies with `X = Z = 0`. -/
def BipyramidWithTwoViewsOnLineLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    (1 - i) * k ≤ (1 - J) * f → 1 ≤ J + k → m ≤ a - 1 → i + f < 1 + d →
    0 < a * (b * f - d * m) + (b * (1 - i) - d * (a - 1)) * (b - 1 - m) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **Three views that cancel, one of them far out in the region of the outline `0 5 2 6`.** A bipyramid over a pentagon: the pentagon is `0 1 2 3 4`, the apices are
`5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`. The nine letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis
`p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`, `x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`.
The numbers `s`, `H`, `s0`, `G`, `u`, `N`, `v` are values of the face normals, given by their equations. Suppose:

* `(1 - i) k < (1 - J) f` (so `s > 0`), `b s < m`, `v < s` and `b (J + k - 1) < c (a - 1 - m)`;
* `b s0 ≤ H + m`, `k + (1 - J - c) m ≤ k b` and `1 - c - k + J m ≤ J b`;
* there are `X`, `Z` with `b X > 1`, `b Z > m` and five more linear inequalities, such that `X + Z` is larger than the bound `W + (W - s) ((a - 1 - m) / b + q) / (s - q)`.
  Here `W = (1 + m) / b` and `q = (1 - J - k) / c`.

Then every image of the solid under a linear bijection is locally Rupert. No length or angle is involved. The seven inequalities for `X`, `Z`, together with
`X > 1 / b` and `Z > m / b`, say that the outline at the view `e - X p - Z g` is `0 5 2 6`.

Why: Put `t = (s - q) / (W - q)`, `w0 = e - p / b - (m / b) g`, `v = t w0`, `v' = t (e - X p - Z g)` and `T = e - s g`. The view `w0` is a limit of views with the
outline `0 5 2 6`, and `-T` is a limit of views with the outline `1 5 3 6`. Suppose that the solid is not locally Rupert. Then a direction from the diagonal behind to the
diagonal in front has a positive product with the view. The direction `v' - v` belongs to the diagonals of `1 5 3 6`, and `T - v`, `v' - T` belong to the diagonals of
`0 5 2 6`. So `⟪v' - v, -T⟫ ≥ 0`, `⟪T - v, v'⟫ > 0` and `⟪v' - T, v⟫ ≥ 0`. These three products add up to zero. The bound on `X + Z` is used for the last one. -/
def BipyramidWithViewBeyondBoundLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s H s0 G u N v X Z W q : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < J → J < 1 →
    s * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 →
    G * (b * f - d * m) = b * (1 - i) - d * (a - 1) → u * b = m * G + 1 - a →
    N * (i * b - d) = b * (1 - f) + d * (m - a) → v * b = N + m - a →
    (1 - i) * k < (1 - J) * f → b * s < m → v < s → b * (J + k - 1) < c * (a - 1 - m) →
    b * s0 ≤ H + m → k + (1 - J - c) * m ≤ k * b → 1 - c - k + J * m ≤ J * b →
    1 < b * X → m < b * Z → s0 < H * X + Z → u < X + G * Z → v < N * X + Z →
    k * X + (1 - J - c) * Z < k → (1 - c - k) * X + J * Z < J →
    W * b = 1 + m → q * c = 1 - J - k → (W - s) * ((a - 1 - m) / b + q) < (X + Z - W) * (s - q) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

end TiltedViews

section PentagonViews

/-- **One pentagonal view and three quadrilateral ones.** A bipyramid over a pentagon: the pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`.
The nine letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`,
`x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`. The letters `G`, `N`, `H`, `s₀` are given by four linear equations. Put `r = m / b`. Suppose:
* `(1 - i) k ≤ (1 - J) f`, `i + f < 1 + d`, `m (1 - i) < (a - 1) f` and `s₀ b < m`;
* `i (b - m) + f - d ≥ 0`;
* there is a position `X ≥ (a - 1) / b` of the pentagonal view with `s₀ + H X > r`, `1 + ((1 - c - k) / J) X > r` and `N X + v < r`, where `v = (N + m - a) / b`;
* there is a tilt `Y > 0` with `u + G Y < 0`, `v + Y < 0` and `1 + ((1 - J - c) / k) Y > 0`, where `u = (m G + 1 - a) / b`;
* with `B₁ = f X / r`: `s₀ ((1 - i) + Y B₁ + max (d - f) 0 (1 + Y)) < Y (B₁ - (1 - i))`.
Then every image of the solid under a linear bijection is locally Rupert. No view has to be checked: all outlines which are used exist under these inequalities.

Why: Suppose that the solid is not locally Rupert. In the outline of a view, a direction which turns no corner the other way rises. (1) At the view `e - s₀ g` the outline is `0 5 3 6`, and `-p` rises: `e·p ≤ s₀ p·g`.
(2) At the view `e` the outline is `1 5 4 6`, and `p - e` and `g - e` rise: `|e|² ≤ e·p` and `|e|² ≤ e·g`. (3) At the view `e + Y g` the outline is the same, and `5 - 1` rises. (4) At the view `e + X p - r g`
the outline is the limit of the pentagon `1 2 3 4 6`, and `e - g` rises. Add `f Y / r` times the row (4) to the row (3): the terms with `|g|²` cancel. What is left, with (1) and (2), contradicts the last inequality.

The view of (4) lies on the plane of the face `2 3 5`. At `X = (a - 1) / b` it is the direction from `2` to `5`, and there `N X + v < r` holds by itself; it also holds by itself if `N ≤ 0`.
The right side of the last inequality minus the left side grows with `X`, so the best `X` is the largest one which the other conditions allow. -/
def BipyramidWithPentagonViewLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k G N H s₀ X Y : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    G * (b * f - d * m) = b * (1 - i) - d * (a - 1) → N * (i * b - d) = b * (1 - f) + d * (m - a) → i * H - d * s₀ + f = 1 → J * H + c * s₀ + k = 1 →
    (1 - i) * k ≤ (1 - J) * f → i + f < 1 + d → m * (1 - i) < (a - 1) * f → s₀ * b < m →
    0 ≤ i * (b - m) + f - d → (a - 1) / b ≤ X → m / b < s₀ + H * X → m / b < 1 + (1 - c - k) / J * X → N * X + (N + m - a) / b < m / b →
    0 < Y → (m * G + 1 - a) / b + G * Y < 0 → (N + m - a) / b + Y < 0 → 0 < 1 + (1 - J - c) / k * Y →
    s₀ * ((1 - i) + Y * (f * X / (m / b)) + max (d - f) 0 * (1 + Y)) < Y * (f * X / (m / b) - (1 - i)) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **One pentagonal view and four quadrilateral ones.** A bipyramid over a pentagon: the pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`.
The nine letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`,
`x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`. The letters `s`, `R`, `H`, `s₀`, `G`, `N`, `n` are given by linear equations. Put `u = (m G + 1 - a) / b` and `v = (N + m - a) / b`.
Suppose that `1 < b` and `s₀ b < m`, and that there is a tilt `y > 0` with:
* `y R < s` and `y b < 1`;
* `u < G s`, `u - y < G (s - R y)`, `v < s`, `v - N y < s - R y` and `v < N`;
* with `D₀ = H - (s₀ - s) / y` and `A₀ = R + (s₀ - s) / y`: `s < D₀` and `A₀ - s₀ < n (1 - s / D₀)`.
Then every image of the solid under a linear bijection is locally Rupert. No view has to be checked: all outlines which are used exist under these inequalities.

Why: Suppose that the solid is not locally Rupert. In the outline of a view, a direction which turns no corner the other way rises. (1) At the view `e - s₀ g` the outline is `0 5 3 6`, and `-p` rises: `e·p ≤ s₀ p·g`.
(2) At the view `e - s g` the outline is `1 5 3 6`, and `g` rises: `s |g|² ≤ e·g`. (3) At the view `e - y p - (s - R y) g` the outline is the same, and `p` rises: `y |p|² + (s - R y) p·g ≤ e·p`.
(4) At the view `e - y p - (s₀ - H y) g` the outline is that of (1), and `-g` rises: `e·g ≤ y p·g + (s₀ - H y) |g|²`. (5) At the view `p - e` the outline is the limit of the pentagon `2 3 4 0 6`, and `p - n g` rises:
`(p - e)·(p - n g) ≥ 0`. By (1) and (3), `p·g > 0` and `|p|² - e·p ≤ (A₀ - s₀) p·g`. By (2) and (4), `e·g ≤ (s / D₀) p·g`. So (5) contradicts the last inequality. -/
def BipyramidWithSecondPentagonViewLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s R H s₀ G N n y : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    s * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → (1 - i) * R = f - d * s → i * H - d * s₀ + f = 1 → J * H + c * s₀ + k = 1 →
    G * (b * f - d * m) = b * (1 - i) - d * (a - 1) → N * (i * b - d) = b * (1 - f) + d * (m - a) → n * (b * J + c) = b * (1 - k) + c * (a - m) →
    1 < b → s₀ * b < m → 0 < y → y * R < s → y * b < 1 →
    (m * G + 1 - a) / b < G * s → (m * G + 1 - a) / b - y < G * (s - R * y) → (N + m - a) / b < s → (N + m - a) / b - N * y < s - R * y → (N + m - a) / b < N →
    s < H - (s₀ - s) / y → R + (s₀ - s) / y - s₀ < n * (1 - s / (H - (s₀ - s) / y)) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **A shorter cancellation with one pentagonal view.** A bipyramid over a pentagon: the pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`.
The nine letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`,
`x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`. The letters `N`, `H`, `s₀` are given by three linear equations. Put `r = m / b` and `v = (N + m - a) / b`. Suppose:
* `(1 - i) k ≤ (1 - J) f`, `i + f < 1 + d`, `m (1 - i) < (a - 1) f`, `s₀ b < m ≤ b` and `v < 0`;
* `i (b - m) + f - d ≥ 0`;
* there is a position `X ≥ (a - 1) / b` of the pentagonal view with `s₀ + H X > r`, `1 + ((1 - c - k) / J) X > r`, `N X + v < r` and `k X (1 - s₀) > (1 - J) (r - s₀) + (c + k) (1 - r) s₀`.
Then every image of the solid under a linear bijection is locally Rupert. No view has to be checked: all outlines which are used exist under these inequalities.

Why: Suppose that the solid is not locally Rupert. In the outline of a view, a direction which turns no corner the other way rises. (1) At the view `e - s₀ g` the outline is `0 5 3 6`, and `-p` rises: `e·p ≤ s₀ p·g`.
(2) At the view `e` the outline is `1 5 4 6`, and `p - e` and `g - e` rise: `|e|² ≤ e·p` and `|e|² ≤ e·g`. (3) At the view `e + X p - r g` the outline is the limit of the pentagon `1 2 3 4 6`, and `e - g` rises.
(4) At the view `e - r g` the outline is `0 5 3 6` again, and `0 - 5` rises. Add `k` times the row (3) to the row (4): the terms with `|g|²` cancel. What is left, with (1) and (2), contradicts the last inequality.

Only the term `k X (1 - s₀)` of the last inequality depends on `X`, so the best `X` is the largest one which the other conditions allow.
No tilt of the view of (2) is needed, in contrast to `BipyramidWithPentagonViewLocally`. -/
def BipyWithShortPentagonCancellationLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k N H s₀ X : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    N * (i * b - d) = b * (1 - f) + d * (m - a) → i * H - d * s₀ + f = 1 → J * H + c * s₀ + k = 1 →
    (1 - i) * k ≤ (1 - J) * f → i + f < 1 + d → m * (1 - i) < (a - 1) * f → s₀ * b < m → m ≤ b →
    0 ≤ i * (b - m) + f - d → (N + m - a) / b < 0 → (a - 1) / b ≤ X → m / b < s₀ + H * X → m / b < 1 + (1 - c - k) / J * X → N * X + (N + m - a) / b < m / b →
    (1 - J) * (m / b - s₀) + (c + k) * (1 - m / b) * s₀ < k * X * (1 - s₀) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

end PentagonViews

section CapSplitAndSqueeze

/-! ## One wrong sign below the cap, and bipyramids squeezed by two labels -/

open scoped RealInnerProductSpace

/-- **Two labels and one view with the outline `BCDEQ`.** A bipyramid over a pentagon: the pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`.
The nine letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`,
`x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`. The letters `s`, `R`, `H`, `s₀`, `G`, `N`, `n` are given by linear equations. Put `u = (m G + 1 - a) / b`, `v = (N + m - a) / b`, `r = m / b`,
`F = (1 - J - c) / k` and `I = (1 - c - k) / J`. Suppose that `s₀ b < m`, and that there is a tilt `y > 0` with:
* `y R < s` and `y b < 1`;
* `u < G s`, `u - y < G (s - R y)`, `v < s` and `v - N y < s - R y`;
* with `D₀ = H - (s₀ - s) / y`: `0 < D₀` and `y + (s₀ - H y) < 1`.
Finally let `n i = 1 + d - f`, let the view `p + t e - Z g` have the signs of the outline `1 2 3 4 6` (the seven strict inequalities before the main one; the sign of face `3 4 6` is automatic, those of `0 1 5` and `0 4 5` are not needed),
and let `D₀ (R + (s₀ - s) / y + s₀ t - Z) < n (D₀ + s t - Z)`.
Then every image of the solid under a linear bijection is locally Rupert.

Why: Suppose that the solid is not locally Rupert. In the outline of a view, a direction which turns no corner the other way rises. The views `e - s₀ g` and `e - y p - (s₀ - H y) g` (outline `0 5 3 6`)
and `e - s g` and `e - y p - (s - R y) g` (outline `1 5 3 6`) bound the metric. At the view `p + t e - Z g` the direction `p - n g` turns no corner the other way, and the metric bounds give that it does not rise. -/
def BipyramidTwoLabelsAndViewBCDEQLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s R H s₀ G N n y t Z : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    s * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → (1 - i) * R = f - d * s → i * H - d * s₀ + f = 1 → J * H + c * s₀ + k = 1 →
    G * (b * f - d * m) = b * (1 - i) - d * (a - 1) → N * (i * b - d) = b * (1 - f) + d * (m - a) → n * i = 1 + d - f →
    s₀ * b < m → 0 < y → y * R < s → y * b < 1 →
    (m * G + 1 - a) / b < G * s → (m * G + 1 - a) / b - y < G * (s - R * y) → (N + m - a) / b < s → (N + m - a) / b - N * y < s - R * y →
    0 < H - (s₀ - s) / y → y + (s₀ - H * y) < 1 →
    0 < 1 + (m * G + 1 - a) / b * t - G * Z → m / b * t < Z → 0 < Z →
    0 < H + s₀ * t - Z → N + (N + m - a) / b * t - Z < 0 → -b < t → Z < (1 - c - k) / J + t →
    (H - (s₀ - s) / y) * (R + (s₀ - s) / y + s₀ * t - Z) < n * (H - (s₀ - s) / y + s * t - Z) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **Two labels and one view with the outline `AQCDE`.** A bipyramid over a pentagon: the pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`.
The nine letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`,
`x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`. The letters `s`, `R`, `H`, `s₀`, `G`, `N`, `n` are given by linear equations. Put `u = (m G + 1 - a) / b`, `v = (N + m - a) / b`, `r = m / b`,
`F = (1 - J - c) / k` and `I = (1 - c - k) / J`. Suppose that `s₀ b < m`, and that there is a tilt `y > 0` with:
* `y R < s` and `y b < 1`;
* `u < G s`, `u - y < G (s - R y)`, `v < s` and `v - N y < s - R y`;
* with `D₀ = H - (s₀ - s) / y`: `0 < D₀` and `y + (s₀ - H y) < 1`.
Finally let `n (b J + c) = b (1 - k) + c (a - m)`, let the view `p + t e - Z g` have the signs of the outline `2 3 4 0 6` (the seven strict inequalities before the main one; the sign of face `3 4 6` is automatic, those of `0 1 5` and `1 2 5` are not needed),
and let `D₀ (R + (s₀ - s) / y + s₀ t - Z) < n (D₀ + s t - Z)`.
Then every image of the solid under a linear bijection is locally Rupert.

Why: Suppose that the solid is not locally Rupert. In the outline of a view, a direction which turns no corner the other way rises. The views `e - s₀ g` and `e - y p - (s₀ - H y) g` (outline `0 5 3 6`)
and `e - s g` and `e - y p - (s - R y) g` (outline `1 5 3 6`) bound the metric. At the view `p + t e - Z g` the direction `p - n g` turns no corner the other way, and the metric bounds give that it does not rise. -/
def BipyramidWithTwoLabelsAndViewQCDELocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s R H s₀ G N n y t Z : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    s * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → (1 - i) * R = f - d * s → i * H - d * s₀ + f = 1 → J * H + c * s₀ + k = 1 →
    G * (b * f - d * m) = b * (1 - i) - d * (a - 1) → N * (i * b - d) = b * (1 - f) + d * (m - a) → n * (b * J + c) = b * (1 - k) + c * (a - m) →
    s₀ * b < m → 0 < y → y * R < s → y * b < 1 →
    (m * G + 1 - a) / b < G * s → (m * G + 1 - a) / b - y < G * (s - R * y) → (N + m - a) / b < s → (N + m - a) / b - N * y < s - R * y →
    0 < H - (s₀ - s) / y → y + (s₀ - H * y) < 1 →
    m / b * t < Z → 0 < Z → 0 < 1 + t - (1 - J - c) / k * Z →
    0 < H + s₀ * t - Z → 0 < N + (N + m - a) / b * t - Z → -b < t → (1 - c - k) / J + t < Z →
    (H - (s₀ - s) / y) * (R + (s₀ - s) / y + s₀ * t - Z) < n * (H - (s₀ - s) / y + s * t - Z) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

end CapSplitAndSqueeze

section ApexEdgeBipyramids

/-! ## Bipyramids over a pentagon: apex edges and slopes along a face plane -/

open scoped RealInnerProductSpace

/-- **Two slopes along a face plane.** A bipyramid over a pentagon: The pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`.
The nine letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`,
`x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`. Here `0 < c`, `0 < d`, `i < J < 1`, and the letters `N`, `H`, `s₀` are given by
`N (i b - d) = b (1 - f) + d (m - a)`, `i H - d s₀ + f = 1`, `J H + c s₀ + k = 1`. Let `r = m / b`, and let `s`, `l`, `L` be numbers such that
* `(1 - i) k ≤ (1 - J) f`, `i + f ≤ 1 + d`, `m (1 - i) < (a - 1) f` and `N + m < a`;
* `s₀ < s < r`, `1 ≤ c + k`, `k + c r ≤ 1` and `b s (1 - J - c) < k (b - 1)`;
* `0 ≤ l < L`, `a < N (b l + 1)`, `r < H l + s₀` and `r < 1 + ((1 - c - k) / J) L`;
* `c ≤ b (J + (c + k - 1) + s (1 - k - c r) / r)`;
* `(s (c - c s - (1 - k) (1 - s / r) - c / b) + (1 - k) / b + (1 - k) s l / r) (l / (r (L - l) (1 - s))) + (1 - k) s l / r² < J`. This holds if `L` is much larger than `l` and `J` is not small.
Then every image of the solid under a linear bijection is locally Rupert. No view has to be checked: All outlines which are used exist under these inequalities.
Example: `a = 57`, `b = 60`, `m = 56`, `i = 8 / 17`, `d = 17 / 30`, `f = 13 / 24`, `J = 11 / 12`, `c = 14 / 15`, `k = 2 / 29`, with `s = 1 / 20`, `l = 6 / 5`, `L = 11 / 5`.

Why: Suppose that the solid is not locally Rupert. In a quadrilateral outline the diagonal in front is higher than the other one. (1) The views with the outline `0 5 3 6` near `e - s g` and `e - r g`
bound `p·(e - s g)` and `p·(e - r g)` from one side. (2) The plane of the face `2 3 5` consists of the views `e + t p - r g`; there the outline `2 3 4 6` exists for `t = l` and `t = L`. The difference
`e·v - g·v` of such a view `v` is linear in `t`; it is at most `l |p|² / m` at `t = l` and it is not negative at `t = L`. So the interval `L - l` bounds `p·g` by a small multiple of `|p|²`.
(3) The view `e - p / b - s g` and the view `e` then give `J |p|² / b` at most a smaller multiple of `|p|²`. -/
def BipyramidWithFacePlaneSlopeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k N H s0 r s l L : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    N * (i * b - d) = b * (1 - f) + d * (m - a) → i * H - d * s0 + f = 1 → J * H + c * s0 + k = 1 → r * b = m →
    (1 - i) * k ≤ (1 - J) * f → i + f ≤ 1 + d → m * (1 - i) < (a - 1) * f → N + m < a →
    s0 < s → s < r → 1 ≤ c + k → k + c * r ≤ 1 → b * s * (1 - J - c) < k * (b - 1) →
    0 ≤ l → a < N * (b * l + 1) → r < H * l + s0 → l < L → r < 1 + (1 - c - k) / J * L →
    c ≤ b * (J + (c + k - 1) + s * (1 - k - c * r) / r) →
    (s * (c - c * s - (1 - k) * (1 - s / r) - c / b) + (1 - k) / b + (1 - k) * s * l / r) * (l / (r * (L - l) * (1 - s))) + (1 - k) * s * l / r ^ 2 < J →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **Two slopes along a face plane, with two outlines.** The solid and the letters are those of `BipyramidWithFacePlaneSlopeLocally`. The view `e` is not used, so `i + f ≤ 1 + d`, `m (1 - i) < (a - 1) f`
and `N + m < a` are not needed; `s ≤ r` is enough, and `k + c r ≤ 1` is written `k + c r + t = 1` with `0 ≤ t ≤ J`. Instead there are two inequalities: `(1 - c / b) t² ≤ (t + c (r - s)) (J - c l)` and
`t ((r - s) (J - t) + ((1 - t) t + c (r - s)) / b) (l / (r (L - l) (1 - s))) < (t + c (r - s)) (J - c l) - t² J`, in which `l / (r (L - l) (1 - s))` is the bound of `p·g` in units of `|p|² / b`. The second condition on `b` is asked at both views `s` and `r`.
Example: the shape above, with `s = 1 / 20`, `l = 24 / 25`, `L = 12`.

Why: The bound of `p·g` is the one of `BipyramidWithFacePlaneSlopeLocally`. Then the views `e - p / b - r g`, `e - p / b - s g` and `e - s g` with the outline `0 5 3 6`, together with the row of the vertex `2`
in the view `e + l p - r g`, leave a positive multiple of `|p|²` below a multiple of `p·g`. -/
def BipyramidTwoSlopesAlongFacePlaneLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k N H s0 r s l L t : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    N * (i * b - d) = b * (1 - f) + d * (m - a) → i * H - d * s0 + f = 1 → J * H + c * s0 + k = 1 → r * b = m →
    (1 - i) * k ≤ (1 - J) * f → s0 < s → s ≤ r → 1 ≤ c + k → b * s * (1 - J - c) < k * (b - 1) → b * r * (1 - J - c) < k * (b - 1) →
    0 ≤ l → a < N * (b * l + 1) → r < H * l + s0 → l < L → r < 1 + (1 - c - k) / J * L →
    k + c * r + t = 1 → 0 ≤ t → t ≤ J → (1 - c / b) * t ^ 2 ≤ (t + c * (r - s)) * (J - c * l) →
    t * ((r - s) * (J - t) + ((1 - t) * t + c * (r - s)) / b) * (l / (r * (L - l) * (1 - s))) < (t + c * (r - s)) * (J - c * l) - t ^ 2 * J →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **The heights along the apex edge and two views.** A bipyramid over a pentagon: The pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`.
The nine letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`,
`x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`. Here `0 < c`, `0 < d`, `i < J < 1`, and the numbers `H`, `s₀`, `s₁` are given by
`J H + c s₀ + k = 1`, `i H - d s₀ + f = 1`, `s₁ (c (1 - i) + d (1 - J)) = (1 - J) f - (1 - i) k`. Suppose that
* `0 < s₁`, `b s₁ < m` and `0 < b (1 - i) - d (a - 1)`;
* `b < 1`, `1 ≤ a`, `b s₀ < H`, `1 - c - k < b J` and `m < a - 1 + b`;
* `(a - 1) f ≤ (1 - i) m`, `1 - f < i (a - m)` and `1 + d ≤ i + f`;
* `i b - d < b (1 - f) < d`.
Then every image of the solid under a linear bijection is locally Rupert.
Example: `a = 7 / 6`, `b = 2 / 7`, `m = 3 / 11`, `i = 1 / 3`, `d = 1 / 11`, `f = 8 / 9`, `J = 2 / 3`, `c = 9 / 11`, `k = 1 / 5`.

Why: Suppose that the solid is not locally Rupert. Let `X`, `S` be the coordinates of `5` and `4` along the edge from `3` to `6`. The theorem of the heights along an apex edge gives `(a - 1) X ≤ m - b S`,
`0 < S` and `p·e ≤ S X |g|²`. The view `p - b e` has the outline `0 6 3 4`, or is a limit of such views, and there the diagonal from `0` to `3` is in front: so `X ≤ b S`, and then `a X ≤ m`.
The view `e` is a limit of views with the outline `1 2 5 4 6`. With `ρ = max 0 (1 - f - m l)`, where `l = (i + f - d - 1) / (a - 1 + b - m)`, the direction `(x 1 - x 6) + ρ (x 6 - x 2)` turns no corner the other
way, so its height in this view is not negative. With the Cauchy-Schwarz inequality `|e|² ≥ S² |g|²` this is `0 ≤ α X - d' S - γ` with `α = i - ρ / a`, `d' = d - b ρ / a` and `γ = 1 - f - ρ + m ρ / a`.
But `α - d' / b = i - d / b` is less than `1 - f`, and `γ ≥ m (1 - f) / a`: the right side is negative. -/
def BipyApexEdgeHeightsAndTwoViewsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k →
    0 < s1 → b * s1 < m → 0 < b * (1 - i) - d * (a - 1) →
    b < 1 → 1 ≤ a → b * s0 < H → 1 - c - k < b * J → m < a - 1 + b →
    (a - 1) * f ≤ (1 - i) * m → 1 - f < i * (a - m) → 1 + d ≤ i + f → i * b - d < b * (1 - f) → b * (1 - f) < d →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- There is a bound `u` for the height of `4` along the edge `36`: the number `s₀`, or a number from the point `(t, s₀ - H t)` of the wall of the face `016`. -/
def CeilingAtAnApexEdge (a b m J c k H s0 U : ℝ) : Prop :=
  s0 ≤ U ∨ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ b * t ≤ 1 ∧ H * t ≤ s0 ∧ b * (s0 - H * t) < m ∧ (1 - c - k) / J * t + (s0 - H * t) < 1 ∧ 1 ≤ J + c ∧ 1 ≤ a ∧
    t * m + (a - 1) * (s0 - H * t) ≤ (a - 1 + b * t) * U

/-- **A low ceiling at an apex edge.** A bipyramid over a pentagon: The pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`.
The letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`, `x 0 - x 3 = J p + c e + k g`,
`x 1 - x 3 = i p - d e + f g`. The numbers `H`, `s₀` belong to the face `016`, `s₁` to the face `015`:
`J H + c s₀ + k = 1`, `i H - d s₀ + f = 1`, `s₁ (c (1 - i) + d (1 - J)) = (1 - J) f - (1 - i) k`. Suppose that `0 < c`, `0 < d`, `i < J < 1`, `0 < s₁`, `b s₁ < m`,
`1 - f - i (a - m) < (i b - d) s₁`, and that `K = b (1 - i) - d (a - 1)` is positive. The number `u` is a bound of the height of `4` along the edge `36`
(`CeilingAtAnApexEdge`: `s₀`, or a number from a point `t` of the wall of the face `016`), and `u < s₁`. Then the solid is locally Rupert, for all lengths and angles.
Example: `J = 2/3`, `c = 1`, `k = 1/3`, `i = 1/2`, `d = 1/3`, `f = 4/5`, `a = 5`, `b = 3`, `m = 1`, `H = 38/65`, `s₀ = 18/65`, `s₁ = 9/55`, `t = 1/3`, `u = 43/325`.

Why: In the view `e - t p - (s₀ - H t) g` with the outline `0 5 3 6` the edge `30` is in front of `56`: The height of `4` along `36` is at most `t X + s₀ - H t`, where `X` is the height of `5`.
The heights at the edge `36` give `(a - 1) X ≤ m - b S` and `s₁ ≤ S` for this height `S` of `4`. -/
def BipyramidWithLowCeilingAtApexEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 u : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 < s1 → b * s1 < m →
    1 - f - i * (a - m) < (i * b - d) * s1 → 0 < b * (1 - i) - d * (a - 1) → CeilingAtAnApexEdge a b m J c k H s0 u → u < s1 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **The heights of both apex edges.** The solid, the letters and the conditions up to `K > 0` are those of `BipyramidWithLowCeilingAtApexEdgeLocally`. Moreover `N` is the letter of the face `126`, `N (i b - d) = b (1 - f) + d (m - a)`,
and it is positive; `R` belongs to the face `015`, `(1 - i) R = f - d s₁`; and `u` is a bound of the height of `4` along `36` as before. Suppose that `b s₁ < R` and `(R - b s₁) u < (a - m) s₁`, or that
`R ≤ b s₁` and `R - b s₁ < a - m`. Then the solid is locally Rupert, for all lengths and angles.
Example of the first case: `J = 2/3`, `c = 7/6`, `k = 1/3`, `i = 6/11`, `d = 1/4`, `f = 3/4`, `a = 7/3`, `b = 3`, `m = 1`, `H = 121/212`, `s₀ = 13/53`, `s₁ = 13/81`, `N = 55/183`,
`R = 253/162`, `u = 194/1113` (from `t = 1/3`; here `u = s₀` is not enough). Example of the second case: `J = 2/3`, `c = 1/2`, `k = 1/4`, `i = 1/2`, `d = f = 1`, `a = 3`, `b = 8`, `m = 4`, `H = 9/11`,
`s₀ = 9/22`, `s₁ = 5/14`, `N = 1/3`, `R = 9/7`, `u = s₀`.

Why: In the view `e - t p - (s₁ - R t) g` of the face `015`, with the outline `1 5 3 6`, the point `5` is not below `3`: Here `t = s₁ / R` in the first case and `t = 1 / b` in the second one.
In the view along the edge `35` the point `2` is not below `6`. With the bound of the height of `4` these two comparisons contradict each other. -/
def BipyramidHeightsOfBothApexEdgesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 N R u : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 < s1 → b * s1 < m →
    1 - f - i * (a - m) < (i * b - d) * s1 → 0 < b * (1 - i) - d * (a - 1) → N * (i * b - d) = b * (1 - f) + d * (m - a) → 0 < N → (1 - i) * R = f - d * s1 →
    CeilingAtAnApexEdge a b m J c k H s0 u → (b * s1 < R ∧ (R - b * s1) * u < (a - m) * s1) ∨ (R ≤ b * s1 ∧ R - b * s1 < a - m) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **A height at an apex edge and a view tilted from a ring edge.** The solid, the letters and the conditions up to `K > 0` are those of `BipyramidWithLowCeilingAtApexEdgeLocally`, and `u` is a bound of the height of `4` along `36`.
Moreover `i + f ≤ 1 + d`, `m (1 - i) < (a - 1) f` and `N + m < a`, where `N` is the letter of the face `126`. There is a number `y ≥ 0` with `(m G + 1 - a) / b + G y < 0`, `(N + m - a) / b + y < 0` and
`0 < 1 + y (1 - J - c) / k`, where `G (b f - d m) = K`. Finally `((1 - i + d) s + (1 - i) y) (m - b s) + (a - 1) d y s < (a - 1) f (s + y)` for all `s` with `s₁ ≤ s ≤ u`. Then the solid is locally Rupert,
for all lengths and angles. Example: `J = 1/2`, `c = 1`, `k = 1/2`, `i = 1/3`, `d = 2`, `f = 3/2`, `a = 3`, `b = 7`, `m = 2`,
`H = 3/8`, `s₀ = u = 5/16`, `s₁ = 1/4`, `N = -33/2`, `G = 4/39`, `y = 1/2`.

The case `y = 0`, `u = s₀` needs no tilted view: There the conditions on `y` hold by themselves, and the last one follows from `(1 - i + d) (m - b s₁) < (a - 1) f`.

Why: The views `e` and `e + y g` have the outline `1 5 4 6`. Two of their rows bound the heights of `4` and `5` along the edge `36` from below. -/
def BipyramidApexEdgeHeightTiltedViewLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 N G y u : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 < s1 → b * s1 < m →
    1 - f - i * (a - m) < (i * b - d) * s1 → 0 < b * (1 - i) - d * (a - 1) → N * (i * b - d) = b * (1 - f) + d * (m - a) → G * (b * f - d * m) = b * (1 - i) - d * (a - 1) →
    i + f ≤ 1 + d → m * (1 - i) < (a - 1) * f → N + m < a → 0 ≤ y → (m * G + 1 - a) / b + G * y < 0 → (N + m - a) / b + y < 0 → 0 < 1 + (1 - J - c) / k * y →
    CeilingAtAnApexEdge a b m J c k H s0 u →
    (∀ s, s1 ≤ s → s ≤ u → ((1 - i + d) * s + (1 - i) * y) * (m - b * s) + (a - 1) * d * y * s < (a - 1) * f * (s + y)) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- The view `e - t p - z g` has the outline `0 5 3 6`. -/
def OutlineToTheOtherApex (b m i d f J c k H s0 s1 t z : ℝ) : Prop :=
  0 < t ∧ b * t < 1 ∧ 0 < z ∧ b * z < m ∧ s1 - (f - d * s1) / (1 - i) * t < z ∧ 0 < 1 - t - (1 - J - c) / k * z ∧ s0 - H * t < z ∧
    0 < 1 - (1 - c - k) / J * t - z

/-- The view `e - t p - z g` has the outline `0 5 2 6`. -/
def OutlineThroughTheMiddleVertex (a b m i d f J c k H s0 s1 t z : ℝ) : Prop :=
  1 < b * t ∧ m < b * z ∧ b * (J + k - 1) ≤ c * (a - 1 - m) ∧ s1 - (f - d * s1) / (1 - i) * t < z ∧ 0 < 1 - t - (1 - J - c) / k * z ∧ s0 - H * t < z ∧
    0 < 1 - (1 - c - k) / J * t - z ∧ -t + (m * ((b * (1 - i) - d * (a - 1)) / (b * f - d * m)) + 1 - a) / b - (b * (1 - i) - d * (a - 1)) / (b * f - d * m) * z < 0 ∧
    -((b * (1 - f) + d * (m - a)) / (i * b - d)) * t + ((b * (1 - f) + d * (m - a)) / (i * b - d) + m - a) / b - z < 0

/-- There is a bound `B` of `p·p / p·g`, the length of the apex edge `35` against its component along `36`. In all cases the view `e` is a limit of views with the outline `1 5 4 6`. Then
either `1 ≤ b` and `B` comes from the limit of the views at `t = 1/b`, `z = 0` (two versions), or `B` comes from a view `e - t p - z g` with the outline `0 5 3 6` or `0 5 2 6`. -/
def BoundOfTheApexEdge (a b m i d f J c k H s0 s1 B : ℝ) : Prop :=
  0 ≤ s1 ∧ (1 - i) * m < (a - 1) * f ∧ 1 - f < i * (a - m) ∧ i + f ≤ 1 + d ∧
    ((1 ≤ b ∧ b * s0 < H ∧ b * s0 < m ∧ 1 - c - k < b * J ∧
        (1 - k + (b * J + (b - 1) * c) * s0 ≤ J * B ∨ (1 ≤ c + k ∧ 1 - k + max 0 (b * J - c + b * (c + k - 1)) * s0 ≤ J * B))) ∨
      (0 < s1 ∧ b * s1 < m ∧ 0 < b * (1 - i) - d * (a - 1) ∧ k ≤ 1 ∧ ∃ t z : ℝ, c * t ≤ J + c ∧
        (OutlineToTheOtherApex b m i d f J c k H s0 s1 t z ∨ OutlineThroughTheMiddleVertex a b m i d f J c k H s0 s1 t z) ∧
        ((J + c - c * t) * s0 + (1 - k) * t - J * z) * f + (1 - k) * z * (1 - i + d) ≤ J * t * B * f))

/-- `h` bounds `p·e / p·g`. Either `h = s₀`, from the limit of views with the outline `0 5 3 6`, or `h` is a ceiling of the height of `4` along `36`. -/
def HeightAlongTheApexDirection (a b m i d J c k H s0 s1 h : ℝ) : Prop :=
  (h = s0 ∧ b * s0 < m ∧ -1 < H) ∨ (0 < s1 ∧ b * s1 < m ∧ 0 < b * (1 - i) - d * (a - 1) ∧ CeilingAtAnApexEdge a b m J c k H s0 h)

/-- **A bounded apex edge.** A bipyramid over a pentagon: The pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`.
The letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`,
`x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`. `H`, `s₀` belong to the face `016` and `s₁` to the face `015`.
Here `0 < c`, `0 < d`, `i < J < 1`, and the three numbers solve
`J H + c s₀ + k = 1`, `i H - d s₀ + f = 1`, `s₁ (c (1 - i) + d (1 - J)) = (1 - J) f - (1 - i) k`.
Suppose that the view `e + x p - z g` has the outline `0 5 3 4`, that is,
`0 < x`, `b z < m`, `s₁ + (f - d s₁) x / (1 - i) < z`, `0 < 1 + x - z (1 - J - c) / k` and `1 + x (1 - c - k) / J < z`. Suppose further that `B` bounds the apex edge, that `h` bounds the height, and that `z > h + x B`.
Then every image of the solid under a linear bijection is locally Rupert.
`B` need not be positive. The condition `0 < b (1 - i) - d (a - 1)` (the sign `K > 0`) is used only for a bound `B` from a view `e - t p - z g` and for a ceiling `h` below `s₀`;
with `h = s₀` and `B` from `t = 1/b` it is not needed.

Example with `t = 1/b`: `J = .32`, `c = .78`, `k = .63`, `i = .16`, `d = .155`, `f = .86`, `a = 1.9`, `b = 1.15`, `m = .9`, `x = .32`, `z = .72`, `B = 1.3`, `h = s₀ = 9/109`.
Example with a view through `2` (here the first kind of bound is too weak): `J = 1/4`, `c = 3/4`, `b = 8`, `r = 1/3 + 1/200`, `m = 8 r`, `a = 1 + m`, `s₁ = 1/1000`, `R = 1 + 15/10⁸`,
`k = .75 (R - s₁)`, `d = 24 s₁ (1 - i)`, `i / (1 - i) = 3 s₁ + (24 s₁² + 15/10⁸) / 1.1`, `f = (1 - i) R + d s₁`, `x = .332`, `z = .338`, and the view `t = .99`, `z = .34`.

Why: Suppose that the solid is not locally Rupert, and let `T`, `X`, `M` be `p·p`, `p·g`, `p·e` divided by `g·g`. In the view `e + x p - z g` the diagonal from `3` to `5` is in front of the one from `0` to `4`,
so `z X ≤ M + x T`. The view `e` gives `e·e ≤ p·e`, `e·e ≤ e·g` and `f e·g ≤ (1 - i) p·e + d e·e`. In the views `e - t p - z g` the vertex `0` is higher than `6`; with the three inequalities this is
`T ≤ B X` and `X > 0`. Also `M ≤ h X`. So `z X ≤ (h + x B) X`, which contradicts `z > h + x B`. -/
def BipyramidWithBoundedApexEdgeLocally : Prop :=
  ∀ (y : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 x z h B : ℝ),
    IsOuterNormal y {0, 1, 5} (U 0) → IsOuterNormal y {1, 2, 5} (U 1) → IsOuterNormal y {2, 3, 5} (U 2) → IsOuterNormal y {3, 4, 5} (U 3) → IsOuterNormal y {0, 4, 5} (U 4) →
    IsOuterNormal y {0, 1, 6} (V 0) → IsOuterNormal y {1, 2, 6} (V 1) → IsOuterNormal y {2, 3, 6} (V 2) → IsOuterNormal y {3, 4, 6} (V 3) → IsOuterNormal y {0, 4, 6} (V 4) →
    y 5 - y 3 = a • (y 2 - y 3) + b • (y 4 - y 3) - m • (y 6 - y 3) → y 0 - y 3 = J • (y 5 - y 3) + c • (y 4 - y 3) + k • (y 6 - y 3) →
    y 1 - y 3 = i • (y 5 - y 3) - d • (y 4 - y 3) + f • (y 6 - y 3) → 0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k →
    0 < x → b * z < m → (f - d * s1) / (1 - i) * x + s1 < z → 0 < 1 + x - (1 - J - c) / k * z → 1 + (1 - c - k) / J * x < z →
    BoundOfTheApexEdge a b m i d f J c k H s0 s1 B → HeightAlongTheApexDirection a b m i d J c k H s0 s1 h → h + x * B < z →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (y j))

/-- **The heights at both apex edges of one vertex.** A bipyramid over a pentagon: The pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`.
The letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`, `x 0 - x 3 = J p + c e + k g`,
`x 1 - x 3 = i p - d e + f g`. The numbers `H`, `s₀` belong to the face `016`, `s₁` to the face `015`:
`J H + c s₀ + k = 1`, `i H - d s₀ + f = 1`, `s₁ (c (1 - i) + d (1 - J)) = (1 - J) f - (1 - i) k`. Suppose that `0 < c`, `0 < d`, `i < J < 1`, `0 < s₁`, `b s₁ < m`,
`1 - f - i (a - m) < (i b - d) s₁`, and that `K = b (1 - i) - d (a - 1)` is positive. If `s₀ < 1` and `c + k < 1`, then the solid is locally Rupert,
for all lengths and angles.
Example: `J = 3/4`, `c = k = 1/4`, `i = d = 1/2`, `f = 1`, `a = 11/4`, `b = 5`, `m = 4`, `H = s₀ = 3/4`, `s₁ = 1/2`.

Why: The heights at the edge `36` show that the angle at `3` between `32` and `35` is acute, and that the product of `34` with `35` is at most `S` times that of `35` with `36`, for the height `S < 1`
of `4` along `36`. So the heights in the view along `35` apply too, with the ring numbered in the other direction. They say that the product of `34` with `35` is at least that of `36` with `35`. -/
def BipyHeightsAtBothApexEdgesVertexLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 < s1 → b * s1 < m →
    1 - f - i * (a - m) < (i * b - d) * s1 → 0 < b * (1 - i) - d * (a - 1) → s0 < 1 → c + k < 1 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **The heights at both apex edges, with `c + k = 1` allowed.** The solid, the letters and the conditions up to `K > 0` are those of `BipyHeightsAtBothApexEdgesVertexLocally`. If `s₀ < 1`, `c + k ≤ 1`, `m < b` and
`m - b s₁ < a - 1`, then the solid is locally Rupert, for all lengths and angles.
Example: `J = c = k = 1/2`, `i = 3/8`, `d = 1/2`, `f = 1`, `a = 3/2`, `b = 2`, `m = 1`, `H = 4/7`, `s₀ = 3/7`, `s₁ = 1/3`.

Why: If `c + k = 1`, the face `046` contains the view along `35`. The row of a view in which `015` is seen almost from the side shows that the height of `5` along `36` is positive. So `4` is higher than `6`
in the view along `35`, and the outline next to this view, on the side on which `046` is hidden, is unimodal. -/
def BipyTwoApexEdgeHeightsFaceInViewLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 < s1 → b * s1 < m →
    1 - f - i * (a - m) < (i * b - d) * s1 → 0 < b * (1 - i) - d * (a - 1) → s0 < 1 → c + k ≤ 1 → m < b → m - b * s1 < a - 1 →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

end ApexEdgeBipyramids

section FurtherPentagonBipyramids

/-! ## Bipyramids over a pentagon: translated, limit and far views -/

/-- **A translated view.** A bipyramid over a pentagon: The pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`.
The letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`,
`x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`. `H`, `s₀` belong to the face `016` and `s₁`, `R` to the face `015`; `G` to the face `125` and `N` to the face `126`.
Here `0 < c`, `0 < d`, `i < J < 1`, `(1 - i) k ≤ (1 - J) f`, `i + f ≤ 1 + d`, and
`J H + c s₀ + k = 1`, `i H - d s₀ + f = 1`, `s₁ (c (1 - i) + d (1 - J)) = (1 - J) f - (1 - i) k`, `(1 - i) R = f - d s₁`, `G (b f - d m) = b (1 - i) - d (a - 1)`,
`N (i b - d) = b (1 - f) + d (m - a)`. Let `u = (m G + 1 - a) / b`, `v = (N + m - a) / b`, `F = (1 - J - c) / k`, `I = (1 - c - k) / J`. Suppose that `v < 0` and that there are
numbers `η > 0`, `h` and `t` with `0 < 1 - h + η`,
`0 < 1 - u h + G η`, `1 - h + F η < 0`, `H - s₀ h + η < 0`, `N - v h + η < 0`, `(m / b) h < η` (the view `p - h e + η g`),
`1 + u (t - h) + G η < 0`, `0 < 1 + t - h + F η`, `0 < H + s₀ (t - h) + η`, `0 < I + t - h + η` (the view `p + (t - h) e + η g`), and that either
`s₁ (1 + d - i - f) t < (i + f - 1 - d s₁) (1 - h + η)`, or `1 ≤ f` and `s₁ (1 + d - i - f) t < (R - 1) (1 - h + η)`.
Then every image of the solid under a linear bijection is locally Rupert.
Examples: `J = 477/512`, `c = 39/16`, `k = 81/4096`, `i = 333/512`, `d = 427/64`, `f = 189/32`, `a = 12`, `b = 179/16`, `m = 35/4`, `h = 0`, `η = 3/200`, `t = 2`;
`J = .7109`, `c = 2.3281`, `k = .1089`, `i = .6543`, `d = 2.8906`, `f = 2.1641`, `a = 21.25`, `b = 16.3125`, `m = 12.0312`, `h = .06`, `η = .053`, `t = 2.1`.

Why: Suppose that the solid is not locally Rupert, and let `w = p - h e + η g` and `y = w + t e`. In the view `w` the diagonal from `1` to `5` is in front of the one from `0` to `2`; a combination of
the
two rows is `w·e ≤ s₁ w·g`. In the view `y` the diagonal from `5` to `6` is in front of the one from `1` to `4`; this gives `(i + f - 1) y·g ≤ d y·e`. The view `e` gives `e·e ≤ p·e` and
`e·e ≤ e·g`, so `w·e ≥ (1 - h + η) e·e`. Since `y - w = t e`, this contradicts the first inequality on `t`. For the second one two rows are used by themselves: `5` is higher than `0` in the view `w`,
and `6` is higher than `1` in the view `y`. No property of the lengths is used. -/
def BipyramidWithTranslatedViewLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 R G N h η t : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → (1 - i) * R = f - d * s1 →
    G * (b * f - d * m) = b * (1 - i) - d * (a - 1) → N * (i * b - d) = b * (1 - f) + d * (m - a) →
    (1 - i) * k ≤ (1 - J) * f → i + f ≤ 1 + d → (N + m - a) / b < 0 →
    0 < η → 0 < 1 - h + η → 0 < 1 - (m * G + 1 - a) / b * h + G * η → 1 - h + (1 - J - c) / k * η < 0 → H - s0 * h + η < 0 → N - (N + m - a) / b * h + η < 0 → m / b * h < η →
    1 + (m * G + 1 - a) / b * (t - h) + G * η < 0 → 0 < 1 + t - h + (1 - J - c) / k * η → 0 < H + s0 * (t - h) + η → 0 < (1 - c - k) / J + t - h + η →
    (s1 * (1 + d - i - f) * t < (i + f - 1 - d * s1) * (1 - h + η) ∨ 1 ≤ f ∧ s1 * (1 + d - i - f) * t < (R - 1) * (1 - h + η)) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **Two limit views and a square.** A bipyramid over a pentagon: The pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`.
The letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (y 2 - y 3) + b e - m g`,
`y 0 - y 3 = J p + c e + k g`, `y 1 - y 3 = i p - d e + f g`. `H`, `s₀` belong to the face `016` and `s₁` to the face `015`; `G` to the face `125` and `N` to the face `126`.
Here `0 < c`, `0 < d`, `i < J < 1`, `(1 - i) k ≤ (1 - J) f`, and
`J H + c s₀ + k = 1`, `i H - d s₀ + f = 1`, `s₁ (c (1 - i) + d (1 - J)) = (1 - J) f - (1 - i) k`, `(1 - i) R = f - d s₁`, `G (b f - d m) = b (1 - i) - d (a - 1)`,
`N (i b - d) = b (1 - f) + d (m - a)`. Suppose that `1 ≤ J + c`, `1 < c + k`, `m ≤ b`, and let `δ = (J + c - 1) / k`, `I = (1 - c - k) / J`, `u = (m G + 1 - a) / b`, `v = (N + m - a) / b`.
The views are given by numbers `x₀ ≥ 0`, `z₀`, `t > 0` and `l`:
`b z₀ ≤ m`, `R x₀ + s₁ < z₀`, `1 + I x₀ ≤ z₀` (the view `e + x₀ p - z₀ g`), `1 + I l = m / b`, `R l + s₁ < m / b` (the view `e + l p - (m / b) g`),
`0 < t + u`, `0 < N t + v`, `0 < 1 + I t` (the view `e + t p`), `0 < G + u δ`, `0 < 1 + v δ` (the view `g + δ e`).
Let `x = x₀ / (1 + δ z₀)`, `z = z₀ / (1 + δ z₀)`, `K = 1 + δ m / b + l`, `σ = (1 + t) l / K`, `τ = (1 + t) (1 / (1 + δ) - (m / b) / K)`, `B = a - 1 + b + m δ`, and suppose that for some `μ ≥ 0`, with
`W = (k / J) (1 + x) - μ τ`: `μ (1 + σ) ≤ 1 + x`, `0 ≤ x - t + μ (t - σ)`, `(k / J) z B < W m` and `(k / J + z - μ / (1 + δ)) B ≤ W (b + m δ)`.
Then every image of the solid under a linear bijection is locally Rupert. The faces `023` and `045` may be parallel (`J + c = 1`, `δ = 0`).
Example: `J = 23/64`, `c = 343/512`, `k = 311/512`, `i = 115/512`, `d = 13/128`, `f = 405/512`, `a = 61/32`, `b = 267/256`, `m = 231/256`, `x₀ = 13/25`, `z₀ = 301/500`, `t = 4/25`, `μ = 6/5`.

Why: Suppose that the solid is not locally Rupert, and let `h = g + δ e`. In the view `e + l p - (m / b) g` the vertex `5` is higher than `3`, so `p·(that view) ≥ 0`.
In the view `e + x₀ p - z₀ g` the diagonal from `4` to `5` is in front of the one from `0` to `3`: The vertex `4` is higher than `0`. The view `e + t p` gives that `6` is higher than `4` and
`5` is higher than `4`. The view `h` gives that `5` is higher than `4` and than `2`. Together with `|p - e|² ≥ 0`, which absorbs the multiplier `μ`, these are linear in
`p·h` and `(p - e)·h` and contradict the last two inequalities. -/
def BipyramidTwoLimitViewsAndSquareLocally : Prop :=
  ∀ (y : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 R G N δ x0 z0 t l x z σ τ μ : ℝ),
    IsOuterNormal y {0, 1, 5} (U 0) → IsOuterNormal y {1, 2, 5} (U 1) → IsOuterNormal y {2, 3, 5} (U 2) → IsOuterNormal y {3, 4, 5} (U 3) → IsOuterNormal y {0, 4, 5} (U 4) →
    IsOuterNormal y {0, 1, 6} (V 0) → IsOuterNormal y {1, 2, 6} (V 1) → IsOuterNormal y {2, 3, 6} (V 2) → IsOuterNormal y {3, 4, 6} (V 3) → IsOuterNormal y {0, 4, 6} (V 4) →
    y 5 - y 3 = a • (y 2 - y 3) + b • (y 4 - y 3) - m • (y 6 - y 3) → y 0 - y 3 = J • (y 5 - y 3) + c • (y 4 - y 3) + k • (y 6 - y 3) →
    y 1 - y 3 = i • (y 5 - y 3) - d • (y 4 - y 3) + f • (y 6 - y 3) → 0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → (1 - i) * R = f - d * s1 →
    G * (b * f - d * m) = b * (1 - i) - d * (a - 1) → N * (i * b - d) = b * (1 - f) + d * (m - a) →
    (1 - i) * k ≤ (1 - J) * f → 1 ≤ J + c → 1 < c + k → m ≤ b → δ * k = J + c - 1 →
    0 ≤ x0 → b * z0 ≤ m → R * x0 + s1 < z0 → 1 + (1 - c - k) / J * x0 ≤ z0 →
    1 + (1 - c - k) / J * l = m / b → R * l + s1 < m / b →
    0 < t → 0 < t + (m * G + 1 - a) / b → 0 < N * t + (N + m - a) / b → 0 < 1 + (1 - c - k) / J * t →
    0 < G + (m * G + 1 - a) / b * δ → 0 < 1 + (N + m - a) / b * δ →
    x * (1 + δ * z0) = x0 → z * (1 + δ * z0) = z0 → σ * (1 + m / b * δ + l) = (1 + t) * l → τ = (1 + t) * (1 / (1 + δ) - m / b / (1 + m / b * δ + l)) →
    0 ≤ μ → μ * (1 + σ) ≤ 1 + x → 0 ≤ x - t + μ * (t - σ) →
    k / J * z * (a - 1 + b + m * δ) < (k / J * (1 + x) - μ * τ) * m →
    (k / J + z - μ / (1 + δ)) * (a - 1 + b + m * δ) ≤ (k / J * (1 + x) - μ * τ) * (b + m * δ) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (y j))

/-- **A far view along an apex edge.** A bipyramid over a pentagon: The pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`.
The letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`,
`x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`. `H`, `s₀` belong to the face `016` and `s₁` to the face `015`:
`J H + c s₀ + k = 1`, `i H - d s₀ + f = 1`, `s₁ (c (1 - i) + d (1 - J)) = (1 - J) f - (1 - i) k`.
Suppose that `0 < c`, `0 < d`, `i < J < 1`, `0 < s₁`, `b s₁ < m`, and that
`b (J + k - 1) < c (a - 1 - m)`, `(1 - i) m < (a - 1) f`, `1 - f < i (a - m)`, `i + f ≤ 1 + d`.
Suppose that the view `p - b e + m g` has its signs, that is, `1 - b + m (1 - J - c) / k < 0`, `b s₀ < H + m` and `(1 - c - k) / J + m < b`,
and that `z > 0` is so large that the view `p - b e - z g` has its signs, that is,
`R - b s₁ < z` with `R = (f - d s₁) / (1 - i)`, `a < (m + z) G` with `G = (b (1 - i) - d (a - 1)) / (b f - d m)`, `H - b s₀ < z` and `1 - b - z (1 - J - c) / k < 0`.
(So `b > 1` and `G > 0`.) If `b s₀ + m (a - m) / (z + 2 m - a) < f / (1 - i + d)`, then every image of the solid under a linear bijection is locally Rupert.

Example: `J = 315/1024`, `c = 359/512`, `k = 171/256`, `i = 253/2048`, `d = 327/1024`, `f = 473/512`, `a = 185/64`, `b = 335/128`, `m = 441/256`, `z = 10`.

Why: Suppose that the solid is not locally Rupert, and let `X`, `S` be `p·g`, `e·g` divided by `g·g`. In the view `p - b e + m g` the diagonal from `5` to `6` is in front of the one from `0` to `2`,
so `6` is at least as high as `2`. In the view `p - b e - z g` the diagonal from `3` to `5` is in front of the one from `2` to `4`, so `5` and `3` are at least as high as `4`.
The three comparisons give `(z + 2 m - a) (X - b S) ≤ m (a - m)`. The view `e` gives `e·e ≤ p·e` and `f e·g ≤ (1 - i) p·e + d e·e`, and the heights at the edge `36` give `s₁ ≤ S ≤ s₀`
and `p·e ≤ S p·g`. So `f ≤ (1 - i + d) X`, while `X ≤ b s₀ + m (a - m) / (z + 2 m - a)`. -/
def BipyramidWithFarViewAlongApexEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 z : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → 0 < s1 → b * s1 < m →
    b * (J + k - 1) < c * (a - 1 - m) → (1 - i) * m < (a - 1) * f → 1 - f < i * (a - m) → i + f ≤ 1 + d →
    1 - b + (1 - J - c) / k * m < 0 → b * s0 < H + m → (1 - c - k) / J + m < b →
    0 < z → (f - d * s1) / (1 - i) - b * s1 < z → a < (m + z) * ((b * (1 - i) - d * (a - 1)) / (b * f - d * m)) → H - b * s0 < z →
    1 - b - (1 - J - c) / k * z < 0 → b * s0 + m * (a - m) / (z + 2 * m - a) < f / (1 - i + d) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

end FurtherPentagonBipyramids

section TwoScalarTests

/-! ## Bipyramids over a pentagon: two tests with free multipliers -/

open scoped RealInnerProductSpace

/-- **Two views in the plane of the face `236`.** A bipyramid over a pentagon: The pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`.
The letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`,
`x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`. `H`, `s₀` belong to the face `016`, `s₁` and `R` to the face `015`, `G` to the face `125` and `N` to the face `126`.
Here `0 < c`, `0 < d`, `i < J < 1`, `0 < s₁`, `b s₁ < m`, `1 - f - i (a - m) < (i b - d) s₁` and `1 < c + k`. Let `F = (1 - J - c) / k` and `I = (1 - c - k) / J`.

Four views are used, given by numbers `l` and `z`: `e + l p - (m / b) g` with `0 ≤ l`, `1 + I l ≤ m / b`, `R l + s₁ < m / b`, `0 < 1 + l - F m / b`; the view `e - s₀ g` with `b s₀ < m`; the view `p - b e + m g`
with `1 - b + F m < 0` and `b s₀ < H + m`; and the view `p - b e + z g` with `m < z`, `I + z ≤ b`, `1 - b + F z < 0` and `0 < a + G (z - m)`. Suppose further that `b (J + k - 1) ≤ c (a - 1 - m)` and that
there are multipliers `α, μ, l₄ ≥ 0` (here `lam`) with `1 - J + α l ≤ μ`, `b c + lam ≤ b² μ`, such that the three numbers `P₀ = α + 2 b μ - c - b (1 - J) + l lam`,
`P₁ = b k - c z - b μ (a - 2 m) - (m / b) lam` and `P₂ = (1 - J) z - k + μ (a - 2 m) - α m / b + s₀ P₀` satisfy `0 ≤ P₀`, `P₁ ≤ 0`, `P₂ ≤ 0`, and that `μ m (a - m) < k z`.
Then every image of the solid under a linear bijection is locally Rupert. No positivity of the letters of the metric is assumed: The test is one combination of rows.

Why: Suppose that the solid is not locally Rupert. In the view `e + l p - (m / b) g` the vertices `5` and `4` are at least as high as `3`. In the view `e - s₀ g` the vertex `3` is at least as high as `5`.
In the view `p - b e + m g` the vertex `6` is at least as high as `2`, and in the view `p - b e + z g` the vertex `5` is at least as high as `0`. The views near `e - s₁ g` show that `p·g ≥ 0` and `e·g ≥ 0`.
With the multipliers the squares `p·p` and `e·e` cancel or have the right sign, and what is left is negative. -/
def BipyramidTwoViewsInPlaneOfFaceLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 R G N l z α μ lam : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → (1 - i) * R = f - d * s1 →
    G * (b * f - d * m) = b * (1 - i) - d * (a - 1) → N * (i * b - d) = b * (1 - f) + d * (m - a) →
    0 < s1 → b * s1 < m → 1 - f - i * (a - m) < (i * b - d) * s1 → 1 < c + k →
    0 ≤ l → 1 + (1 - c - k) / J * l ≤ m / b → R * l + s1 < m / b → 0 < 1 + l - (1 - J - c) / k * (m / b) → b * s0 < m →
    1 - b + (1 - J - c) / k * m < 0 → b * s0 < H + m →
    m < z → (1 - c - k) / J + z ≤ b → 1 - b + (1 - J - c) / k * z < 0 → 0 < a + G * (z - m) → b * (J + k - 1) ≤ c * (a - 1 - m) →
    0 ≤ α → 0 ≤ μ → 0 ≤ lam → 1 - J + α * l ≤ μ → b * c + lam ≤ b ^ 2 * μ →
    0 ≤ α + 2 * b * μ - c - b * (1 - J) + l * lam →
    b * k - c * z - b * μ * (a - 2 * m) - m / b * lam ≤ 0 →
    (1 - J) * z - k + μ * (a - 2 * m) - α * (m / b) + s0 * (α + 2 * b * μ - c - b * (1 - J) + l * lam) ≤ 0 →
    μ * m * (a - m) < k * z →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **Two views with the outline `2 5 4 6`.** The solid and the letters are those of `BipyramidTwoViewsInPlaneOfFaceLocally`, with `1 < c + k` and `0 < s₁`, `b s₁ < m`,
`1 - f - i (a - m) < (i b - d) s₁`. Suppose that `1 ≤ J + c` and let `δ = (J + c - 1) / k`, `u = (m G + 1 - a) / b`, `v = (N + m - a) / b`.

Four views are used, given by numbers `l`, `t` and `Z`: `e + l p - (m / b) g` with `0 ≤ l`, `1 + I l ≤ m / b`, `R l + s₁ < m / b`, `0 < 1 + l - F m / b`; the view `e - s₀ g` with `b s₀ < m`; the view `g + δ e` with
`0 < G + u δ`, `0 < 1 + v δ`; and the view `p - t e + Z g` with `t < b`, `0 < Z`, `m t < b Z`, `0 < 1 - u t + G Z`, `0 < 1 - t + F Z`, `t < I + Z`, `0 < N - v t + Z`. Suppose further that `m ≤ a - 1 + b`
and that there are multipliers `μ, ν, lam ≥ 0` with `l ≤ ν`, `lam + δ b μ ≤ b ν t`, such that with `P₀ = 1 + ν (b + t) + lam l + μ δ (a - 1)` and `P₁ = ν (Z b - t (a - m)) - lam m / b + μ (b - δ m)`
one has `0 ≤ P₀`, `ν (a - m - Z) + μ (a - 1) - m / b + s₀ P₀ ≤ 0`, `P₁ s₀ + ν (a - m) Z < μ m` and `ν (a - m) Z < μ m`.
Then every image of the solid under a linear bijection is locally Rupert. The faces `023` and `045` may be parallel (`J + c = 1`, `δ = 0`).

With `ν = l` and `lam = b (t l - δ μ)` the squares cancel; with `ν = l + δ μ / t` and `lam = b t l` a negative multiple of `p·p` is left.

Why: Suppose that the solid is not locally Rupert. The first two views are those of the previous theorem; in the second also `3` is at least as high as `6`. In the view `g + δ e` the vertex `5` is at least as high
as `2`, and in the view `p - t e + Z g` the vertex `6` is at least as high as `2`. The multipliers combine these rows to a contradiction. -/
def BipyramidTwoViewsOfOneQuadOutlineLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 R G N δ l t Z μ ν lam : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → (1 - i) * R = f - d * s1 →
    G * (b * f - d * m) = b * (1 - i) - d * (a - 1) → N * (i * b - d) = b * (1 - f) + d * (m - a) →
    0 < s1 → b * s1 < m → 1 - f - i * (a - m) < (i * b - d) * s1 → 1 < c + k →
    0 ≤ l → 1 + (1 - c - k) / J * l ≤ m / b → R * l + s1 < m / b → 0 < 1 + l - (1 - J - c) / k * (m / b) → b * s0 < m →
    1 ≤ J + c → δ * k = J + c - 1 → 0 < G + (m * G + 1 - a) / b * δ → 0 < 1 + (N + m - a) / b * δ →
    t < b → 0 < Z → m * t < b * Z → 0 < 1 - (m * G + 1 - a) / b * t + G * Z → 0 < 1 - t + (1 - J - c) / k * Z → t < (1 - c - k) / J + Z → 0 < N - (N + m - a) / b * t + Z →
    m ≤ a - 1 + b →
    0 ≤ μ → 0 ≤ ν → 0 ≤ lam → l ≤ ν → lam + δ * b * μ ≤ b * ν * t →
    0 ≤ 1 + ν * (b + t) + lam * l + μ * δ * (a - 1) →
    ν * (a - m - Z) + μ * (a - 1) - m / b + s0 * (1 + ν * (b + t) + lam * l + μ * δ * (a - 1)) ≤ 0 →
    (ν * (Z * b - t * (a - m)) - m / b * lam + μ * (b - δ * m)) * s0 + ν * (a - m) * Z < μ * m → ν * (a - m) * Z < μ * m →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

end TwoScalarTests

section HeightTestsAtAShortEdge

/-! ## Bipyramids over a pentagon: tests by the heights along the short edge -/

open scoped RealInnerProductSpace

/-- **A height test without a view.** A bipyramid over a pentagon: the pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the faces at `5` and at `6`. The letters write
`5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`, `x 0 - x 3 = J p + c e + k g`,
`x 1 - x 3 = i p - d e + f g`. The numbers `s₁` and `R` belong to the face `015`. Here `0 < c`, `0 < d`, `i < J < 1`, `0 < s₁`, `b s₁ < m`, `b s₁ ≤ R`, `J m < k`, `1 ≤ J + c`, `1 ≤ b J + c`,
`d (a - 1) < b (1 - i)` and `b (J + c + k - 1) < c (a - 1 + b - m)`. Suppose that `(1 - i) (1 - c - k) < J (f - d)` and `(m - b s₁) (1 - i + d) ≤ (a - 1) f`.
Then every image of the solid under a linear bijection is locally Rupert.

Why: Suppose that the solid is not locally Rupert. The ring row at the view from `5` to `1`, the two rows of the outline `1 5 3 6` next to `e - (b s₁ / R) p`, the heights along `36` and the
unimodal view along `34` show that the height `X` of `5` along `36` (in units of `36`) satisfies `(a - 1) X ≤ m - b s₁` and `f < X (1 - i + d)`. -/
def BipyramidHeightTestAtShortEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → (1 - i) * R = f - d * s1 →
    0 < s1 → b * s1 < m → b * s1 ≤ R → J * m < k → 1 ≤ J + c → 1 ≤ b * J + c → d * (a - 1) < b * (1 - i) → b * (J + c + k - 1) < c * (a - 1 + b - m) →
    (1 - i) * (1 - c - k) < J * (f - d) → (m - b * s1) * (1 - i + d) ≤ (a - 1) * f →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

/-- **Two height tests with one view.** The solid and the letters are those of `BipyramidHeightTestAtShortEdgeLocally`, and `H`, `s₀` belong to the face `016`:
`J H + c s₀ + k = 1`, `i H - d s₀ + f = 1`. Suppose further that `1 < c + k`, that `0 ≤ l`, `(b - m) J ≤ l (c + k - 1)` (the best choice is the larger of `0` and
`(b - m) J / (c + k - 1)`), `R l < m - b s₁` and that
`s₀ (b s₁ + R l) < m s₁` or `m R l (1 - i + d) ≤ (a - 1) f (b s₁ + R l)`. Then every image of the solid under a linear bijection is locally Rupert.

Why: the rows of the previous theorem give `b s₁ / R · p·p ≤ b p·e`, and the outline `5 3 4 0` at the view `l p + b e - m g` gives `m p·g ≤ l p·p + b p·e`. Hence
`m s₁ ≤ S (b s₁ + R l)`, where `S ≤ s₀` is the height of `4` along `36`. -/
def BipyTwoHeightTestsViewAtShortEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 R l : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    J * H + c * s0 + k = 1 → i * H - d * s0 + f = 1 → s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k → (1 - i) * R = f - d * s1 →
    0 < s1 → b * s1 ≤ R → J * m < k → 1 ≤ J + c → 1 ≤ b * J + c → d * (a - 1) < b * (1 - i) → b * (J + c + k - 1) < c * (a - 1 + b - m) →
    (1 - i) * (1 - c - k) < J * (f - d) → 1 < c + k → 0 ≤ l → (b - m) * J ≤ l * (c + k - 1) → R * l < m - b * s1 →
    s0 * (b * s1 + R * l) < m * s1 ∨ m * R * l * (1 - i + d) ≤ (a - 1) * f * (b * s1 + R * l) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

end HeightTestsAtAShortEdge

section TwoParallelFacesSeenAlongAWall

/-! ## Bipyramids with two parallel faces that have no vertex in common -/

open scoped RealInnerProductSpace

/-- **A bipyramid with two parallel faces that have no vertex in common, seen along a wall of one face.** The solid is a bipyramid over the
pentagon `0 1 2 3 4` with the apexes `5` and `6`. All coordinates are for the origin `3` and the three edges from `3` to `5`, `4` and `6`. The
equations for the vertices `0`, `1`, `2` say that the faces `045` and `236` are parallel. The view `s • (x 6 - x 3) - (x 4 - x 3)` is in the
plane of the face `015`. Under the inequalities below, the image of the solid under every linear bijection is locally Rupert. -/
def BipyOppositeParallelFacesWallViewLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a m i d f c k s : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) →
    IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) → IsOuterNormal x {0, 1, 6} (V 0) →
    IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) →
    IsOuterNormal x {0, 4, 6} (V 4) →
    -- the coordinates of `5`, `0` and `1`
    x 5 - x 3 = a • (x 2 - x 3) + (x 4 - x 3) - m • (x 6 - x 3) →
    x 0 - x 3 = (1 - c) • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) →
    0 < c → 0 < d → i < 1 - c → m < a → (1 - c) * m < k → (a - 1) * f ≤ (1 - i) * m →
    -- the view in the plane of `015`
    ⟪U 0, s • (x 6 - x 3) - (x 4 - x 3)⟫ = 0 → 0 < s → s < m → 1 - f - i * (a - m) < (i - d) * s →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

end TwoParallelFacesSeenAlongAWall

section PlaneQuadrilateralOutline

/-! ## A quadrilateral outline that lies in a plane -/

open scoped RealInnerProductSpace

/-- **A bipyramid over a pentagon with a vertex in the plane of the apices and another vertex.** The pentagon is `0 1 2 3 4`, the apices are `5` and `6`, and `U`, `V` are the outer normals of the
faces at `5` and at `6`. The letters write `5`, `0`, `1` as seen from the vertex `3`, in the basis `p`, `e`, `g` of the vectors from `3` to `5`, `4`, `6`: `p = a (x 2 - x 3) + b e - m g`,
`x 0 - x 3 = J p + c e + k g`, `x 1 - x 3 = i p - d e + f g`, with `0 < c`, `0 < d`, `i < J < 1`. Suppose that `b ≤ 1`, `1 < b J + c`, `J m < b J + c + k - 1` and `d (a - 1) ≤ b (1 - i)`.
If `c (a - 1 - m) = b (J + k - 1)`, which says that `0`, `2`, `5`, `6` lie in a plane, then every image of the solid under a linear bijection is locally Rupert.

Why: There is a number `z` such that the outline in the views near `-p + b e - z g` is the quadrilateral `0 5 2 6`. It lies in a plane (`SolidPlaneQuadrilateralOutlineLocally`). -/
def BipyWithRingVertexInPlaneOfApexesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k : ℝ),
    IsOuterNormal x {0, 1, 5} (U 0) → IsOuterNormal x {1, 2, 5} (U 1) → IsOuterNormal x {2, 3, 5} (U 2) → IsOuterNormal x {3, 4, 5} (U 3) → IsOuterNormal x {0, 4, 5} (U 4) →
    IsOuterNormal x {0, 1, 6} (V 0) → IsOuterNormal x {1, 2, 6} (V 1) → IsOuterNormal x {2, 3, 6} (V 2) → IsOuterNormal x {3, 4, 6} (V 3) → IsOuterNormal x {0, 4, 6} (V 4) →
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) → x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) →
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) → 0 < c → 0 < d → i < J → J < 1 →
    b ≤ 1 → 1 < b * J + c → J * m < b * J + c + k - 1 → d * (a - 1) ≤ b * (1 - i) → c * (a - 1 - m) = b * (J + k - 1) →
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j))

end PlaneQuadrilateralOutline

end MinimalityExtra
