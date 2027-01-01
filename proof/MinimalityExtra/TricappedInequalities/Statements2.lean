module

public import MinimalityExtra
public import MinimalityExtra.TricappedInequalities.Statements1

/-!
# Statements about tetrahedra with three capped faces (type 30), part 2 of 2

Definitions of propositions (`def ... : Prop`) in the namespace and the style of `MinimalityExtra.lean`, which has the general
terms and the main results. The proofs are in other modules of `MinimalityExtra/`. Sections:

* A cap that is not beyond the middle corner
* One view for all shapes with one close outer face
* The linear motion in a larger set of views
* The linear motion with nine inequalities
* Tetrahedra with three caps: a view through the hub
* Tetrahedra with three caps: the middle range of the middle corner
* Tetrahedra with three caps: a tie of two faces
* Tetrahedra with three caps: one close outer face
* Tetrahedra with three caps: one outer face parallel to a hub edge
* Tetrahedra with three caps: the first number is at most one
* Tetrahedra with three caps: two caps seen along an edge at the hub
* A larger triangle against a view along a line
* Tetrahedra with three caps: a test of six ratios
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

/-! ## A cap that is not beyond the middle corner

The solid is a tetrahedron with three caps with the labels of the section above: the hub `0`, the base `123`, the caps `4` on `012`, `5` on `023` and `6` on `013`, and the numbers of the caps of
`IsCapWithNumbers`. -/

/-- **A cap not beyond the middle corner.** Suppose that
* `b₁₂ < d₁`, `b₁₃ < d₁` and `b₂₃ < d₂` (this fixes the numbering of the base),
* `1 ≤ d₂` and `1 ≤ d₃`,
* `b₂₁ ≤ d₁ (b₂₁ - d₂ + b₂₃)` (this holds in particular if `b₃₂ ≤ d₁ d₃`),
* `1 ≤ b₁₂`, or `d₃ b₁₂ (1 + b₁₃ - d₁) (d₂ b₃₁ + (d₂ - b₂₃) b₃₂) ≤ d₂ b₃₁ b₃₂ (b₁₂ + b₁₃ - d₁)`,
* the cap `4` is not higher than the corner `2`, in the direction from the hub to the cap `6`.

Then the solid is locally Rupert, for all lengths and angles. It follows from these conditions that `1 < d₁`. If `b₃₂ < b₁₂`, then both the third and the fourth condition hold.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(1,1,0)`, `(0,0,3)`, with the caps `4`, `5`, `6` at `(6,4,-3)/6`, `(-1,3,9)/3`, `(2,-2,3)/5`. Then
`d₁, b₁₂, b₁₃ = 4, 3, 3`, and `d₂, b₂₁, b₂₃ = 1, 2, 1/2`, and `d₃, b₃₁, b₃₂ = 1, 2, 4`, so `b₁₂ < b₃₂`. The product of the cap `6` with the vector from `2` to the cap `4` is `-1/6`.

Why: Suppose that it is not locally Rupert. Three views in which the outline is the quadrilateral with the corners `0`, `6`, `3`, `5` give three inequalities for the scalar products. Let `y`, `z` be
the vectors from `2` and `1` to `3`, and `r = (b₁₂ / d₁) y - z`. With the inequalities of the views in the plane of the base, they imply that the cap `4` is higher than the hub in the view `a w - r`,
where `w` is the vector to `3`, if `a` is a little smaller than the value at which `3` is level with the hub. This is a determinant. Its sign follows from upper and lower bounds for one scalar
product. If the sides of the faces `136`, `124` or `024` change for a smaller `a`, then this value of `a` is used instead. A small turn then gives an outline `0 4 2 1 3` that is unimodal. -/
def TricappedCapNotBeyondMiddleCornerLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ < d₁ → b₁₃ < d₁ → b₂₃ < d₂ → 1 ≤ d₂ → 1 ≤ d₃ → b₂₁ ≤ d₁ * (b₂₁ - d₂ + b₂₃) →
    (1 ≤ b₁₂ ∨ d₃ * b₁₂ * (1 + b₁₃ - d₁) * (d₂ * b₃₁ + (d₂ - b₂₃) * b₃₂) ≤ d₂ * b₃₁ * b₃₂ * (b₁₂ + b₁₃ - d₁)) →
    ⟪x 6 - x 0, x 4 - x 2⟫ ≤ 0 → IsLocallyRupert (Finset.univ.image x)

/-- **A tetrahedron with three caps, one of them steep.** Suppose that
* `b₁₂ < d₁`, `b₁₃ < d₁` and `b₂₃ < d₂` (this fixes the numbering of the base),
* `1 < d₁`, `1 ≤ d₂` and `1 ≤ d₃`,
* `1 < (d₁ - b₁₃) + d₁ b₃₂ / b₃₁`, written without the quotient (this holds in particular if `b₁₃ ≤ d₁ - 1`).

Then the solid is locally Rupert, for all lengths and angles: these conditions are on the numbers of the caps alone. Compared with `TricappedCapNotBeyondMiddleCornerLocally`, the third
condition replaces the two conditions on `b₂₁` and `b₁₂` and the condition on the cap `4`.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(1,0,0)`, `(1,2,0)`, `(0,0,3)`, with the caps `4`, `5`, `6` at `(6,8,-3)/6`, `(-1,6,9)/3`, `(2,-4,3)/5`. Then
`d₁, b₁₂, b₁₃ = 4, 3, 3`, and `d₂, b₂₁, b₂₃ = 1, 2, 1/2`, and `d₃, b₃₁, b₃₂ = 1, 2, 4`, so `(d₁ - b₁₃) b₃₁ + d₁ b₃₂ = 18 > 2 = b₃₁`. The product of the cap `6` with the vector from `2` to the cap `4`
is `7/30`, so the cap `4` is higher than the corner `2` in the direction to the cap `6`.

Why: Suppose that it is not locally Rupert. The inequalities of `TricappedCapNotBeyondMiddleCornerLocally` show that the cap `4` is higher than the hub in a view in which the corner `3`
is a little lower than the hub. Here the third condition alone gives the sign of the determinant. A small turn then gives an outline `0 4 2 1 3` that is unimodal. -/
def TricappedWithSteepCapLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ < d₁ → b₁₃ < d₁ → b₂₃ < d₂ → 1 < d₁ → 1 ≤ d₂ → 1 ≤ d₃ → b₃₁ < (d₁ - b₁₃) * b₃₁ + d₁ * b₃₂ →
    IsLocallyRupert (Finset.univ.image x)

section LinearMotion

/-! ## One view for all shapes with one close outer face

The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, as in `OuterFacesOfTricappedNoperts`. The vertex `0` is the *hub*, and `123` is the *base*. The numbers of the caps are those of `IsCapWithNumbers`. Let `l`, `m`, `w` be the vectors from the hub to `1`, `2`, `3`.

The first two statements are inequalities for the lengths and angles. The others are about the view `z w - l` with `z > 1`. Here the outer face `124` may be parallel to the edge `03` (`d₃ = 1`). -/

open scoped RealInnerProductSpace

/-- **The heights of two caps along an edge at the hub.** Look along the edge `03`, so that `3` is in front of the hub. Let `b₁₂ ≤ d₁` and `d₃ ≤ 1`, and not both with equality. If the cap `6` is higher than the cap `5`, then the solid is locally Rupert.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be the unit vectors, with the caps `4`, `5`, `6` at `(9,1,-1)/10`, `(-8,6,1)/3`, `(2,-1,2)/4`. Then `d₁, b₁₂, b₁₃ = 2, 3/2, 1/4`, and `d₂, b₂₁, b₂₃ = 1, 2, 2`, and `d₃, b₃₁, b₃₂ = 1, 9, 1`. The heights of `5` and `6` are `1/3` and `1/2`.

Why: Suppose that the solid is not locally Rupert. In this view, `2` is lower than `1` and `3` and not higher than `5`, and `5` is lower than `3` (see `HeightsInTheViewAlongAHubEdge`). So `6` is higher than `5` and `2`. All these comparisons are strict, so they stay true after a small tilt that hides the hub and the outer face `124`.
Now the two comparisons are those of `TwoComparisonsNextToAHubEdge`. -/
def TricappedWithCapsInOtherOrderLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → d₃ ≤ 1 → d₃ < 1 ∨ b₁₂ < d₁ →
    ⟪x 3 - x 0, x 5⟫ < ⟪x 3 - x 0, x 6⟫ → IsLocallyRupert (Finset.univ.image x)

/-- **The middle corner high or low in the view along an edge at the hub.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023`
and `6` on `013`, as in `OuterFacesOfTricappedNoperts`. Look along the edge `03`, and let `h i` be the height of the vertex `i` above the hub `0`,
that is, the product of `x 3 - x 0` with `x i - x 0`. Let `b₁₂ ≤ d₁`, `b₁₃ < d₁`, `b₂₃ < d₂`, `d₃ ≤ 1`, not both `b₁₂ = d₁` and `d₃ = 1`, and
`1 ≤ d₁`, `1 ≤ d₂`. The solid is locally Rupert if one of the following holds:
* `(1 + b₁₃) (h 3 - h 2) ≤ h 3`, that is, the corner `2` is high compared with `3`,
* `h 3 ≤ (1 + b₂₃) (h 3 - h 2)`, that is, the corner `2` is low compared with `3`, and also `(b₂₁ - d₂) b₃₁ ≤ d₃ b₂₁`.

So in a solid that is not locally Rupert and has `(b₂₁ - d₂) b₃₁ ≤ d₃ b₂₁`, the ratio `h 2 / h 3` lies between `b₂₃ / (1 + b₂₃)` and
`b₁₃ / (1 + b₁₃)`.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be the unit vectors, with the caps `4`, `5`, `6` at `(10,15,-3)/25`,
`(-10,9,6)/15`, `(5,-4,2)/7`. Then `d₁, b₁₂, b₁₃ = 1, 9/10, 3/5`, and `d₂, b₂₁, b₂₃ = 1, 5/4, 1/2`, and `d₃, b₃₁, b₃₂ = 1, 10/3, 5`. Here
`h 2 = 0` and `h 3 = 1`: the corner `2` is low.

Why: Suppose that the solid is not locally Rupert, and look along views in which the corners `1` and `2` have the same height. There are two such
views to use. If `2` is high, then in the first view the hub is lower than the cap `6`, and `6` is lower than `1` and `2`. If `2` is low, then
in the second view the cap `5` is higher than `1` and `2`. In both cases a small turn of the view gives an outline whose heights have only one
maximum, so the solid is locally Rupert after all. -/
def TricappedMiddleCornerHighOrLowLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₁₃ < d₁ → b₂₃ < d₂ → d₃ ≤ 1 → b₁₂ < d₁ ∨ d₃ < 1 → 1 ≤ d₁ → 1 ≤ d₂ →
    let h := fun i => ⟪x 3 - x 0, x i - x 0⟫
    (1 + b₁₃) * (h 3 - h 2) ≤ h 3 ∨ (h 3 ≤ (1 + b₂₃) * (h 3 - h 2) ∧ (b₂₁ - d₂) * b₃₁ ≤ d₃ * b₂₁) →
    IsLocallyRupert (Finset.univ.image x)

/-- **Two corners at the same level, without a condition on the caps.** Let `b₁₂ ≤ d₁`, `b₂₃ ≤ d₂`, `d₃ ≤ 1`, and not both `b₁₂ = d₁` and `d₃ = 1`. If `(w·w - m·w) (l·m - m·w) < (m·m - m·w) (w·w - l·w)`, then the solid is locally Rupert.

If the solid is not locally Rupert, then all four differences are positive. If we choose the unit of length such that `w·w - l·w = 1`, and write `a = l·w - m·w`, `A = l·m - m·w`, `E = m·m - m·w`, then the inequality is `(1 + a) A < E`.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be the unit vectors, with the caps `4`, `5`, `6` at `(2,2,-1)/4`, `(-4,3,3)/6`, `(8,-4,3)/11`. Then `d₁ = d₂ = d₃ = 1`, and `b₁₂ = b₁₃ = b₂₃ = 3/4`, and `b₂₁ = b₃₁ = b₃₂ = 2`. The inequality is `0 < 1`.

Why: The inequality is the first condition of `TricappedWithTwoCornersAtOneLevelLocally`: In the view in the plane of the base in which `2` and `3` have the same height, they are lower than the hub. The second condition there follows from `d₂ d₃ < b₃₁`, `d₂ < b₂₁` and `d₃ ≤ 1`.
These are true if the solid is not locally Rupert, by `TricappedUnimodalAtCornerLevelLocally` and `TricappedWithTwoSimilarCapsLocally`. -/
def TricappedLevelCornersCloseFaceLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₂₃ ≤ d₂ → d₃ ≤ 1 → d₃ < 1 ∨ b₁₂ < d₁ →
    let g := fun i j => ⟪x i - x 0, x j - x 0⟫
    (g 3 3 - g 2 3) * (g 1 2 - g 2 3) < (g 2 2 - g 2 3) * (g 3 3 - g 1 3) → IsLocallyRupert (Finset.univ.image x)

/-- **The view `z w - l`.** Look along `u = z w - l` with `z > 1`. This is in the plane of `0`, `1`, `3`, beyond the direction from `1` to `3`. Suppose also `b₁₃ < d₁ z` and `d₃ (z - 1) < z`. Then five faces are visible, five are hidden, and the outline is the pentagon `0, 6, 1, 2, 5`.

If `b₁₃ ≤ d₁` and `d₃ ≤ 1`, then the last two conditions are true for every `z > 1`, for example for `z = 5/4`. A solid that is not locally Rupert, with `b₁₂ ≤ d₁` and `b₂₃ ≤ d₂`, satisfies `b₁₃ ≤ d₁`.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be the unit vectors, with the caps `4`, `5`, `6` at `(2,2,-1)/4`, `(-4,3,3)/6`, `(8,-4,3)/11`, and `z = 2`. Then `u = (-1,0,2)`. On the screen, with the coordinates `(y₂, y₃ + 2 y₁)` of a point `y`, the corners of the outline are `(0,0)`, `(-4,19)/11`, `(0,2)`, `(1,0)`, `(3,-5)/6`.

Why: Every face has an outer normal that is a simple linear form in the coordinates of the view, with the numbers of the caps as coefficients. For this view the forms are, up to positive factors, `z - 1` for `123` and `136`, `d₁ (z - 1) + 1` for `235`, `b₁₂` for `035`, `d₂` for `036`, and `b₁₃ - d₁ z` for `025`, `-d₂ z` for `016`, `d₃ - b₃₁ z` for `024`, `-b₃₂ z` for `014`, `d₃ (z - 1) - z` for `124`.
The number for `024` is negative because `b₁₃ < d₁ z` and `d₁ d₃ < b₁₃ b₃₁` (the solid is convex at the edge `02`). An edge between a visible and a hidden face is a side of the outline. -/
def OutlineBeyondABaseEdgeOfTricapped : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    ∀ z : ℝ, 1 < z → b₁₃ < d₁ * z → d₃ * (z - 1) < z →
    let u := z • (x 3 - x 0) - (x 1 - x 0)
    (∀ t ∈ ({{1, 2, 3}, {2, 3, 5}, {1, 3, 6}, {0, 3, 5}, {0, 3, 6}} : Finset (Finset (Fin 7))), ∀ n, IsOuterNormal x t n → 0 < ⟪n, u⟫) ∧
    (∀ t ∈ ({{1, 2, 4}, {0, 2, 5}, {0, 1, 6}, {0, 2, 4}, {0, 1, 4}} : Finset (Finset (Fin 7))), ∀ n, IsOuterNormal x t n → ⟪n, u⟫ < 0) ∧
    HasOutline x u ![0, 6, 1, 2, 5]

/-- **A motion that is linear in the lengths and angles.** Look along `z w - l`, as in `OutlineBeyondABaseEdgeOfTricapped`. Choose numbers `c₁`, `c₂`, `c₃` and `p`, `q`. If ten numbers are positive, then the solid is locally Rupert. For fixed `z`, `c₁`, `c₂`, `c₃` (and fixed caps), the ten numbers are linear in the six products of `l`, `m`, `w` and in `p`, `q`.
So if a list of solids with the same caps satisfies the inequalities, each with its own `p`, `q`, then so does every solid whose products are a positive combination of theirs.

The motion moves the point `y` (seen from the hub) with the velocity
`p m + q w + c₁ ((m·y) w - (w·y) m) + c₂ ((w·y) l - (l·y) w) + c₃ ((l·y) m - (m·y) l)`,
which is a shift and a rotation about `c₁ m × w + c₂ w × l + c₃ l × m`. On the screen, `l` is the same as `z w`, so we use the coordinates for the basis `m`, `w`. There the corners `0, 6, 1, 2, 5` of the outline are `(0, 0)`, `(-d₂, b₂₁ z + b₂₃) / D₂`, `(0, z)`, `(1, 0)`, `(b₁₂, b₁₃ - d₁ z) / D₁`.
Let `s = (X, Y)` be the direction of a side, up to a positive factor. The number `T X Y D r s t` is positive if the velocity of the point `y` points to the inner side of this side. Here `D` is positive, and `r`, `s`, `t` are the products of `D y` with `l`, `m`, `w`. The ten numbers are those for both ends of the sides `06`, `61`, `12`, `25`, `50`, in this order.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(14,0,1)`, `(15,5,0)`, `(1,0,6)`, with the caps `4`, `5`, `6` at `(410,40,-3)/30`, `(29,375,396)/131`, `(53,-175,148)/53`. Then `d₁, b₁₂, b₁₃ = 7/5, 5/4, 4/3`, and `d₂, b₂₁, b₂₃ = 7/6, 4/3, 3/5`, and `d₃, b₃₁, b₃₂ = 4/5, 21/5, 8/5`. The products `l·l, l·m, l·w, m·m, m·w, w·w` are `197, 210, 20, 250, 15, 37`.
Take `z = 5/4`, `c₁, c₂, c₃ = -2, 1, -2`, `p, q = 19, -6`. The smallest of the ten numbers is `5/12`.

Why: A shadow opens if a motion moves both ends of every side of the outline to the inner side. (The vertices that are not on the outline are then not in the way: They are strictly inside the shadow.) The determinant of the direction of a side, the velocity, and the view is a positive multiple of `Y V₁ - X V₂`, where `(V₁, V₂)` is the velocity on the screen. This is `T`, after multiplication with `D`. -/
def TricappedWithLinearMotionLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    ∀ z : ℝ, 1 < z → b₁₃ < d₁ * z → d₃ * (z - 1) < z →
    ∀ c₁ c₂ c₃ p q : ℝ,
    let D₁ := 1 - d₁ + b₁₂ + b₁₃
    let D₂ := 1 - d₂ + b₂₁ + b₂₃
    let ll := ⟪x 1 - x 0, x 1 - x 0⟫
    let lm := ⟪x 1 - x 0, x 2 - x 0⟫
    let lw := ⟪x 1 - x 0, x 3 - x 0⟫
    let mm := ⟪x 2 - x 0, x 2 - x 0⟫
    let mw := ⟪x 2 - x 0, x 3 - x 0⟫
    let ww := ⟪x 3 - x 0, x 3 - x 0⟫
    let T := fun X Y D r s t : ℝ => Y * (D * p - c₁ * t + c₃ * r) - X * (D * q + (c₁ - z * c₃) * s - c₂ * r + z * c₂ * t)
    let hub := fun X Y => T X Y 1 0 0 0
    let one := fun X Y => T X Y 1 ll lm lw
    let two := fun X Y => T X Y 1 lm mm mw
    let five := fun X Y => T X Y D₁ (-(d₁ * ll) + b₁₂ * lm + b₁₃ * lw) (-(d₁ * lm) + b₁₂ * mm + b₁₃ * mw) (-(d₁ * lw) + b₁₂ * mw + b₁₃ * ww)
    let six := fun X Y => T X Y D₂ (b₂₁ * ll - d₂ * lm + b₂₃ * lw) (b₂₁ * lm - d₂ * mm + b₂₃ * mw) (b₂₁ * lw - d₂ * mw + b₂₃ * ww)
    0 < hub (-d₂) (b₂₁ * z + b₂₃) ∧ 0 < six (-d₂) (b₂₁ * z + b₂₃) →
    0 < six d₂ (D₂ * z - (b₂₁ * z + b₂₃)) ∧ 0 < one d₂ (D₂ * z - (b₂₁ * z + b₂₃)) →
    0 < one 1 (-z) ∧ 0 < two 1 (-z) →
    0 < two (b₁₂ - D₁) (b₁₃ - d₁ * z) ∧ 0 < five (b₁₂ - D₁) (b₁₃ - d₁ * z) →
    0 < five (-b₁₂) (d₁ * z - b₁₃) ∧ 0 < hub (-b₁₂) (d₁ * z - b₁₃) →
    IsLocallyRupert (Finset.univ.image x)

/-- **The same motion, with the slopes of the five sides.** The view and the motion are those of `TricappedWithLinearMotionLocally`. Let `(X j, Y j)` be the velocity of the vertex `j` on the screen, in the coordinates for the basis `m`, `w`. The ten inequalities compare `Y j` with a multiple of `X j`, at both ends of each side. The multiples are the slopes of the sides:
`-G` for `06`, `B` for `61`, `-z` for `12`, `D` for `25`, `-E` for `50`. Suppose that the plane of `235` satisfies `d₁ < 1 + b₁₃`, so that the cap `5` is to the left of `2` on the screen. If all ten inequalities are true, then the solid is locally Rupert.

If a solid is not locally Rupert, with `b₁₂ ≤ d₁`, `b₂₃ ≤ d₂`, `d₃ ≤ 1`, and not both `b₁₂ = d₁` and `d₃ = 1`, then it satisfies `d₁ < 1 + b₁₃`, and every `z > 1` is possible.

For example, take the solid, the view and the motion of the example for `TricappedWithLinearMotionLocally`. Then `G, B, D, E` are `68/35`, `-1/20`, `25/56`, `1/3`. The velocities of the hub and of `1`, `2` are `(19,-6)`, `(-335,-73)`, `(-371,-289/4)`.

Why: No side is vertical. The inner side of `06`, `25`, `50` is above the side, and the inner side of `61`, `12` is below it. So these are the ten inequalities of `TricappedWithLinearMotionLocally`, divided by positive numbers. -/
def TricappedLinearMotionAndSlopesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    ∀ z : ℝ, 1 < z → b₁₃ < d₁ * z → d₃ * (z - 1) < z → d₁ < 1 + b₁₃ →
    ∀ c₁ c₂ c₃ p q : ℝ,
    let g := fun i j => ⟪x i - x 0, x j - x 0⟫
    let X := fun j => p - c₁ * g 3 j + c₃ * g 1 j
    let Y := fun j => q + (c₁ - z * c₃) * g 2 j + c₂ * (z * g 3 j - g 1 j)
    let G := (b₂₁ * z + b₂₃) / d₂
    let B := (b₂₃ * (z - 1) - (d₂ - 1) * z) / d₂
    let D := (d₁ * z - b₁₃) / (1 + b₁₃ - d₁)
    let E := (d₁ * z - b₁₃) / b₁₂;
    -G * X 0 < Y 0 ∧ -G * X 6 < Y 6 → Y 6 < B * X 6 ∧ Y 1 < B * X 1 → Y 1 < -z * X 1 ∧ Y 2 < -z * X 2 → D * X 2 < Y 2 ∧ D * X 5 < Y 5 → -E * X 5 < Y 5 ∧ -E * X 0 < Y 0 →
    IsLocallyRupert (Finset.univ.image x)

end LinearMotion

section LinearMotionInACell

/-! ## The linear motion in a larger set of views

The solid, the numbers of the caps and the vectors `l`, `m`, `w` from the hub to `1`, `2`, `3` are those of `TricappedWithLinearMotionLocally`. There the view is `z w - l`. Here it is `y m + z w - l`, for all `y` and `z` that show the same five faces. -/

open scoped RealInnerProductSpace

/-- **A linear motion in all views with the same visible faces.** Look along `y m + z w - l`. The first six inequalities for `y` and `z` say that the faces `123`, `136`, `235`, `035`, `036` are visible or seen from the side, and that the other five faces are hidden or seen from the side. Choose numbers `c₁`, `c₂`, `c₃` and `p`, `q`. If ten numbers are positive, then the solid is locally Rupert. The motion is that of `TricappedWithLinearMotionLocally`, which is the case `y = 0`.

If `y ≥ 0`, then the first and the fifth inequality follow from the others.

On the screen, `l` is the same as `y m + z w`, so we use the coordinates for the basis `m`, `w`. There the corners `0, 6, 1, 2, 5` of the outline are `(0, 0)`, `(b₂₁ y - d₂, b₂₁ z + b₂₃) / D₂`, `(y, z)`, `(1, 0)`, `(b₁₂ - d₁ y, b₁₃ - d₁ z) / D₁`.
The ten numbers `T X Y D r s t` have the same meaning as for `y = 0`: `(X, Y)` is the direction of a side, and `r`, `s`, `t` are the products of `D` times a corner with `l`, `m`, `w`.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be `(5,0,3)`, `(5,1,5)`, `(0,0,4)`, with the caps `4`, `5`, `6` at `(19/4,3/20,59/20)`, `(-5/3,2/3,3)`, `(5/2,-1/4,2)`. Then `d₁, b₁₂, b₁₃ = 3/2, 1, 1`, and `d₂, b₂₁, b₂₃ = 1, 3, 1`, and `d₃, b₃₁, b₃₂ = 1/2, 8, 3/2`. The products `l·l, l·m, l·w, m·m, m·w, w·w` are `34, 40, 12, 51, 20, 16`.
Take `y, z = 1/6, 1`, and `c₁, c₂, c₃ = 2, 5, 0`, and `p, q = 13, -8`. The smallest of the ten numbers is `1/2`. Here the face `136` is seen from the side, because `d₂ = 1` and `z = 1`.

Why: If all six inequalities are strict, then the outline is the pentagon `0, 6, 1, 2, 5`, and the proof is the same as for `y = 0`. If some are equalities, make `z` a little larger. Then the first five become strict, and the sixth and the ten numbers do not change much. -/
def TricappedWithLinearMotionInCellLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    ∀ y z : ℝ, 1 ≤ y + z → y ≤ d₂ * (y + z - 1) → b₁₃ ≤ d₁ * z → b₂₁ * y < d₂ → 0 ≤ b₂₃ * y + d₂ * z → d₃ * (y + z - 1) < z →
    ∀ c₁ c₂ c₃ p q : ℝ,
    let D₁ := 1 - d₁ + b₁₂ + b₁₃
    let D₂ := 1 - d₂ + b₂₁ + b₂₃
    let ll := ⟪x 1 - x 0, x 1 - x 0⟫
    let lm := ⟪x 1 - x 0, x 2 - x 0⟫
    let lw := ⟪x 1 - x 0, x 3 - x 0⟫
    let mm := ⟪x 2 - x 0, x 2 - x 0⟫
    let mw := ⟪x 2 - x 0, x 3 - x 0⟫
    let ww := ⟪x 3 - x 0, x 3 - x 0⟫
    let T := fun X Y D r s t : ℝ => Y * (D * p - c₁ * t + c₃ * r + y * (c₂ * t - c₃ * s)) - X * (D * q + (c₁ - z * c₃) * s - c₂ * r + z * c₂ * t)
    let hub := fun X Y => T X Y 1 0 0 0
    let one := fun X Y => T X Y 1 ll lm lw
    let two := fun X Y => T X Y 1 lm mm mw
    let five := fun X Y => T X Y D₁ (-(d₁ * ll) + b₁₂ * lm + b₁₃ * lw) (-(d₁ * lm) + b₁₂ * mm + b₁₃ * mw) (-(d₁ * lw) + b₁₂ * mw + b₁₃ * ww)
    let six := fun X Y => T X Y D₂ (b₂₁ * ll - d₂ * lm + b₂₃ * lw) (b₂₁ * lm - d₂ * mm + b₂₃ * mw) (b₂₁ * lw - d₂ * mw + b₂₃ * ww)
    0 < hub (b₂₁ * y - d₂) (b₂₁ * z + b₂₃) ∧ 0 < six (b₂₁ * y - d₂) (b₂₁ * z + b₂₃) →
    0 < six (D₂ * y - (b₂₁ * y - d₂)) (D₂ * z - (b₂₁ * z + b₂₃)) ∧ 0 < one (D₂ * y - (b₂₁ * y - d₂)) (D₂ * z - (b₂₁ * z + b₂₃)) →
    0 < one (1 - y) (-z) ∧ 0 < two (1 - y) (-z) →
    0 < two (b₁₂ - d₁ * y - D₁) (b₁₃ - d₁ * z) ∧ 0 < five (b₁₂ - d₁ * y - D₁) (b₁₃ - d₁ * z) →
    0 < five (d₁ * y - b₁₂) (d₁ * z - b₁₃) ∧ 0 < hub (d₁ * y - b₁₂) (d₁ * z - b₁₃) →
    IsLocallyRupert (Finset.univ.image x)

/-- **The same motion, if a cap slides along a side.** Look along `v = y m + z w - l` with `0 ≤ y < 1`, as in `TricappedWithLinearMotionInCellLocally`. Choose the rotation, that is the numbers `c₁`, `c₂`, `c₃`. Let `(X j, Y j)` be the velocity of the vertex `j` on the screen, in the coordinates for the basis `m`, `w`, if the hub is at rest. We can add any shift. Choose the shift such that the cap `6` slides along the side `61` with the speed `ξ`. If nine inequalities are true, then the solid is locally Rupert.

The slopes of the sides `06`, `61`, `12`, `25`, `50` are `-G`, `B`, `-C`, `D`, `-E`. The slope `G` does not occur in the inequalities.

For example, take the solid of the example for `TricappedWithLinearMotionInCellLocally`, with `y, z = 1/6, 1`, and `c₁, c₂, c₃ = 1, 6, -1`, and `ξ = 1`. Then `B, C, D, E` are `0`, `6/5`, `2/3`, `2/3`. The velocities `(X j, Y j)` of `1`, `2`, `5`, `6` are `(-82/3, -52)`, `(-63/2, -18)`, `(5/9, 248/3)`, `(-355/24, -37/2)`.

Why: There are ten inequalities, for both ends of the five sides. With this shift, the one for the cap `6` on `61` is an equality, but a small additional shift makes it strict and keeps the others. Three more follow from the signs of the horizontal velocities:
* The cap `6` moves to the right, and `-G < B`. So it moves to the inner side of `06`. The hub moves to the right, and `-G < -E`. So it is enough that the hub moves to the inner side of `50`.
* The cap `5` moves to the right, and `-E ≤ D`. So it is enough that it moves to the inner side of `25`.
* The corner `1` moves to the left, and `-C < B`. So it is enough that it moves to the inner side of `61`. -/
def TricappedWithASlidingCapLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    ∀ y z : ℝ, 0 ≤ y → y < 1 → y ≤ d₂ * (y + z - 1) → b₁₃ ≤ d₁ * z → b₂₁ * y < d₂ → d₃ * (y + z - 1) < z → d₁ < 1 + b₁₃ + d₁ * y →
    ∀ c₁ c₂ c₃ ξ : ℝ,
    let g := fun i j => ⟪x i - x 0, x j - x 0⟫
    let X := fun j => c₃ * g 1 j - c₁ * g 3 j + y * (c₂ * g 3 j - c₃ * g 2 j)
    let Y := fun j => c₁ * g 2 j - c₂ * g 1 j + z * (c₂ * g 3 j - c₃ * g 2 j)
    let B := (b₂₃ * (z - 1) - (d₂ - 1) * z) / (d₂ + (1 + b₂₃ - d₂) * y)
    let C := z / (1 - y)
    let D := (d₁ * z - b₁₃) / (1 + b₁₃ - d₁ + d₁ * y)
    let E := (d₁ * z - b₁₃) / (b₁₂ - d₁ * y)
    0 < ξ → X 6 < ξ → X 6 - X 5 < ξ → ξ < X 6 - X 1 →
    -E * (ξ - X 6) < B * ξ - Y 6 →
    D * (ξ - X 6 + X 5) < B * ξ - Y 6 + Y 5 →
    D * (ξ - X 6 + X 2) < B * ξ - Y 6 + Y 2 →
    B * ξ - Y 6 + Y 2 < -C * (ξ - X 6 + X 2) →
    Y 1 - Y 6 < B * (X 1 - X 6) →
    IsLocallyRupert (Finset.univ.image x)

/-- **Seventeen inequalities, linear in the lengths and angles.** Suppose that the caps are in the order `b₁₂ ≤ d₁`, `b₂₃ ≤ d₂`, `1 ≤ d₂`, `d₃ ≤ 1`, and not both `b₁₂ = d₁` and `d₃ = 1`, and not both `b₁₃ = d₁` and `d₂ = 1`. Look along `v = y m + w - l` with `y = d₂ / (2 b₂₁)`, and take the rotation of `TricappedWithASlidingCapLocally` with `c₂ = 2 b₂₁ / d₂ + η`, `c₁ = 1 + y c₂ - θ`, `c₃ = -θ`, where `θ` and `η` are formulas in the numbers of the caps and one constant `K`.
The speed `ξ` of the cap `6` has four lower bounds and four upper bounds. If every lower bound is smaller than every upper bound, and one more inequality is true, then the solid is locally Rupert. For fixed caps and fixed `K`, all 17 inequalities are linear in the six products of `l`, `m`, `w`.

Every number `K` is allowed. In the examples that we tried, `K = 5` was a good choice.

The lower bounds are `0`, `X 6`, `X 6 - X 5` and `(Y 6 + E X 6) / (B + E)`. The last one is written without the denominator. So the statement is also true if `B + E ≤ 0`. The upper bounds are `Cm`, `Dm` (for the corner `2` on `12` and on `25`), `DL` (for the cap `5` on `25`), and `Xl` (the corner `1` moves to the left).

For example, take the solid of the example for `TricappedWithLinearMotionInCellLocally`, and `K = 5`. Then `y, θ, η = 1/6, 15/32, 3/16`. The largest lower bound is `0`, and the smallest upper bound is `Xl = 2049/256`.

Why: With this rotation, the velocity of a point `P` is `(θ v·P - w·P, m·P + c₂ v·P)`. The inequalities of `TricappedWithASlidingCapLocally` are bounds for `ξ`, because `-C < B < D`. Take `ξ` a little smaller than the smallest upper bound.
If the solid is not locally Rupert, then the order of the caps gives the conditions for the view: `b₁₃ ≤ d₁` (`OuterFacesOfTricappedNoperts`: the caps are never in a cyclic order), and `d₁ < 1 + b₁₃` (`TricappedUnimodalAtCornerLevelLocally`), and `y < 1/2` because the solid is convex at the edge `03`. -/
def TricappedWithSeventeenBoundsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₂₃ ≤ d₂ → 1 ≤ d₂ → d₃ ≤ 1 → d₃ < 1 ∨ b₁₂ < d₁ → b₁₃ < d₁ ∨ 1 < d₂ →
    ∀ K : ℝ,
    let y := d₂ / (2 * b₂₁)
    let B := -(d₂ - 1) / (d₂ + (1 + b₂₃ - d₂) * y)
    let C := 1 / (1 - y)
    let D := (d₁ - b₁₃) / (1 + b₁₃ - d₁ + d₁ * y)
    let E := (d₁ - b₁₃) / (b₁₂ - d₁ * y)
    let θ := K * (d₃ / b₃₁) / D
    let η := K * (d₃ / b₃₁) / (1 + D)
    let v := y • (x 2 - x 0) + (x 3 - x 0) - (x 1 - x 0)
    let X := fun j => θ * ⟪v, x j - x 0⟫ - ⟪x 3 - x 0, x j - x 0⟫
    let Y := fun j => ⟪x 2 - x 0, x j - x 0⟫ + (2 * b₂₁ / d₂ + η) * ⟪v, x j - x 0⟫
    let Cm := -(Y 2 - Y 6 + C * (X 2 - X 6)) / (B + C)
    let Dm := (Y 2 - Y 6 - D * (X 2 - X 6)) / (D - B)
    let DL := (Y 5 - Y 6 - D * (X 5 - X 6)) / (D - B)
    let Xl := X 6 - X 1
    (∀ U ∈ ({Cm, Dm, DL, Xl} : Set ℝ), 0 < U ∧ X 6 < U ∧ X 6 - X 5 < U ∧ Y 6 + E * X 6 < (B + E) * U) →
    Y 1 - Y 6 < B * (X 1 - X 6) →
    IsLocallyRupert (Finset.univ.image x)

end LinearMotionInACell

section NineInequalities

/-! ## The linear motion with nine inequalities

The solid, the numbers of the caps and the vectors `l`, `m`, `w` from the hub to `1`, `2`, `3` are those of the section `OneCloseOuterFace`, and one outer face is close to the hub: `d₃ < 1`, or `d₃ = 1` with more conditions. -/

open scoped RealInnerProductSpace

/-- **A plane through an edge at the hub, parallel to an edge at a cap.** Let `b₁₂ ≤ d₁`, `b₂₃ ≤ d₂`, `d₃ < 1` (or `d₃ = 1`, `b₁₂ < d₁` and `1 ≤ d₂`), and `b₁₃ < d₁` or `1 < d₂`. Take the plane that contains the edge `02` and is parallel to the edge `35`. If the corner `3` and the cap `6` are on the same side of this plane, then the solid is locally Rupert, for all lengths and angles.
In the coordinates for the basis `l`, `m`, `w`, the plane is `(1 - d₁ + b₁₂) X = d₁ Z`. So the condition is `(1 - d₁ + b₁₂) b₂₁ < d₁ b₂₃`.

For example, let the hub be the origin, and let the corners `1`, `2`, `3` be the unit vectors, with the caps `4`, `5`, `6` at `(6,2,-1)/9`, `(-10,9,9)/14`, `(9,-8,6)/13`. Then `d₁, b₁₂, b₁₃ = 5/3, 3/2, 3/2`, and `d₂, b₂₁, b₂₃ = 4/3, 3/2, 1`, and `d₃, b₃₁, b₃₂ = 1/2, 3, 1`. The two sides are `5/4` and `5/3`.
The second solid of the example for `TricappedAcuteAngleBetweenTwoCapsLocally` is an example with `d₃ = 1`. The two sides are `3/4` and `1`.
For both solids the conditions of `TricappedWithTwoSimilarCapsLocally` and `TricappedUnimodalAtCornerLevelLocally` are wrong.

Why: Suppose that the solid is not locally Rupert. Then four inequalities are true for the scalar products:
* Along the line in which the planes of `136` and `235` meet, the cap `5` is not lower than the hub (`HeightsInFiveViewsOfTricappedNoperts`).
* In the direction from `2` to `3`, the cap `5` is not lower than the hub.
* In the direction from the hub to `3`, the cap `5` is not lower than `2` (`HeightsInTheViewAlongAHubEdge`).
* The angle between the half-planes from the line `02` through the caps `5` and `6` is not acute (`TricappedAcuteAngleBetweenTwoCapsLocally`).

Let `y` be the number for which `l - (b₁₃ / d₁) w - y m` is perpendicular to `m`. By older inequalities, `0 < y < d₂ / b₂₁ < b₁₂ / d₁`. The number `(1 - d₁ + b₁₂) / d₁ - b₂₃ / b₂₁`, times a positive factor, is a sum of the four slacks with factors that contain `y`. If this number were negative, then all four factors would be nonnegative, and the sum would not be negative. -/
def TricappedCapBehindParallelPlaneLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₂₃ ≤ d₂ → d₃ < 1 ∨ d₃ = 1 ∧ b₁₂ < d₁ ∧ 1 ≤ d₂ → b₁₃ < d₁ ∨ 1 < d₂ → (1 - d₁ + b₁₂) * b₂₁ < d₁ * b₂₃ → IsLocallyRupert (Finset.univ.image x)

/-- **Nine inequalities.** This is `TricappedWithSeventeenBoundsLocally` for `d₃ < 1`, or for `d₃ = 1`, `b₁₂ < d₁`, `1 ≤ d₁` and `1 ≤ d₂`, with a region of rotations for which eight of the 17 inequalities are always true. The view is `v = y m + w - l` with `y = d₂ / (2 b₂₁)`, and the velocity of a point `P` is `(θ v·P - w·P, m·P + (2 b₂₁ / d₂ + η) v·P)`.
The numbers `θ` and `η` are arbitrary, with `0 < θ`, `0 ≤ η`, `η ≤ D θ ≤ η + 2 q` and `η ≤ 3 q` with `q = (b₂₃ / d₂) (1 + b₁₃ - d₁) / d₁`, and not both `η = 0` and `d₂ = 1`. For the lower bound `(Y 6 + E X 6) / (B + E)` of the speed there are four inequalities, for `X 6 - X 5` there are three, and for `0` there are two.

For example, take the solid of the example for `TricappedWithLinearMotionInCellLocally`, with `θ = 15/32` and `η = 3/16`. Then `D θ = 5/16` and `q = 1/3`.
An example with `d₃ = 1` is the second solid of the example for `TricappedAcuteAngleBetweenTwoCapsLocally`, with `θ = 4` and `η = 1/2`. Then `D θ = 12/17` and `q = 3/16`.

If the solid is not locally Rupert, then `θ = 5 (d₃ / b₃₁) / D` and `η = 3 d₃ / b₃₁` satisfy these conditions, because `d₃ / b₃₁ ≤ q`.

Why: Suppose that the solid is not locally Rupert. The inequalities that are always true are:
* `0 < Xl`, and the inequality for the corner `1` on `61`. In the view `v` the cap `6` is higher than the corner `1`, and in the direction `w` it is not higher (`HeightsInTheViewAlongAHubEdge`). The first fact is a sum of slacks of the inequalities for the views in `HeightsInFiveViewsOfTricappedNoperts`.
* `0 < DL`. Use the four inequalities and the result of `TricappedCapBehindParallelPlaneLocally`. Together they say that the product of `m` with the cap `5` is large and that of `m` with the cap `6` is small. An inequality in the numbers of the caps is left, and it follows from `TricappedWithTwoSimilarCapsLocally`.
* `X 6 - X 5 < DL`. The same facts are used. If the slope `B` is close to `0`, then the inequality that is left is true because `η` and `D θ` are at most `3 q` and `5 q`. Otherwise `(d₁ - b₁₃) / d₁` is small.
* The four inequalities with the lower bound `X 6`. The number `Y 6 - B X 6` is not negative. If `B + E ≤ 0`, then also `Y 6 + E X 6` is not negative, and the last inequality for `Xl` would be wrong. So `B + E > 0`, and then `(B + E) (U - X 6)` is larger than `Y 6 - B X 6`, for each upper bound `U`. -/
def TricappedWithNineBoundsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₂₃ ≤ d₂ → d₃ < 1 ∨ d₃ = 1 ∧ b₁₂ < d₁ ∧ 1 ≤ d₁ ∧ 1 ≤ d₂ → b₁₃ < d₁ ∨ 1 < d₂ →
    ∀ θ η : ℝ,
    let y := d₂ / (2 * b₂₁)
    let B := -(d₂ - 1) / (d₂ + (1 + b₂₃ - d₂) * y)
    let C := 1 / (1 - y)
    let D := (d₁ - b₁₃) / (1 + b₁₃ - d₁ + d₁ * y)
    let E := (d₁ - b₁₃) / (b₁₂ - d₁ * y)
    let v := y • (x 2 - x 0) + (x 3 - x 0) - (x 1 - x 0)
    let X := fun j => θ * ⟪v, x j - x 0⟫ - ⟪x 3 - x 0, x j - x 0⟫
    let Y := fun j => ⟪x 2 - x 0, x j - x 0⟫ + (2 * b₂₁ / d₂ + η) * ⟪v, x j - x 0⟫
    let Cm := -(Y 2 - Y 6 + C * (X 2 - X 6)) / (B + C)
    let Dm := (Y 2 - Y 6 - D * (X 2 - X 6)) / (D - B)
    let DL := (Y 5 - Y 6 - D * (X 5 - X 6)) / (D - B)
    let Xl := X 6 - X 1
    0 < θ → 0 ≤ η → 0 < η ∨ 1 < d₂ → η ≤ D * θ → D * θ ≤ η + 2 * (b₂₃ / d₂) * ((1 + b₁₃ - d₁) / d₁) → η ≤ 3 * (b₂₃ / d₂) * ((1 + b₁₃ - d₁) / d₁) →
    0 < Cm → 0 < Dm →
    (∀ U ∈ ({Cm, Dm, Xl} : Set ℝ), X 6 - X 5 < U ∧ Y 6 + E * X 6 < (B + E) * U) → Y 6 + E * X 6 < (B + E) * DL →
    IsLocallyRupert (Finset.univ.image x)

/-- **A small weight in a cap on the base.** A tetrahedron `0123` with caps `4`, `5`, `6` on the three faces at the hub `0`, numbered as in
`TricappedWithNineBoundsLocally`. The cap `5` is over the face `013`, and its numbers are given by `0 + b₁₂·2 + b₁₃·3 = d₁·1 + (1 + b₁₂ + b₁₃ - d₁)·5`.
Suppose that the plane of the face `035` is not farther from `1` than from `2` (`b₁₂ ≤ d₁`), that the plane of the face `016` is not farther from `2` than from `3` (`b₂₃ ≤ d₂`),
and that the outer face `124` is closer to the hub than to `3` (`d₃ < 1`); it can also have the same distance from both (`d₃ = 1`), if `b₁₂ < d₁`, `1 ≤ d₁` and `1 ≤ d₂`.
If the weight `b₁₃` of the corner `3` is at most a fifth of `d₁`, then the solid is locally Rupert.

For example, let the hub be the origin, let the corners `1`, `2`, `3` be `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, and let the caps `4`, `5`, `6` be `(10,5,-1)/24`, `(-20,15,4)/19`, `(4,-2,1)/5`.
Then `d₁, b₁₂, b₁₃ = 1, 3/4, 1/5`, and `d₂, b₂₁, b₂₃ = 1, 2, 1/2`, and `d₃, b₃₁, b₃₂ = 1/10, 1, 1/2`. -/
def TricappedWithSmallWeightInCapLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₂₃ ≤ d₂ → d₃ < 1 ∨ d₃ = 1 ∧ b₁₂ < d₁ ∧ 1 ≤ d₁ ∧ 1 ≤ d₂ →
    5 * b₁₃ ≤ d₁ → IsLocallyRupert (Finset.univ.image x)

/-- **A cap below a slope.** A tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, numbered as in `IsCapWithNumbers`. Let `a`, `b`, `c`
be the coordinates with respect to the edges `01`, `02`, `03`. The condition says:
* `1 ≤ d₁, d₂, d₃`: In the equation of each cap, the number of the vertex of the tetrahedron opposite to the cap is at least `1`.
* `b₁₂ < d₁`, `b₁₃ < d₁`, `b₂₃ < d₂`: The planes of the faces `035` and `025` are `d₁ b + b₁₂ a = 0` and `d₁ c + b₁₃ a = 0`, and the plane of the face `016` is
  `d₂ c + b₂₃ b = 0`. So these faces of the caps are closer to faces of the tetrahedron than to the planes `b + a = 0`, `c + a = 0` and `c + b = 0`.
* `b₁₂ (b₂₁ + b₂₃ - d₂) < d₂`: The number `b₁₂` of the face `035` is small compared with the numbers of the cap `6`.

Then the solid is locally Rupert. -/
def TricappedWithCapBelowSlopeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    1 ≤ d₁ → 1 ≤ d₂ → 1 ≤ d₃ → b₁₂ < d₁ → b₁₃ < d₁ → b₂₃ < d₂ → b₁₂ * (b₂₁ + b₂₃ - d₂) < d₂ →
    IsLocallyRupert (Finset.univ.image x)

/-- **One determinant for a tetrahedron with three caps.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, and the numbers of the
caps are as in `IsCapWithNumbers`. Let `l`, `m`, `w` be the edges from the hub `0` to `1`, `2`, `3`, let `M` be the edge from the hub to the cap `6`, and let
`s = (w - l) - (1 - b₁₃ / d₁) • (w - m)`. If `⟪m, s⟫ * ⟪m, M⟫ < ⟪m, m⟫ * ⟪s, M⟫`, then the solid is locally Rupert.

The conditions on the nine numbers are `1 ≤ d₂`, `d₂ < b₂₁`, `b₁₃ < d₁`, `b₂₃ < d₂`, `d₁ < b₁₂ + b₁₃`, `1 < d₁ + d₂ - b₂₃` and `b₂₃ * (1 - d₁ + b₁₃) < d₂ * b₁₃`. The last two are true if
`1 ≤ d₁`. There is no condition on `d₃`, the number of the cap `4`.

Why: Move the view from `m` in the direction `s`, until the corner `2` is level with the hub. The determinant says that the cap `6` is then higher than the hub. A little
further on, `2` is below the hub, and the outline is unimodal. -/
def TricappedWithOneDeterminantLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    1 ≤ d₂ → d₂ < b₂₁ → b₁₃ < d₁ → b₂₃ < d₂ → d₁ < b₁₂ + b₁₃ → 1 < d₁ + d₂ - b₂₃ → b₂₃ * (1 - d₁ + b₁₃) < d₂ * b₁₃ →
    let m := x 2 - x 0
    let M := x 6 - x 0
    let s := ((x 3 - x 0) - (x 1 - x 0)) - (1 - b₁₃ / d₁) • ((x 3 - x 0) - (x 2 - x 0))
    ⟪m, s⟫ * ⟪m, M⟫ < ⟪m, m⟫ * ⟪s, M⟫ → IsLocallyRupert (Finset.univ.image x)

end NineInequalities

section ViewThroughTheHub

/-! ## Tetrahedra with three caps: a view through the hub -/

open scoped RealInnerProductSpace

/-- **A quadrilateral view through the hub.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, and the numbers of the caps are those of `IsCapWithNumbers`.
Look along `u = y (1 - 0) + z (2 - 0) - (3 - 0)`,
for weights `y`, `z` with the seven inequalities below. Then the outline is the quadrilateral `5, 3, 6, 0`. If the hub or the corner `3` is higher than the cap `5` or than the cap `6`, then the solid
is locally Rupert.
The seven inequalities hold for example with `d₁ = d₂ = d₃ = 2`, the numbers `b` equal to `11 / 5`, and `y = z = 7 / 8`.

Why: Suppose that the solid is not locally Rupert. Then the heights at an outline with four corners alternate, so one of the four comparisons fails only if both caps are at or below both the hub and
the corner `3`.
The numbers of the two caps, with `b₁₂ b₂₁ > d₁ d₂`, do not allow this. -/
def TricappedWithQuadViewThroughHubLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    ∀ y z : ℝ, 0 < y → 0 < z → y < d₁ * (y + z - 1) → z < d₂ * (y + z - 1) → b₁₃ * y < d₁ → b₂₃ * z < d₂ → d₃ * y < b₃₁ → d₃ * z < b₃₂ →
    let u := y • (x 1 - x 0) + z • (x 2 - x 0) - (x 3 - x 0)
    let h := fun i => ⟪u, x i⟫
    h 5 < h 0 ∨ h 5 < h 3 ∨ h 6 < h 0 ∨ h 6 < h 3 → IsLocallyRupert (Finset.univ.image x)

end ViewThroughTheHub

section TricappedMiddleRange

/-! ## Tetrahedra with three caps: the middle range of the middle corner -/

open scoped RealInnerProductSpace

/-- **A high middle corner, or a bounded second cap, gives local Rupert.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, as in
`OuterFacesOfTricappedNoperts`. Look along the edge `03`, and let `h i` be the height of the vertex `i` above the hub `0`,
that is, the product of `x 3 - x 0` with `x i - x 0`. Let `b₁₂ ≤ d₁`, `b₁₃ < d₁`, `b₂₃ < d₂`, `d₃ ≤ 1`, not both `b₁₂ = d₁` and `d₃ = 1`, and `1 ≤ d₁`, `1 ≤ d₂`. The solid is locally Rupert if one of
the following holds:
* `(1 + b₁₃) (h 3 - h 2) ≤ h 3`, that is, the corner `2` is high compared with `3`,
* `(b₂₁ - d₂) b₃₁ ≤ d₃ b₂₁`. Then the height of the corner `2` is arbitrary.

This contains `TricappedMiddleCornerHighOrLowLocally`, where the second condition also asks that the corner `2` is low.

For example, let the hub be the origin, let the corners `1`, `2`, `3` be at `(1/5,1,3/4)`, `(0,0,3/4)`, `(1,0,3/4)`, and let the caps `4`, `5`, `6` have the coefficients `(10,15,-3)/25`,
`(-10,9,6)/15`, `(5,-4,2)/7` with respect to these three corners. Then `d₁, b₁₂, b₁₃ = 1, 9/10, 3/5`,
and `d₂, b₂₁, b₂₃ = 1, 5/4, 1/2`, and `d₃, b₃₁, b₃₂ = 1, 10/3, 5`. Here `h 3 = 25/16` and `h 3 - h 2 = 1`: the corner `2` is neither high nor low.

Why: If the corner `2` is high or low, use `TricappedMiddleCornerHighOrLowLocally`. In the middle range, the failure of two level views of a solid that is not locally Rupert gives a
solution of a system of inequalities in three unknowns, with six numbers from the solid as
coefficients. The system has no solution. This is proved by case distinctions and polynomial certificates with nonnegative coefficients, which the kernel checks. -/
def TricappedHighCornerOrLowCapLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ ≤ d₁ → b₁₃ < d₁ → b₂₃ < d₂ → d₃ ≤ 1 → b₁₂ < d₁ ∨ d₃ < 1 → 1 ≤ d₁ → 1 ≤ d₂ →
    let h := fun i => ⟪x 3 - x 0, x i - x 0⟫
    (1 + b₁₃) * (h 3 - h 2) ≤ h 3 ∨ (b₂₁ - d₂) * b₃₁ ≤ d₃ * b₂₁ →
    IsLocallyRupert (Finset.univ.image x)

end TricappedMiddleRange

section TricappedTieOfTwoFaces

/-! ## Tetrahedra with three caps: a tie of two faces -/

open scoped RealInnerProductSpace

/-- **Two parallel faces of a tetrahedron with three caps.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, as in
`OuterFacesOfTricappedNoperts`. Let `b₁₂ = d₁` and `d₃ = 1`, so that the faces `035` and `124` are parallel. Then the solid is locally Rupert if `b₃₂ ≤ 1`, or if `d₁ ≤ b₃₂`, or if `b₁₃ ≤ d₁` and `b₂₃ ≤ d₂`.
So the only case that is left open here is `1 < b₃₂ < d₁` with `d₁ < b₁₃` or `d₂ < b₂₃`. In the normal order of the cap numbers we have `b₁₃ ≤ d₁` and `b₂₃ ≤ d₂`, so it does not occur there. By symmetry the same holds for all numberings.

For example, let the hub be the origin, let the corners `1`, `2`, `3` be the unit vectors, and let `d₁, b₁₂, b₁₃ = 2, 2, 3/2`, and `d₂, b₂₁, b₂₃ = 2, 3, 3/2`, and `d₃, b₃₁, b₃₂ = 1, 2, 3/2`.

Why: If `d₁ ≤ b₃₂`, this is `TricappedFaceParallelToBaseEdgeLocally`. Otherwise suppose that the solid is not locally Rupert. The edge from the hub to the cap `4` is perpendicular to both faces, and seen along this edge the angle at the hub between the corners
`1` and `2` is not obtuse. If `1 < b₃₂`, then the criteria for paths of views in the plane of the base contradict this. If `b₃₂ ≤ 1`, then the angle is a right angle. Now look along a line that is parallel to both faces and almost parallel to the edge `12`. Both faces are seen as segments, and the corner `6`, which is between their planes,
is strictly inside the shadow. So `TouchingChordsWithHiddenVerticesLocally` gives a motion. -/
def TricappedWithTwoParallelFacesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    b₁₂ = d₁ → d₃ = 1 → b₃₂ ≤ 1 ∨ d₁ ≤ b₃₂ ∨ b₁₃ ≤ d₁ ∧ b₂₃ ≤ d₂ →
    IsLocallyRupert (Finset.univ.image x)

end TricappedTieOfTwoFaces

section TricappedOneCloseOuterFace

/-! ## Tetrahedra with three caps: one close outer face -/

/-- **One of the two outer faces is close to the hub, the other one is not.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, as in `OuterFacesOfTricappedNoperts`.
Here `d₂ < 1`, so the outer face `136` at the cap on `013` is closer to the hub than to the corner `2`, and `1 ≤ d₃`, so the outer face `124` is not closer to the hub than to the corner `3`. Suppose that `b₁₂ ≤ d₁`, `b₁₃ ≤ d₁` and `b₂₃ ≤ d₂`.
Then the solid is locally Rupert, for all lengths and angles. The number `d₁` of the third outer face is arbitrary.

For example, let the hub be the origin, let the corners `1`, `2`, `3` be the unit vectors, and let `d₁, b₁₂, b₁₃ = 19/5, 71/20, 63/20`, `d₂, b₂₁, b₂₃ = 7/10, 7/4, 7/10`, `d₃, b₃₁, b₃₂ = 5/4, 19/10, 7/5`.
Then the cap `4` is at `(38, 28, -25)/61`, the cap `5` is at `(-38, 71/2, 63/2)/39`, and the cap `6` is at `(35, -14, 14)/55`.

Why: Suppose that the solid is not locally Rupert. Views through the hub give eight linear inequalities for the inner products of the three edges at the hub. There is a family of sums of these inequalities with two free numbers, and each sum is impossible if a condition on the numbers of the caps holds.
One of two such conditions always holds, because a certain positive combination of them is a polynomial with nonnegative coefficients. In the tie `b₁₂ = d₁`, `d₃ = 1` this is `TricappedWithTwoParallelFacesLocally`. -/
def TricappedFace2CloseFace3NotLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    1 ≤ d₃ → d₂ < 1 → b₁₂ ≤ d₁ → b₁₃ ≤ d₁ → b₂₃ ≤ d₂ → IsLocallyRupert (Finset.univ.image x)

end TricappedOneCloseOuterFace

section TricappedOneParallelOuterFace

/-! ## Tetrahedra with three caps: one outer face parallel to a hub edge -/

/-- **One outer face is parallel to a hub edge, and no outer face is close to the hub.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, as in `OuterFacesOfTricappedNoperts`.
The outer face at a cap is the face of the cap on an edge of the base `123`. Its number `d₁`, `d₃` for the outer faces `235`, `124` compares the distances of its plane from the hub `0` and from the corner across: A number below `1` says that the face is closer to the hub.
Here the number of the outer face `136` is `d₂ = 1`, so this face is parallel to the edge `02`, and `1 ≤ d₁`, `1 < d₃`. The numbers `b` compare the distances of the other faces of the caps from two corners (`IsCapWithNumbers`). Suppose that `b₁₂ ≤ d₁`, `b₁₃ ≤ d₁` and `b₂₃ ≤ 1`.
Then the solid is locally Rupert, for all lengths and angles.

For example, let the hub be the origin, let the corners `1`, `2`, `3` be the unit vectors, and let `d₁, b₁₂, b₁₃ = 1, 3/4, 3/4`, `b₂₁, b₂₃ = 2, 1/2`, `d₃, b₃₁, b₃₂ = 3/2, 5/2, 4`.
Then the cap `4` is at `(5/12, 2/3, -1/4)`, the cap `5` is at `(-2/3, 1/2, 1/2)`, and the cap `6` is at `(4/5, -2/5, 1/5)`.

Why: In the three ties `b₁₂ = d₁`, `b₁₃ = d₁`, `b₂₃ = 1` a face at the hub is parallel to an edge of the base, and `TricappedFaceParallelToBaseEdgeLocally` or `TricappedWithTwoParallelFacesLocally` applies, for a suitable numbering.
Otherwise suppose that the solid is not locally Rupert. Then views through the hub and two statements about the caps give seven linear inequalities for the inner products of the three edges at the hub.
A sum of some of them with nonnegative coefficients, chosen step by step, leaves a linear inequality in two of the unknowns that contradicts their lower and upper bounds. The signs that this needs are those of two polynomials without negative coefficients. -/
def TricappedFace2ParallelNoCloseLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 1 b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    1 ≤ d₁ → 1 < d₃ → b₁₂ ≤ d₁ → b₁₃ ≤ d₁ → b₂₃ ≤ 1 → IsLocallyRupert (Finset.univ.image x)

end TricappedOneParallelOuterFace

section TricappedSmallFirstNumber

/-! ## Tetrahedra with three caps: the first number is at most one -/

/-- **A tetrahedron with three caps with `d₁ ≤ 1 ≤ d₃`.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and
`6` on `013`, as in `OuterFacesOfTricappedNoperts`. The vertex `0` is the *hub*, and `123` is the *base*. The numbers of the caps are those of
`IsCapWithNumbers`: The plane of the outer face `235` has the distances `d₁ : 1` from the hub and from the corner `1`, and that of the outer
face `124` has the distances `d₃ : 1` from the hub and from `3`. The faces `035` and `025` have the distances `b₁₂ : d₁` from `1` and `2`, and
`b₁₃ : d₁` from `1` and `3`; the face `016` has the distances `b₂₃ : d₂` from `2` and `3`.

So let `235` be at least as close to the hub as to `1` (`d₁ ≤ 1`), let `124` be at least as close to `3` as to the hub (`1 ≤ d₃`), and let
`b₁₂ ≤ d₁`, `b₁₃ ≤ d₁`, `b₂₃ ≤ d₂`. Then the solid is locally Rupert, for all lengths and angles. There is no condition on `d₂`.

For example, `d₁, b₁₂, b₁₃ = 1/2, 3/8, 61/200`, `d₂, b₂₁, b₂₃ = 2, 4, 6/5`, `d₃, b₃₁, b₃₂ = 10, 50/3, 25` qualify.

Why: Let `b₂₃ < d₂`. Look along directions in which the corners `2` and `3` of the base have the same height. These views form a line, from
the foot of the perpendicular dropped from the edge to the corner `1` to the view parallel to the face of the cap `4` at that corner. Near the
first end the outline is the pentagon `1, 6, 3, 2, 4`, and near the second end it is `0, 6, 3, 2, 4`. In the first one the cap `6` may be
above the plane through `2` and `3` perpendicular to the direction of the view, and in the second one the cap `4` may be below it. The metric
inequalities that a solid satisfies which is not locally Rupert show that one of the two happens. Then the view is as in
`PlaneViewLocally`. If `b₂₃ = d₂`, then the face `016` is parallel to the edge `23`, and
`TricappedFaceParallelToBaseEdgeLocally` or, for `d₁ = 1`, `TricappedWithTwoParallelFacesLocally` applies, with the
corners numbered `2, 3, 1`. -/
def TricappedSmallFirstLargeThirdLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    d₁ ≤ 1 → 1 ≤ d₃ → b₁₂ ≤ d₁ → b₁₃ ≤ d₁ → b₂₃ ≤ d₂ → IsLocallyRupert (Finset.univ.image x)

end TricappedSmallFirstNumber

section TricappedPositiveProduct

/-! ## Tetrahedra with three caps: two caps seen along an edge at the hub -/

/-- **A positive product along an edge at the hub.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on
`013`, with the numbers of `IsCapWithNumbers`. Suppose `1 ≤ d₁`, and `b₁₂ < d₁`, `b₁₃ < d₁`, `b₂₃ < d₂`. There is no condition on `d₂` or
`d₃`. Let `l`, `L`, `M` be the vectors from the hub `0` to the corner `1` and to the caps `5` and `6`, and let `x'` be the projection of `x` perpendicular to `l`.
If `L'·M' > 0`, the solid is locally Rupert. (The last hypothesis is this inequality, multiplied by `l·l`.)

For example, let the hub be the origin, let the corners `1`, `2`, `3` be the unit vectors, and let `d₁, b₁₂, b₁₃ = 1, 2/5, 4/5`,
`d₂, b₂₁, b₂₃ = 1, 4, 4/5`, `d₃, b₃₁, b₃₂ = 2, 4, 4`. Then the cap `4` is at `(4/7, 4/7, -2/7)`, the cap `5` at `(-5/6, 1/3, 2/3)` and the
cap `6` at `(5/6, -5/24, 1/6)`.

Why: Look along the views perpendicular to the edge `01`. They form a pencil `m - I l - N w`, where `m` and `w` are the vectors from the hub
to the corners `2` and `3`. Take `N` between `d₃ / b₃₂` and `b₂₃ / d₂`, and turn the view a little, so that the corner `1` is above the hub.
The positive product says that at the upper end of this range the cap `5` is below the hub. So there is an `N` in the range in which the cap
`5` is below the hub and the cap `4` is above it. There the outline is one of twelve polygons, and between the caps the corner `3` is never a
peak. -/
def TricappedPositiveProductHubEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    1 ≤ d₁ → b₁₂ < d₁ → b₁₃ < d₁ → b₂₃ < d₂ →
    ⟪x 5 - x 0, x 1 - x 0⟫ * ⟪x 6 - x 0, x 1 - x 0⟫ < ⟪x 5 - x 0, x 6 - x 0⟫ * ⟪x 1 - x 0, x 1 - x 0⟫ → IsLocallyRupert (Finset.univ.image x)

/-- **Two products of opposite sign along the second edge at the hub.** The solid and the numbers of the caps are those of
`TricappedPositiveProductHubEdgeLocally`. Suppose `1 ≤ d₂`, `1 ≤ d₃`, and `b₁₂ < d₁`, `b₁₃ < d₁`, `b₂₃ < d₂`. There is no
condition on `d₁`. Let `m` be the vector from the hub `0` to the corner `2`, let `L`, `M`, `W` be the vectors from the hub to the caps `5`,
`6` and `4`, and let `x'` be the projection of `x` perpendicular to `m`. If `L'·M' > 0 > L'·W'`, the solid is locally Rupert. (The last two
hypotheses are these inequalities, multiplied by `m·m`.)

So, looking along the edge `02`, the solid is locally Rupert if the cap `5` is on the same side of the line through that edge as the cap
`6`, and on the other side as the cap `4`, in the sense of the angle: less than a right angle from `6` and more than one from `4`.

For example, let the hub be the origin, let the corners be `1 = (1, 0, 0)`, `2 = (-1, 4, 0)`, `3 = (-3, -5/2, 7)`, and let
`d₁, b₁₂, b₁₃ = 1, 2/5, 4/5`, `d₂, b₂₁, b₂₃ = 1, 4, 4/5`, `d₃, b₃₁, b₃₂ = 2, 4, 4`. This solid also satisfies the hypotheses of
`TricappedMixedSignsHubEdge3Locally`.

Why: Look along a view perpendicular to the edge `02` in which the corner `2` is level with the hub, the caps `5` and `6` are above it and
the cap `4` is below it. The two products and the inequalities that hold for every solid which is not locally Rupert give such a view. Turn
it a little, so that `2` is below the hub. The outline is one of twelve polygons, and each of them has one valley. -/
def TricappedMixedSignsHubEdge2Locally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    1 ≤ d₂ → 1 ≤ d₃ → b₁₂ < d₁ → b₁₃ < d₁ → b₂₃ < d₂ →
    ⟪x 5 - x 0, x 2 - x 0⟫ * ⟪x 6 - x 0, x 2 - x 0⟫ < ⟪x 5 - x 0, x 6 - x 0⟫ * ⟪x 2 - x 0, x 2 - x 0⟫ →
    ⟪x 5 - x 0, x 4 - x 0⟫ * ⟪x 2 - x 0, x 2 - x 0⟫ < ⟪x 5 - x 0, x 2 - x 0⟫ * ⟪x 4 - x 0, x 2 - x 0⟫ → IsLocallyRupert (Finset.univ.image x)

/-- **Two products of opposite sign along the third edge at the hub.** This is
`TricappedMixedSignsHubEdge2Locally` with the edge `w` from the hub `0` to the corner `3` in place of
`m`, and with `M` and `W` exchanged: if `x'` is the projection of `x` perpendicular to `w` and `L'·W' > 0 > L'·M'`, the solid is locally
Rupert. The other hypotheses are the same.

So, looking along the edge `03`, the solid is locally Rupert if the cap `5` is less than a right angle from the cap `4` and more than one
from the cap `6`.

Why: The view and the outlines are those for the second edge, with the corners `2` and `3` exchanged, and the caps `6` and `4`. -/
def TricappedMixedSignsHubEdge3Locally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    1 ≤ d₂ → 1 ≤ d₃ → b₁₂ < d₁ → b₁₃ < d₁ → b₂₃ < d₂ →
    ⟪x 5 - x 0, x 3 - x 0⟫ * ⟪x 4 - x 0, x 3 - x 0⟫ < ⟪x 5 - x 0, x 4 - x 0⟫ * ⟪x 3 - x 0, x 3 - x 0⟫ →
    ⟪x 5 - x 0, x 6 - x 0⟫ * ⟪x 3 - x 0, x 3 - x 0⟫ < ⟪x 5 - x 0, x 3 - x 0⟫ * ⟪x 6 - x 0, x 3 - x 0⟫ → IsLocallyRupert (Finset.univ.image x)

/-- **The two forced signs along the third edge at the hub.** The solid, the numbers of the caps and the notation are those of
`TricappedMixedSignsHubEdge3Locally`: `w` is the edge from the hub `0` to the corner `3`, the vectors
`L`, `M`, `W` go from the hub to the caps `5`, `6` and `4`, and `x'` is the projection of `x` perpendicular to `w`. Suppose `1 ≤ d₂`,
`1 ≤ d₃`, and `b₁₂ < d₁`, `b₁₃ < d₁`, `b₂₃ < d₂`. If the solid is not locally Rupert, then `L'·M' < 0` and `L'·W' ≤ 0`. (The two
conclusions are these inequalities, multiplied by `w·w`.)

So, looking along the edge `03`, the cap `5` is more than a right angle from the cap `6` and not less than one from the cap `4`: seen from
the line through that edge, the cap `5` is on the other side from both of them.

The numerical hypotheses hold for `d₁, b₁₂, b₁₃ = 2, 3/2, 3/2`, `d₂, b₂₁, b₂₃ = 2, 3, 3/2` and `d₃, b₃₁, b₃₂ = 2, 3, 3`.

Why: The second sign follows from the first and the statement about two products of opposite sign. For the first: if `L'·M' ≥ 0`, views next
to the direction of a base edge and past the base plane give inequalities on the shape of the tetrahedron which force `L'·M' > 0 > L'·W'` for
the second edge at the hub, and then the solid is locally Rupert. -/
def TricappedTwoSignsHubEdge3 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    1 ≤ d₂ → 1 ≤ d₃ → b₁₂ < d₁ → b₁₃ < d₁ → b₂₃ < d₂ → ¬ IsLocallyRupert (Finset.univ.image x) →
    ⟪x 5 - x 0, x 6 - x 0⟫ * ⟪x 3 - x 0, x 3 - x 0⟫ < ⟪x 5 - x 0, x 3 - x 0⟫ * ⟪x 6 - x 0, x 3 - x 0⟫ ∧
      ⟪x 5 - x 0, x 4 - x 0⟫ * ⟪x 3 - x 0, x 3 - x 0⟫ ≤ ⟪x 5 - x 0, x 3 - x 0⟫ * ⟪x 4 - x 0, x 3 - x 0⟫

end TricappedPositiveProduct

section TriangleViews

/-! ## A larger triangle against a view along a line -/

open scoped RealInnerProductSpace

/-- **Four maps for a tetrahedron with three caps.** The hub `x 0` and the corners `x 1`, `x 2`, `x 3` of the base span a tetrahedron with the
edges `l`, `m`, `w` from the hub; the caps `x 5`, `x 6`, `x 4` have the numbers of `IsCapWithNumbers`, written here by the shape numbers
`p = b₁₂ / d₁`, `q = b₁₃ / d₁`, `s = d₂ / b₂₁`, `r = b₂₃ / d₂`, `t = d₃ / b₃₁`, `u = b₃₂ / b₃₁`. A point `x 0 + a l + b m + c w` is in the
solid if it satisfies the ten inequalities `face a b c` of the faces.

In each of the four maps the target is the triangle of the corner `x 1`, the cap `M = x 6` and the point `x 0 + p m` of an edge at the hub.
The line of sight is the edge from the cap `5` to the corner `2`, or the edge from the cap `6` to the corner `1`. Along it the solid is to be
seen in the triangle of the cap, the hub and the corner `3`, and the hub and the corner `3` go to `M` and `x 0 + p m`, in either order.
`viewML` and `viewLM` say that the vertices which are seen outside of that triangle (with coordinates `α + β > 1`) still go into the solid;
there are three such vertices for each view. `longer U V h k` says that the map taking `h` to `U` and `k` to `V` makes every segment longer.
If one of the four maps has both properties, the solid is Rupert.

The hypotheses are satisfiable: take `d₁ = d₂ = d₃ = 7/6`, `p = q = r = 5/6`, `s = 2/3`, `t = 1/3`, `u = 1/2`, hub `0` and
`l, m, w = (6, 0, 0), (6, 4, 0), (2, -1, 4)`.

Why: This is `SolidsWithTriangleLargerThanViewRupert`, in the coordinates of the edges at the hub. -/
def TricappedTriangleLargerThanViewRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (p q r s t u d₁ d₂ d₃ : ℝ), (interior (convexHull ℝ (Set.range x))).Nonempty →
    IsCapWithNumbers x 1 2 3 5 d₁ (p * d₁) (q * d₁) → IsCapWithNumbers x 2 1 3 6 d₂ (d₂ / s) (r * d₂) →
    IsCapWithNumbers x 3 1 2 4 d₃ (d₃ / t) (u * d₃ / t) →
    0 < d₁ → 0 < d₂ → 0 < d₃ → 0 < s → 0 < t → 0 ≤ p → p ≤ 1 → 0 ≤ q → 0 ≤ r → t ≤ q → t ≤ r * u →
    let P := p + q - (1 - 1 / d₁); let D := 1 - s + s * r + s * (1 / d₂); let R := 1 + u - t + t * (1 / d₃)
    0 < P → 0 < D → 0 < R →
    let face : ℝ → ℝ → ℝ → Prop := fun a b c => 0 ≤ q * a + c ∧ 0 ≤ p * a + b ∧ 0 ≤ r * b + c ∧ 0 ≤ s * a + b ∧ 0 ≤ t * b + u * c ∧
      0 ≤ t * a + c ∧ (1 - 1 / d₁) * a + b + c ≤ 1 ∧ a + (1 - 1 / d₂) * b + c ≤ 1 ∧ a + b + (1 - 1 / d₃) * c ≤ 1 ∧ a + b + c ≤ 1
    let img : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ → ℝ → Prop := fun Y Z α β =>
      1 < α + β → face (1 - α - β + α * Y.1 + β * Z.1) (α * Y.2.1 + β * Z.2.1) (α * Y.2.2 + β * Z.2.2)
    let viewML := fun Y Z => img Y Z (1 / d₁) q ∧ img Y Z (1 - (1 - 1 / d₁ - s + s * r) / D) ((q + s * r) / D) ∧
      img Y Z (1 - (1 - 1 / d₁ + u - t) / R) ((q - t) / R)
    let viewLM := fun Y Z => img Y Z (1 - (-1 + (1 - 1 / d₂) * p + q) / P) ((r * p + q) / P) ∧ img Y Z (1 / d₂) r ∧
      img Y Z (1 - (1 + (1 - 1 / d₂) * u - t) / R) ((r * u - t) / R)
    let longer : ℝ³ → ℝ³ → ℝ³ → ℝ³ → Prop := fun U V h k =>
      ‖h‖ ^ 2 < ‖U‖ ^ 2 ∧ (⟪U, V⟫ - ⟪h, k⟫) ^ 2 < (‖U‖ ^ 2 - ‖h‖ ^ 2) * (‖V‖ ^ 2 - ‖k‖ ^ 2)
    let M : ℝ × ℝ × ℝ := (1 / D, -s / D, s * r / D); let m : ℝ × ℝ × ℝ := (0, p, 0)
    let U := x 6 - x 1; let V := x 0 + p • (x 2 - x 0) - x 1
    (viewML M m ∧ longer U V (x 0 - x 5) (x 3 - x 5)) ∨ (viewML m M ∧ longer V U (x 0 - x 5) (x 3 - x 5)) ∨
      (viewLM M m ∧ longer U V (x 0 - x 6) (x 3 - x 6)) ∨ (viewLM m M ∧ longer V U (x 0 - x 6) (x 3 - x 6)) →
    IsRupert (Finset.univ.image x)

end TriangleViews

section TricappedThreeCapRows

/-! ## Tetrahedra with three caps: a test of six ratios -/

/-- **A shape test for a tetrahedron with three caps, for all lengths and angles.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and
`6` on `013`, with the numbers of `IsCapWithNumbers`. Suppose `1 ≤ d₁`, `1 ≤ d₂`, `1 < d₃`, and `b₁₂ < d₁`, `b₁₃ < d₁`, `b₂₃ < d₂`. (For `d₁ ≤ 1 ≤ d₃` see
`TricappedSmallFirstLargeThirdLocally`.) Let `f` be
`1 - h = 1 - d₃ / b₃₂`, or, if `d₁ + d₃ - 1 < b₃₂`, the number `1 - (d₁ + d₃ - 1 - b₁₂) / (b₃₂ - b₁₂)` from the levels in the base plane. If
`Minimality.CapRows.Test` fails for `f` and the six ratios, the solid is locally Rupert.

For example, the numbers `d₁, b₁₂, b₁₃ = 41/40, 123/160, 1517/1600`, `d₂, b₂₁, b₂₃ = 41/40, 41/22, 533/800`, `d₃, b₃₁, b₃₂ = 21/20, 2, 7/4` qualify, with
the second `f`.

Why: If the solid is not locally Rupert, comparisons of heights in a few views are linear inequalities between scalar products of the edges at the hub. Two of
these scalar products are free; taking the best values of them gives the test. -/
def TricappedThatFailsRowsTestLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ f : ℝ),
    (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    1 ≤ d₁ → 1 ≤ d₂ → 1 < d₃ → b₁₂ < d₁ → b₁₃ < d₁ → b₂₃ < d₂ →
    f = 1 - d₃ / b₃₂ ∨ (d₁ + d₃ - 1 < b₃₂ ∧ f = 1 - (d₁ + d₃ - 1 - b₁₂) / (b₃₂ - b₁₂)) →
    ¬ Minimality.CapRows.Test f (d₂ / b₂₁) (b₁₂ / d₁) (b₁₃ / d₁) (b₂₃ / d₂) (d₃ / b₃₁) (d₃ / b₃₂) →
    IsLocallyRupert (Finset.univ.image x)

end TricappedThreeCapRows

section TricappedRowsAlongTheBase

/-- **Five rows along the base plane.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, as in `OuterFacesOfTricappedNoperts`. The vertex `0` is the *hub* and `123` is the *base*. The nine numbers of the caps are those of `IsCapWithNumbers`; `d₁`, `d₂`, `d₃` belong to the caps across from the corners `1`, `2`, `3`.
The conditions `1 ≤ d₁`, `1 ≤ d₂`, `1 < d₃`, `b₁₂ < d₁`, `b₁₃ < d₁`, `b₂₃ < d₂` say which case and which numbering of the corners we are in.

Only five quotients of these numbers occur: `p = b₁₂/d₁`, `q = b₁₃/d₁`, `s = d₂/b₂₁`, `t = d₃/b₃₁`, `h = d₃/b₃₂` (written below without division). Put `ν = s q - p (1 - s)`. Let `he` be `h`; if `d₁ + d₃ - 1 < b₃₂`, one may instead take the number `he` with `he (b₃₂ - b₁₂) = d₁ + d₃ - 1 - b₁₂`, which is usually much smaller. Suppose that `ν ≤ 0`, or that `ν A < B` for the two polynomials `A`, `B` below.
Then the solid is locally Rupert. (The condition is the sign of one rational function, written without division. At `ν A = B` the five inequalities below no longer contradict each other: they can all be equalities.) The condition involves only the numbers of the caps, so it holds for every linear image of the solid: the lengths and angles of the tetrahedron are arbitrary.

Why: Look in directions that lie in the plane of the base: `u(x) = -l + x m + (1 - x) w`, where `l`, `m`, `w` are the vectors from the hub to `1`, `2`, `3`. Turning the view along this line, we find for suitable `x` which vertex has to be higher than which other one (or else the solid is locally Rupert):
* two comparisons of a cap with a corner or the hub, where `x` is the value `s` or `p`,
* two at `x = 1 / (1 - h)`: the cap across from `1` is not lower than the hub, and the corner `1` is not lower than the hub either. If `d₁ + d₃ - 1 < b₃₂`, the corner is at the level of the hub already at `x = 1 / (1 - he)` or before (`TricappedWithCornerAtLevelOfHubLocally`),
* one for the view along the edge `23` of the base.
Each of these five is an inequality that is linear in the scalar products of `l`, `m`, `w`. With suitable nonnegative factors their sum is a negative multiple of `l·m - l·w` plus a multiple of `w·w - w·m` that is zero or negative, and both of these numbers are positive if the solid is not locally Rupert. So the five inequalities add up to a contradiction. -/
def TricappedWithRowsAlongBaseLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ p q s t h he : ℝ),
    (∀ f ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x f m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    1 ≤ d₁ → 1 ≤ d₂ → 1 < d₃ → b₁₂ < d₁ → b₁₃ < d₁ → b₂₃ < d₂ →
    d₁ * p = b₁₂ → d₁ * q = b₁₃ → b₂₁ * s = d₂ → b₃₁ * t = d₃ → b₃₂ * h = d₃ →
    he = h ∨ d₁ + d₃ - 1 < b₃₂ ∧ he * (b₃₂ - b₁₂) = d₁ + d₃ - 1 - b₁₂ →
    let ν := s * q - p * (1 - s)
    let A := t * (1 - he) * (p * (1 - p) - (p - s) * q) - s * t * (1 - he) * h * (1 - p) + s * (1 - he) * (1 - p) * (p + q) * h
      + s * he * ((1 - h) * t + (p + q) * h)
    let B := p * (p + q - 1) * (p - s) * (1 - s + h * s) * t * (1 - he)
    ν ≤ 0 ∨ ν * A < B → IsLocallyRupert (Finset.univ.image x)

end TricappedRowsAlongTheBase

section TricappedSweepAtTheLevelOfTwoCorners

/-- **A sweep with two corners of the base at the same level.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, as in `OuterFacesOfTricappedNoperts`. The vertex `0` is the *hub* and `123` is the *base*. The nine numbers of the caps are those of `IsCapWithNumbers`; `d₁`, `d₂`, `d₃` belong to the caps across from the corners `1`, `2`, `3`.
The conditions `1 ≤ d₁`, `1 ≤ d₂`, `1 < d₃`, `b₁₂ < d₁`, `b₁₃ < d₁`, `b₂₃ < d₂` say which case and which numbering of the corners we are in.

The numbers `p`, `q`, `r`, `s`, `t`, `k` are quotients of the nine numbers, written below without division. Let `E = p + q - 1` and `c = 1 - s + s r`. Suppose that `1 < b₃₁ E`, and that `b₂₁ E < 1` if `1 ≤ d₁ c`.
If `d₁ c < 1`, the second condition is replaced by the last inequality below, with `α = d₁ c`. (For `α = 1` this inequality says just `b₂₁ E < 1`.)
Then the solid is locally Rupert. The condition involves only the numbers of the caps, so it holds for every linear image of the solid: the lengths and angles of the tetrahedron are arbitrary.

Why: Turn the view such that the corners `2` and `3` of the base always have the same height `Y` over the hub. The turn begins in the plane of the base. Let `X` be the height of the corner `1` over these two corners.
* The cap `4` is higher than the two corners as long as `Y < b₃₁ X`, and the cap `6` is lower than the two corners as soon as `b₂₁ X < Y`.
* At the beginning we have `Y < b₃₁ X`, or else another view shows that the solid is locally Rupert. At the end we have `b₂₁ X < Y`, for a similar reason. (We stop when the outer face `235` is seen edge-on, or already before the face `016` can be seen edge-on. These are the cases `α = 1` and `α < 1`.) So there is a view in between with both inequalities.
* In this view the hub, then `6`, then the two corners, then `4` and `1` are at increasing heights. The outline is `0 6 3 2 4`, or `0 6 3 2 4 1` if the edge `01` is not hidden behind the cap `4`.
* If `1` is not on the outline, we turn a little more, such that `2` is higher than `3`. Then the heights go up once and down once around the outline.
* If `1` is on the outline, the level line of the corner `3` gives a small motion (`TricappedWithLevelOfCornerLocally`). -/
def TricappedSweepAtLevelOfTwoCornersLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ p q r s t k : ℝ),
    (∀ f ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x f m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    1 ≤ d₁ → 1 ≤ d₂ → 1 < d₃ → b₁₂ < d₁ → b₁₃ < d₁ → b₂₃ < d₂ →
    d₁ * p = b₁₂ → d₁ * q = b₁₃ → d₂ * r = b₂₃ → b₂₁ * s = d₂ → b₃₁ * t = d₃ → b₃₁ * k = b₃₂ →
    let E := p + q - 1
    let α := min 1 (d₁ * (1 - s + s * r))
    1 < b₃₁ * E → (1 - α) * (b₂₁ + d₁) * E < (α - b₂₁ * E) * (d₁ * (1 + k - t) - 1) → IsLocallyRupert (Finset.univ.image x)

/-- **A longer sweep with two corners of the base at the same level.** The solid and the nine numbers of the caps are those of
`TricappedSweepAtLevelOfTwoCornersLocally`: the *hub* is the vertex `0`, the *base* is `123`, and the caps `4`, `5`, `6` are on `012`, `023`,
`013`. Put `s = d₂ / b₂₁`, `h = d₃ / b₃₂`, `α = min (1 / d₁) (1 - (1 - h) s)` and `g = s / d₂`. Let `l`, `m`, `w` be the edges from the hub to the corners `1`,
`2`, `3`, and put `v = l - s m - (1 - s) w` and `e = m - w`. Suppose that

`(e·e) (v·v + (α - g) v·w - g α w·w) < (S + α β) (S - g β)`, where `S = -v·e`, `β = -w·e`.

Then the solid is locally Rupert. Apart from this inequality there is no condition on the lengths and angles of the tetrahedron.

Why: We turn through the views in which the corners `2` and `3` of the base have the same height, starting in the plane of the base. If the cap `6` is lower
than these two corners, and the cap `4` hides the edge `01`, then the view is unimodal after a small turn that lifts `2` over `3`. This holds whether the cap
`4` is higher or lower than the corner `2`: it only has to be higher than the hub. So the condition on the cap `4` is not needed here, and the sweep goes on to
the view given by `α`. In a solid which is not locally Rupert the cap `6` is not lower than the two corners in that view, and this is the opposite inequality.
-/
def TricappedLongerLevelSweepLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ s h : ℝ),
    (∀ f ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x f m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ → 1 ≤ d₁ → 1 ≤ d₂ → 1 < d₃ →
    b₁₂ < d₁ → b₁₃ < d₁ → b₂₃ < d₂ → b₂₁ * s = d₂ → b₃₂ * h = d₃ →
    let v := (x 1 - x 0) - s • (x 2 - x 0) - (1 - s) • (x 3 - x 0)
    let e := (x 2 - x 0) - (x 3 - x 0)
    let w := x 3 - x 0
    let α := min (1 / d₁) (1 - (1 - h) * s)
    let g := s / d₂
    ⟪e, e⟫ * (⟪v, v⟫ + (α - g) * ⟪v, w⟫ - g * α * ⟪w, w⟫) < (-⟪v, e⟫ + α * -⟪w, e⟫) * (-⟪v, e⟫ - g * -⟪w, e⟫) → IsLocallyRupert (univ.image x)

/-- **The longer sweep past the wall.** The solid, the numbers and the edges of `TricappedLongerLevelSweepLocally`. If `b₂₁ <
b₃₁`, that is `t / d₃ < s / d₂` with `t = d₃ / b₃₁` and `s = d₂ / b₂₁`, the same inequality shows that the solid is locally Rupert when `α = min (1 / d₁) (1 - s
+ s r)`, where `r = b₂₃ / d₂`.

Why: The same turn. Where a view of the first theorem is no longer available, a second outline takes over, and `b₂₁ < b₃₁` makes the two ranges overlap. -/
def TricappedWithLongerSweepPastWallLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ r s : ℝ),
    (∀ f ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x f m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ → 1 ≤ d₁ → 1 ≤ d₂ → 1 < d₃ →
    b₁₂ < d₁ → b₁₃ < d₁ → b₂₃ < d₂ → d₂ * r = b₂₃ → b₂₁ * s = d₂ → b₂₁ < b₃₁ →
    let v := (x 1 - x 0) - s • (x 2 - x 0) - (1 - s) • (x 3 - x 0)
    let e := (x 2 - x 0) - (x 3 - x 0)
    let w := x 3 - x 0
    let α := min (1 / d₁) (1 - s + s * r)
    let g := s / d₂
    ⟪e, e⟫ * (⟪v, v⟫ + (α - g) * ⟪v, w⟫ - g * α * ⟪w, w⟫) < (-⟪v, e⟫ + α * -⟪w, e⟫) * (-⟪v, e⟫ - g * -⟪w, e⟫) → IsLocallyRupert (univ.image x)

/-- **Two perpendicular chords in a tetrahedron with three caps.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`,
as in `OuterFacesOfTricappedNoperts`. The vertex `0` is the *hub* and `123` is the *base*. The nine numbers of the caps are those of `IsCapWithNumbers`. The
conditions `1 ≤ d₁`, `1 ≤ d₂`, `1 < d₃`, `b₁₂ < d₁`, `b₁₃ < d₁`, `b₂₃ < d₂` say which case and which numbering of the corners we are in.

The numbers `p`, `q`, `r`, `s`, `t`, `h` are quotients of the nine numbers. Suppose that `1 ≤ d₁ c` and `s c < R E`, and that the last inequality holds. Then
the solid is Rupert (the passage need not be a small motion). The condition involves only the numbers of the caps, so it holds for every linear image of the
solid: for all lengths and angles of the tetrahedron.

What it means for the solid: which passage is used depends on the lengths. If the edge from the hub to `3` is long compared with the edge `23`, so that the
solid is long and thin in this sense, there is a small motion. Otherwise there is a large one, built from two perpendicular chords.

Why: Suppose that the solid is not Rupert. The edge `23` and a segment from the hub to this edge are perpendicular chords. The shadow along the edge `23` is in
a box whose sides we know, so the two chords give a lower bound for the length of the edge from the hub to `3`, compared with `23`. Views that show that a solid
is locally Rupert give an upper bound. The last inequality says that the upper bound is below the lower bound. -/
def TricappedWithShortChordBoundsIsRupert : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ p q r s t h : ℝ),
    (∀ f ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x f m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ →
    1 ≤ d₁ → 1 ≤ d₂ → 1 < d₃ → b₁₂ < d₁ → b₁₃ < d₁ → b₂₃ < d₂ →
    d₁ * p = b₁₂ → d₁ * q = b₁₃ → d₂ * r = b₂₃ → b₂₁ * s = d₂ → b₃₁ * t = d₃ → b₃₂ * h = d₃ →
    let E := p + q - 1
    let c := 1 - s + s * r
    let D := E + 1 / d₁
    let J := (1 + c) / (c * (s + q - 1))
    let C := max (1 + E) ((E + c) / (c + s / d₂))
    let R := 1 / (1 - r) - s
    let Bmax := ((R + p) * (s + t - 1) + R * (p - s)) / (R * E - s * c)
    1 ≤ d₁ * c → s * c < R * E →
    (s + t - 1 + 2 * (p - s)) * d₁ + Bmax < (1 / d₁ - D * J * Bmax) / (4 * D * C ^ 2) →
    IsRupert (Finset.univ.image x)

/-- **A sweep through all bands with two corners of the base at the same level.** The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and
`6` on `013`, as in `OuterFacesOfTricappedNoperts`. The vertex `0` is the *hub* and `123` is the *base*. The nine numbers of the caps are those of
`IsCapWithNumbers`. The conditions `1 ≤ d₁`, `1 ≤ d₂`, `1 < d₃`, `b₁₂ < d₁`, `b₁₃ < d₁`, `b₂₃ < d₂` say which case and which numbering of the corners we are
in. Suppose that `b₂₁ < b₃₁`, and that `d₁ = 1` or `b₂₁ (b₁₂ + b₁₃ - d₁) < d₁`. Then the solid is locally Rupert. The condition involves only the numbers of the
caps, so there is no condition on the lengths and angles of the tetrahedron.

What the two alternatives mean: `d₁ = 1` says that the face `235` is parallel to the edge `01`. The second one says `(b₁₂ + b₁₃ - d₁) / d₁ < 1 / b₂₁`, where the
left side is the number of the cap `5` which bounds the height of `1` at the end of the turn.

Why: We turn through the views in which the corners `2` and `3` of the base have the same height `Y` over the hub, starting in the plane of the base and going
on until the face `235` is seen from the side. Let `X` be the height of `1` over these two corners. The ratio `X / Y` only goes down during the turn (by the
Cauchy-Schwarz inequality; the proof only needs that it changes continuously). The outline changes twice on the way, when a cap comes to or leaves it. Each
time `X / Y` is between `1 / b₃₁` and `1 / b₂₁`, one of these outlines shows that a small further turn gives a unimodal view. At the start `X / Y` is above both
numbers, so in a solid which is not locally Rupert it stays at least `1 / b₂₁`. At the end this is impossible: if `d₁ = 1` the turn has passed the second change
of the outline, after which `X / Y` is at most `1 / b₃₁`; and in the last view another outline gives `X / Y ≤ (b₁₂ + b₁₃ - d₁) / d₁`. -/
def TricappedWithHigherFirstChordLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ),
    (∀ f ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x f m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ → 1 ≤ d₁ → 1 ≤ d₂ → 1 < d₃ →
    b₁₂ < d₁ → b₁₃ < d₁ → b₂₃ < d₂ → b₂₁ < b₃₁ → d₁ = 1 ∨ b₂₁ * (b₁₂ + b₁₃ - d₁) < d₁ → IsLocallyRupert (univ.image x)

/-- **A certificate on the shape.** The solid and the nine numbers of the caps are those of `TricappedWithHigherFirstChordLocally`. The numbers `p`,
`q`, `r`, `s`, `t`, `h` are quotients of them, written below without division, and `E = p + q - 1`, `c = 1 - s + s r`, `α = min (1 / d₁) (1 - (1 - h) s)`. Let
`ρ` be any number with `0 ≤ ρ ≤ max (s / d₂) (t / d₃)`, let `w² ≤ 1 - s`, and put `m = (2 - s - 2 w) / (c s)`. Let `0 < κ ≤ 1`, where `κ ≤ λ - (1 - λ) m`
with `λ = 1 / (d₁ c)` if `1 / d₁ < c`. If `(1 / d₁ - α) (ρ κ + (ρ + 1 / d₁) m) < (ρ - E) κ / d₁`, then the solid is locally Rupert. The condition involves
only the numbers of the caps, so there is no condition on the lengths and angles of the tetrahedron.

Why: The turn of `TricappedWithHigherFirstChordLocally` can be made in two ways. In a solid which is not locally Rupert the two together give a lower
bound for `X / Y` along the whole turn, and at its end another view gives an upper bound. The inequality says that these bounds contradict each other. -/
def TricappedWithShapeCertificateLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ p q r s t h ρ w κ : ℝ),
    (∀ f ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x f m) →
    IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃ → IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃ → IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂ → 1 ≤ d₁ → 1 ≤ d₂ → 1 < d₃ →
    b₁₂ < d₁ → b₁₃ < d₁ → b₂₃ < d₂ →
    d₁ * p = b₁₂ → d₁ * q = b₁₃ → d₂ * r = b₂₃ → b₂₁ * s = d₂ → b₃₁ * t = d₃ → b₃₂ * h = d₃ →
    let E := p + q - 1
    let c := 1 - s + s * r
    let α := min (1 / d₁) (1 - (1 - h) * s)
    let m := (2 - s - 2 * w) / (c * s)
    0 ≤ ρ → ρ ≤ max (s / d₂) (t / d₃) → w ^ 2 ≤ 1 - s → 0 < κ → κ ≤ 1 → (1 / d₁ < c → κ ≤ 1 / d₁ / c - (1 - 1 / d₁ / c) * m) →
    (1 / d₁ - α) * (ρ * κ + (ρ + 1 / d₁) * m) < 1 / d₁ * (ρ - E) * κ → IsLocallyRupert (univ.image x)

end TricappedSweepAtTheLevelOfTwoCorners

end MinimalityExtra
