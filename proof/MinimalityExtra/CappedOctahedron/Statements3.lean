module

public import MinimalityExtra
public import MinimalityExtra.CappedOctahedron.Statements2

/-!
# Statements about octahedra with one capped face (type 34), part 3 of 5

Definitions of propositions (`def ... : Prop`) in the namespace and the style of `MinimalityExtra.lean`, which has the general
terms and the main results. The proofs are in other modules of `MinimalityExtra/`. Sections:

* The altitude at the tip, from the signs of a few normals
* The view perpendicular to a plane through vertices
* Tests for tips below a right-angled point
* Right angles at the tip, and exactly one coefficient that is not smaller than one
* A cap that is not beyond the middle corner
* Six vertices, and the common point of three planes
* Edge shadows in the coefficients of a solid
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

section AltitudeSigns

/-! ## The altitude at the tip, from the signs of a few normals -/

open scoped RealInnerProductSpace

/-- **A view along an altitude at the tip.** The solid has the type of the Septopert: an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`. The numbers `q i l` are the coordinates of `x 3`, `x 4`, `x 5` from the tip, in the basis of the three edges at the tip. Take an order `i`, `j`, `k` of the edges
at the tip. Suppose that the edge `k` is perpendicular to the edges `i` and `j`, and that the foot of the altitude `u` from the tip in the face with the edges `i` and `j` is inside the edge from `x i` to `x j`. Suppose that `q i i + q i j < 1`, so that `x (3 + i)` is on the same side as the tip of
the plane through `x i` and `x j` that is parallel to the edge `k`. Then the solid is locally Rupert, if the face with only `x j` of the triangle `x 0`, `x 1`, `x 2` is not hidden along `u`, and one of these conditions holds:
- The face with only `x k` is not hidden.
- The two faces from `x k` to `x (3 + i)` and to `x (3 + j)` over an edge of the triangle are hidden, and the face `x 3`, `x 4`, `x 5` is visible. Then `x k` is hidden.
- The first of these two faces is not hidden, and `1 < q j i + q j j`.

The coordinates may be larger than one, and no other lengths or angles are needed. For the SeptopertM7 with its right angles, `q i i + q i j = 15 / 14`, so the statement does not apply, as it must be.

Why: Along `u`, `x i` and `x j` have the same depth, `x (3 + i)` is lower, and `x k` and the tip are still lower. Turn the view a little such that `x i` is higher than `x j`. Then the outline goes down from `x i` to `x j`. If `x (3 + k)` is a corner, then it is not a valley: It is higher than `x i`, or else the
solid is locally Rupert by `PiercingPointsOfNotLocally`. So a second valley could only be at `x (3 + i)` or `x (3 + j)`. In each of the ten possible outlines the signs exclude this. In one of them, `x (3 + i)` is between `x (3 + j)` and `x (3 + k)`, and the face of these three points is hidden. Then `x k` is
on the visible side of its plane, but lower than `x (3 + i)`, so `x (3 + i)` is not the lowest of the three. -/
def AltitudeViewAtTheTipLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ (P : ℝ) (u : ℝ³), P = ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ → P < ‖![x 0, x 1, x 2] i - x 6‖ ^ 2 → P < ‖![x 0, x 1, x 2] j - x 6‖ ^ 2 →
      ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] k - x 6⟫ = 0 → ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] k - x 6⟫ = 0 →
      u = (‖![x 0, x 1, x 2] j - x 6‖ ^ 2 - P) • (![x 0, x 1, x 2] i - x 6) + (‖![x 0, x 1, x 2] i - x 6‖ ^ 2 - P) • (![x 0, x 1, x 2] j - x 6) → q i i + q i j < 1 →
      (∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m → 0 ≤ ⟪m, u⟫) →
      ((∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) m → 0 ≤ ⟪m, u⟫) ∨
        ((∀ m, IsOuterNormal x (![{1, 2, 3}, {0, 2, 4}, {0, 1, 5}] i) m → ⟪m, u⟫ < 0) ∧ (∀ m, IsOuterNormal x (![{1, 2, 3}, {0, 2, 4}, {0, 1, 5}] j) m → ⟪m, u⟫ < 0) ∧ ∀ m, IsOuterNormal x {3, 4, 5} m → 0 < ⟪m, u⟫) ∨
        (∀ m, IsOuterNormal x (![{1, 2, 3}, {0, 2, 4}, {0, 1, 5}] i) m → 0 ≤ ⟪m, u⟫) ∧ 1 < q j i + q j j) →
      IsLocallyRupert (Finset.univ.image x)

/-- **The altitudes at a right-angled tip, with three coordinates below one.** The solid is as in `AltitudesForCoordinatesBelowOne`, with right angles at the tip, but only three of the six coordinates have to be below one. Take an order `i`, `j`, `k` of the edges at the tip, and suppose `q i k < 1`, `q j k < 1` and
`q k j < 1`. Suppose that the outer normal of the face with only `x j` of the triangle `x 0`, `x 1`, `x 2` does not have a negative product with the altitude from the tip in the face with the edges `i` and `j`. If the solid is not locally Rupert, then `1 ≤ q i i + q i j` or `q j i + q j j ≤ 1`.
The SeptopertM7 satisfies all these conditions.

So `q j i` and `q k i` may be large. If `q j i ≥ 1`, then the second case is not possible. For example, if `q 1 0` is the only one of the six coordinates that is not below one, then `1 ≤ q 1 1 + q 1 0` is clear, and `1 ≤ q 0 0 + q 0 1` holds if the normal of `x 1`, `x 3`, `x 5` has the right sign.

Why: This is `AltitudeViewAtTheTipLocally`. The view through two piercing points shows that the face `x i`, `x k`, `x (3 + j)` is hidden. If the face `x j`, `x k`, `x (3 + i)` is hidden, too, then the face with only `x k` is visible, because `q i k` and `q j k` are below one. If not, then the last case of
that statement applies. -/
def AltitudeWithThreeCoordinatesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → q i k < 1 → q j k < 1 → q k j < 1 →
      (∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m → 0 ≤ W j * ⟪m, ![x 0, x 1, x 2] i - x 6⟫ + W i * ⟪m, ![x 0, x 1, x 2] j - x 6⟫) → 1 ≤ q i i + q i j ∨ q j i + q j j ≤ 1

end AltitudeSigns

section SameFacesBelowOne

/-! ## The view perpendicular to a plane through vertices -/

open scoped RealInnerProductSpace

/-- **The right-angled solid has the same faces, if the coordinates are below one.** The solid is as in `RightAngledTipExistsBelowOne`, and `O`, `t`, `r` are as there: The edges from `O` to `x 0`, `x 1`, `x 2` are perpendicular, and `t l` and `r i l` are the coordinates of the tip `x 6` and of
`x 3`, `x 4`, `x 5` in the basis of these edges. Suppose that no `t l` is negative. If the solid is not locally Rupert, then all `r i l` are positive, and `r i l < 1` for `i ≠ l`. If the tip is replaced by `O`, then the ten faces remain, and an outer normal of a face without the tip is still an outer normal.

For example, let the tip be `O` itself, or a point a little below it. The conditions can hold: `SameFaces.exampleLowerTip_conditions` is a solid near the SeptopertM18 with `t l = 1 / 1000`.

In `SolidWithRightAngledTipHasSameFaces` nine products of normals have to be positive, and here they can be negative. On the other hand, one of the `t l` can be negative there.

Why: Let `C l` be the piercing number of `x (3 + l)`, that is, `q l l` divided by `∑ m, q l m - 1`. The hard part is `t i < C i`: Then `O` is on the inner side of the face with `x (3 + i)` that is next to the tip. Let `j`, `k` be the other two indices, with `C k ≤ C j`. By
`PiercingNumberAndSideBelowOne` for `x (3 + j)`, the outer normal of the face that contains only `x j` has a positive product with the altitude from the tip in the face with the edges `i` and `j`. So `AltitudeBelowOneAtAnyMetric` applies. In the coordinates of `O` its conclusion
says that `r i k` is not larger than `∑ l, r i l - 1`. Since `r i j < 1`, this gives `0 < r i i`. The other faces follow, because `x 3`, `x 4`, `x 5` have positive coordinates. -/
def RightAngledSolidHasSameFacesBelowOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (O : ℝ³) (t : Fin 3 → ℝ) (q r : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) → ¬ IsLocallyRupert (Finset.univ.image x) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - O, ![x 0, x 1, x 2] j - O⟫ = 0) → x 6 - O = ∑ l, t l • (![x 0, x 1, x 2] l - O) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 →
    (∀ i, ![x 3, x 4, x 5] i - O = ∑ l, r i l • (![x 0, x 1, x 2] l - O)) →
    (∀ i, 1 < ∑ l, r i l ∧ t i < q i i / (∑ l, q i l - 1)) ∧ (∀ i l, 0 < r i l ∧ (i ≠ l → r i l < 1)) ∧
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal (Function.update x 6 O) s m) ∧
    ∀ s ∈ ({{1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x s m → IsOuterNormal (Function.update x 6 O) s m

end SameFacesBelowOne

section LowerTipTests

/-! ## Tests for tips below a right-angled point

The solid has the vertices `p 0`, `p 1`, `p 2` and `A l = ∑ m, q l m • p m`, and the tip `T = ∑ l, t l • p l`. The coefficients `q` are those of the comparison solid with the tip `0`. That solid has ten faces. -/

open scoped RealInnerProductSpace

/-- **The direction `p j - r • p k`, for all tips below right angles.** The edges `p 0`, `p 1`, `p 2` are perpendicular, with any lengths. The conditions are for the comparison solid with the tip `0`, except the last one: The new tip is not lower than `0` in the direction `u = p j - r • p k`. For this direction, `A j` has to be lower than `0`, the face
with `p i`, `A j`, `A k` is visible, and one of two things is true: The face with `p k`, `A i`, `A j` is visible, or the face `A 0`, `A 1`, `A 2` is visible and `A i` is also lower than `0`. The only bounds for the numbers are `q j i < 1` and `c j * (1 - r) < 1`. The second one is true if the piercing number `c j` is below `1`.

For example, let `p` be orthonormal, `q l l = 1 / 5` and `q l m = 7 / 10` for `l ≠ m`, `r = 3 / 10`, and `t l = 1 / 4`. Then `c l`, and the normals `b i l` for `i ≠ l`, are `1 / 3`.

Why: Look along `u - a • p i` with a small `a > 0`. Take the level line of `p i`. The outline goes from `p i` over the tip or `p j` to `p k`, and back over `A j`. Above the level line there are only `p j` and the tip. So the level line ends on the edge before `p k`. On the screen, `p i` is
on the outer side of the parallel to this edge through each of its two neighbors, because `q j i < 1` and `t i < 1`. So `LevelLineOfRimLocally` applies. The edge before `p k` starts at `p j` or at the tip. The second case only occurs for `t i ≤ 0`. -/
def EdgeDifferenceBelowRightAnglesLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j k : Fin 3) (r : ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → i ≠ j → j ≠ k → i ≠ k → 0 < r → r ≤ 1 → c j * (1 - r) < 1 → q j i < 1 →
    r * b i k < b i j → q j j * ‖p j‖ ^ 2 < r * (q j k * ‖p k‖ ^ 2) → (r < b k j ∨ r * H k < H j ∧ q i j * ‖p j‖ ^ 2 < r * (q i k * ‖p k‖ ^ 2)) → r * (t k * ‖p k‖ ^ 2) ≤ t j * ‖p j‖ ^ 2 →
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **The direction `p j - r • p k`, for tips next to the right-angled solid.** This is `EdgeDifferenceBelowRightAnglesLocally` without the condition that all `t l` are at least `0`. Instead, the sum is still below `1`, and the new tip is on the inner side of the seven faces of the comparison solid that do not contain the tip. These are the first four
conditions for `t`. Also `t j` is not negative, `t i < 1`, and `t k + r * t j < 1`. If no `t l` is negative and the sum is below `1`, then all of this is true.

For example, take the solid of `EdgeDifferenceBelowRightAnglesLocally` with `t i = -1 / 10`, `t j = 1 / 10` and `t k = 0`.

Why: The proof is the same. The new solid has the same ten faces. If `t i` is negative, then the outline can go directly from the tip to `p k`. The conditions for this edge are linear in `t i`, and a negative number only helps. -/
def EdgeDifferenceNextToRightAnglesLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j k : Fin 3) (r : ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → ∑ l, t l < 1 → (∀ l, 0 < (1 - ∑ m, t m) * c l + t l) → (∀ l, ∑ m, b l m * t m < 1) → ∑ m, H m * t m < 1 →
    i ≠ j → j ≠ k → i ≠ k → 0 < r → r ≤ 1 → t i < 1 → 0 ≤ t j → t k + r * t j < 1 → c j * (1 - r) < 1 → q j i < 1 →
    r * b i k < b i j → q j j * ‖p j‖ ^ 2 < r * (q j k * ‖p k‖ ^ 2) → (r < b k j ∨ r * H k < H j ∧ q i j * ‖p j‖ ^ 2 < r * (q i k * ‖p k‖ ^ 2)) → r * (t k * ‖p k‖ ^ 2) ≤ t j * ‖p j‖ ^ 2 →
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)

/-- **A view between three edge views, for all tips below right angles.** The view is `u = x • (p j - p k) + y • (A i - p k) + z • (A j - p k)`, and no weight is negative. The numbers `v l` are its coordinates. The face with `p i`, `A j`, `A k` and the face `A 0`, `A 1`, `A 2` are not hidden, but they can be edge-on. The face with `p j`, `A i`, `A k` is
visible, or `z = 0`. The points `p i`, `A j`, `A i` are in this order of heights. Then the solid is locally Rupert for every tip `∑ l, t l • p l` with `0 ≤ t l` and a sum smaller than `1`. The lengths of the perpendicular edges `p l` are arbitrary.

For example, let `p` be orthonormal, `q l l = 1 / 5` and `q l m = 9 / 10` for `l ≠ m`, `x = z = 0` and `y = 1`, and `t l = 1 / 4`. So the view is an edge view.

Why: Tilt the view a little toward `A j - p k`. The outline is `p i`, `p j`, `A i`, `A j`, and between `p i` and `p j` there can be the tip. The tip is lower than one of the two, because the angles are right and only `v k` is negative. So the view is unimodal. -/
def WeightedViewBelowRightAnglesLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j k : Fin 3) (x y z : ℝ) (v : Fin 3 → ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → i ≠ j → j ≠ k → i ≠ k → 0 ≤ x → 0 ≤ y → 0 ≤ z →
    let A := fun l => ∑ m, q l m • p m
    let u := ∑ l, v l • p l
    v i = y * q i i + z * q j i → v j = x + y * q i j + z * q j j → v k = y * q i k + z * q j k - (x + y + z) → v k < 0 →
    0 ≤ ∑ m, b i m * v m → 0 ≤ ∑ m, H m * v m → (z = 0 ∨ 0 < ∑ m, b j m * v m) → ⟪p i, u⟫ < ⟪A j, u⟫ → ⟪A j, u⟫ < ⟪A i, u⟫ → IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image A)

/-- **A view between three edge views, for all lengths and angles.** This is `WeightedViewBelowRightAnglesLocally` without right angles, and some `t l` can be negative. The new tip is on the inner side of the seven faces of the comparison solid that do not contain the tip. The last condition says that in this view the
tip is not on the outline, or that it is lower than `p i` or `p j`.

For example, take the solid of `WeightedViewBelowRightAnglesLocally` with `t i = -1 / 10`, `t j = 1 / 10` and `t k = 0`.

Why: The new solid has the same ten faces. The first number in the last condition is positive if the face with the tip, `p i` and `p j` is hidden. Otherwise the tip is between `p i` and `p j` on the outline, and the outline is unimodal. -/
def WeightedViewNextToTheTipLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H t : Fin 3 → ℝ) (i j k : Fin 3) (x y z : ℝ) (v : Fin 3 → ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    ∑ l, t l < 1 → (∀ l, 0 < (1 - ∑ m, t m) * c l + t l) → (∀ l, ∑ m, b l m * t m < 1) → ∑ m, H m * t m < 1 → i ≠ j → j ≠ k → i ≠ k → 0 ≤ x → 0 ≤ y → 0 ≤ z →
    let A := fun l => ∑ m, q l m • p m
    let u := ∑ l, v l • p l
    v i = y * q i i + z * q j i → v j = x + y * q i j + z * q j j → v k = y * q i k + z * q j k - (x + y + z) → v k < 0 →
    0 ≤ ∑ m, b i m * v m → 0 ≤ ∑ m, H m * v m → (z = 0 ∨ 0 < ∑ m, b j m * v m) → ⟪p i, u⟫ < ⟪A j, u⟫ → ⟪A j, u⟫ < ⟪A i, u⟫ →
    (0 < (1 - ∑ m, t m) * v k + (∑ m, v m) * t k ∨ ⟪∑ l, t l • p l, u⟫ < ⟪p i, u⟫ ∨ ⟪∑ l, t l • p l, u⟫ < ⟪p j, u⟫) → IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image A)

/-- **A cyclic second triangle with a coefficient of at least one, for all tips below right angles.** This is `RightAngledTipAndCyclicTriangleLocally` for every tip `∑ l, t l • p l` with `0 ≤ t l` and a sum smaller than `1`. The lengths of the perpendicular edges `p l` are arbitrary. At the new tip the coefficients are not cyclic.

For example, let `d = 1 / 2`, `a = b = 1` and `t l = 1 / 4`.

Why: Let `a ≤ b`. There are four cases, as in the proof for the tip `0`. If `a + b < 1 + 2 * d`, then the sum of the piercing numbers is larger than `1` at the new tip too. If `2 * a < b + d`, look along `p 2 - p 1` for a cyclic order of the indices in which `p 2` is not shorter than `p 1`. The outline is the tip, `p 0`, `A 1`, `A 0`, `p 2`, and the view is unimodal.
In general there is a view with a quadrilateral as outline. The differences of heights do not depend on the tip, so their sum over the three cyclic orders is a multiple of the sum of the squared lengths, and the factor is negative. If both inequalities are equalities, then the piercing numbers have the sum `1`, and `PiercingSumOneGivesEqualHeights` shows
that the three lengths are equal. If the `t l` are equal, use `TipAndCyclicTriangleLocally`. Otherwise look along `p 2 - p 1` with `t 2 < t 1`. -/
def CyclicTriangleBelowRightAnglesLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (d a b : ℝ) (t : Fin 3 → ℝ), LinearIndependent ℝ p → (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → (∀ l, 0 ≤ t l) → ∑ l, t l < 1 → 0 < d → d < a → d < b → (1 ≤ a ∨ 1 ≤ b) →
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, (![![d, a, b], ![b, d, a], ![a, b, d]] : Fin 3 → Fin 3 → ℝ) l m • p m)

/-- **The altitude in a face at the tip, if the base has a right or obtuse angle.** The solid is `tipAndTwoTriangles p q`. The angles at the tip `0` between `p i` and the two other edges are at least 90 degrees, and so is the angle of the triangle `p 0`, `p 1`, `p 2` at `p i`. The point `u = (1 - a) • p i + a • p j` is the foot of the altitude from the tip in the
face `0`, `p i`, `p j`. The three faces with only one of the `p l` are visible in the direction `u`. If also `q j i < 1`, and `A i` is higher than `p k`, then the solid is locally Rupert.

For example, let `p i = (1, 0, 0)`, `p j = (0, 1, 0)`, `p k = (0, -1, 1)`, `q l l = 1 / 5` and `q l m = 7 / 10` for `l ≠ m`. Then `a = 1 / 2`.

In `BaseOfSolidThatIsNotLocallyRupertIsAcute` nine products of normals are positive. Here only three numbers have to be positive.

Why: Look along `u` with a small tilt. If the sum of the piercing numbers is larger than `1`, use `ThreeStripsAtTheTipLocally`. Otherwise the outline is `p i`, `p j`, `A i`, `p k` without or with `A j`, or `p i`, `p j`, `p k`, `A j`. The points `p i` and `p j` have the same height, and `p k` is lower than `A i`. If `A j` is on the outline, then its piercing number is at most
`a`. The angles and `q j i < 1` then show that `A j` is lower than `p i`. So the view is unimodal. -/
def AltitudeWithObtuseBaseLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3) (a : ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → i ≠ j → j ≠ k → i ≠ k →
    ⟪p i, p j⟫ ≤ 0 → ⟪p i, p k⟫ ≤ 0 → ⟪p j - p i, p k - p i⟫ ≤ 0 → a * ‖p i - p j‖ ^ 2 = ⟪p i, p i - p j⟫ →
    0 < (1 - a) + a * b i j → 0 < (1 - a) * b j i + a → 0 < (1 - a) * b k i + a * b k j → q j i < 1 →
    ⟪p k, (1 - a) • p i + a • p j⟫ < ⟪∑ m, q i m • p m, (1 - a) • p i + a • p j⟫ → IsLocallyRupert (tipAndTwoTriangles p q)

end LowerTipTests

section KiteShadow

open scoped RealInnerProductSpace

/-- **A shadow with a mirror line, and pairs of corners at different depths.** Look at the solid `V` along `u`. The vectors `e` and `n` are the other two directions of a right-angled frame. Their lengths can be anything. On the screen, `K` and `N` are on a line
parallel to `e`, and this line is the mirror line of the shadow. (Only the shadow has a mirror line. The solid does not have to be symmetric.) Suppose that every other point `p` of `V` is of one of the following two kinds:
* `p` is strictly inside the shadow.
* `p` has a partner `q`, which is its mirror image on the screen. The height of the two is strictly between `K` and `N`. In each pair the point on the side of `n` has the larger product with `u`.

Then the solid is Rupert. There can be any number of pairs. If all pairs have the opposite order of depths, use `-n` for `n`.

Why: The mirror image of the shadow is also a shadow of the solid, seen from the back. So start with two copies that have the same shadow, where the inner picture is the mirror image of the outer one. Turn both copies about the axis `e`, by the same small angle.
On the screen the points move sideways, and the speed is the depth. The inner picture of `p` was at the outer picture of its partner `q`. Now it is next to `q` on the horizontal line through `q`, and because the depths are different, it has moved
toward the inside if the direction of the turn is right. This works for all pairs at the same time.
Only `K` and `N` are still at the same places in both pictures. Tilt the inner copy such that `N` goes down on the screen and `K` stays where it is. In one of the two directions this is possible, also if `KN` is parallel to the screen, because then `N` goes down in both directions. At last, move the inner copy up
by a much smaller distance, so that `K` is inside too.

This passage is not close to the trivial one, so the theorem does not say that the solid is locally Rupert. A view in a mirror plane of a symmetric solid does not satisfy the conditions, because there the two points of a pair have the same depth. -/
def ShadowWithAMirrorLineIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (K N u e n : ℝ³), K ∈ V → N ∈ V → n ≠ 0 → ⟪e, u⟫ = 0 → ⟪n, u⟫ = 0 → ⟪n, e⟫ = 0 → ⟪n, N - K⟫ = 0 →
    (∃ p ∈ V, p ≠ K ∧ p ≠ N) →
    (∀ p ∈ V, p ≠ K → p ≠ N → (∃ t : ℝ, p + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) ∨
      ∃ q ∈ V, ⟪n, (p - K) + (q - K)⟫ = 0 ∧ ⟪e, p - q⟫ = 0 ∧ ⟪e, K⟫ < ⟪e, p⟫ ∧ ⟪e, p⟫ < ⟪e, N⟫ ∧ 0 < ⟪n, p - q⟫ * ⟪u, p - q⟫) →
    IsRupert V

/-- **A solid with a kite as its shadow.** The shadow of the solid along `u` is a quadrilateral with the corners `K`, `L`, `N`, `M`, and all other points are strictly inside. It is a kite with the axis `KN`:
* On the screen, `LM` is perpendicular to `KN`.
* On the screen, the midpoint of `LM` is on the line `KN`.

If `L` and `M` have different depths, then the solid is Rupert. The number of points is arbitrary, and there is no condition on the depths of `K`, `N` and the points inside.

Why: This is `ShadowWithAMirrorLineIsRupert` with one pair. The midpoint of `LM` is strictly between `K` and `N` on the screen, because the quadrilateral is convex.

An example is given by `K = (0, 0, -3)`, `L = (-6, 7, 2)`, `N = (0, 11, -3)`, `M = (6, 7, 3)`, and the points `(5, 7, -3)`, `(-5, 7, -3)`, `(0, 1, 3)`, with `u = (0, 0, 1)`.

If the solid has a mirror plane that contains `u`, and `L` and `M` are mirror images of each other, then their depths are equal, and the theorem says nothing. -/
def KiteShadowIsRupert : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (u : ℝ³) (K L N M : Fin n), Function.Injective ![K, L, N, M] → HasOutline x u ![K, L, N, M] →
    ⟪x L - x M, x N - x K⟫ * ⟪u, u⟫ = ⟪x L - x M, u⟫ * ⟪x N - x K, u⟫ →
    det3 ((x L - x K) + (x M - x K)) (x N - x K) u = 0 →
    ⟪u, x L⟫ ≠ ⟪u, x M⟫ → IsRupert (Finset.univ.image x)

/-- **A shadow that is a parallelogram, with a condition in numbers.** The shadow of the solid along `u` is a parallelogram with the diagonals `xy` and `zw`, and all other points are strictly inside. (The first hypothesis says that the diagonals have the same midpoint on the screen. The
determinant says that the parallelogram is not flat.) Let `P = x - y` and `Q = z - w` be the diagonals, let `d` and `e` be the differences of depth of their ends, and let `H = e • P - d • Q`. This vector is parallel to the screen. If one of the four numbers in the list is positive and
one is negative, then the solid is Rupert.

This is close to `ParallelogramShadowIsRupert`, which has the same passage and describes the exception with a double normal. Here the condition is a list of numbers, and the four corners can be in one plane. Then `u` is any direction that is not in this plane.

If `d = 0` and `e` is not zero, the condition says that `|⟪P, Q⟫|` is larger than `⟪P, P⟫`. If `d` and `e` are both zero, all four numbers are zero, and the theorem says nothing.

Why: Turn a copy by a half-turn about the line in the direction `u` through the middle of the shadow. The two shadows are equal, and the ends of each diagonal are exchanged. Now turn the copy a little more about this line, and tilt the view. The tilt moves each corner by an amount proportional to the
difference of depth `d` or `e`, and its direction can be chosen. If the four numbers have both signs, then this can be done such that all four corners move inside.

An example is given by `x, y = (±4, 0, 0)`, `z, w = ±(6, 4, 1)`, and the points `(2, 1, 5)`, `(1, 1, -5)`, `(3, 2, -6)`, with `u = (0, 0, 1)`. -/
def ParallelogramShadowWithTwoSignsIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (x y z w u : ℝ³) (c : ℝ), x ∈ V → y ∈ V → z ∈ V → w ∈ V → x + y - (z + w) = c • u → det3 (x - y) (z - w) u ≠ 0 →
    (∀ v ∈ V, v ≠ x → v ≠ y → v ≠ z → v ≠ w → ∃ t : ℝ, v + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) →
    let P := x - y
    let Q := z - w
    let d := ⟪u, P⟫
    let e := ⟪u, Q⟫
    let H := e • P - d • Q
    let f : Fin 4 → ℝ := ![e * ⟪H, Q - P⟫, -(e * ⟪H, P + Q⟫), d * ⟪H, Q - P⟫, d * ⟪H, P + Q⟫]
    (∃ i, 0 < f i) → (∃ i, f i < 0) → IsRupert V

end KiteShadow

section TrapezoidShadow

open scoped RealInnerProductSpace

/-- **A solid with an isosceles trapezoid as its shadow.** The shadow of the solid along `u` is a quadrilateral with the corners `A`, `B`, `C`, `D`, and all other points are strictly inside. It is an isosceles trapezoid with the bases `AB` and `CD`:
* On the screen, `AB` and `CD` are parallel.
* On the screen, the line through the midpoints of the bases is perpendicular to `AB`.

Suppose that `AB` is longer than `CD` on the screen, that `A` and `B` have different depths, and that the midpoints of `AB` and `CD` have different depths. Then the solid is Rupert. The number of points is arbitrary. It does not matter which of `C` and `D` is deeper.

Why: The mirror image of the shadow is also a shadow of the solid, seen from the back. So start with two copies that have the same shadow, where the inner picture is the mirror image of the outer one, and turn them a little. There are two kinds of turns.
* Tilt the copies in opposite directions about an axis parallel to the bases. On the screen, each corner of the inner copy moves up or down relative to the outer one. The speed is the sum of the depths of the two ends of its base, so it is the same for both ends. The sums are different for the two bases. So together with a shift,
the long base can move up and the short base can move down (if the short base is on top).
* Turn both copies about the mirror line. Now the two ends of a base move horizontally, in opposite directions. With the right direction of the turn, both ends of the long base move toward the inside.

At the short base the angles are obtuse, so a corner that moves down moves to the inside, also if it moves a little to the side at the same time. At the long base the angles are acute. There the corners must move to the inside, and up by a much smaller amount. This can be done with a slow turn of the second kind. For a rectangle the
argument fails, because a corner that moves down along the side does not move to the inside.

This passage is not close to the trivial one, so the theorem does not say that the solid is locally Rupert. An example is given by `A = (-6, 0, -1)`, `B = (6, 0, 1)`, `C = (3, 6, 0)`, `D = (-3, 6, 2)`, and the points `(0, 1, 5)`, `(1, 3, -5)`, `(-1, 4, 5)`, with `u = (0, 0, 1)`. -/
def TrapezoidShadowIsRupert : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (u : ℝ³) (A B C D : Fin n), Function.Injective ![A, B, C, D] → HasOutline x u ![A, B, C, D] →
    let P := x B - x A
    let Q := x C - x D
    let W := x A + x B - (x C + x D)
    det3 P Q u = 0 → ⟪P, W⟫ * ⟪u, u⟫ = ⟪P, u⟫ * ⟪W, u⟫ →
    ⟪Q, Q⟫ * ⟪u, u⟫ - ⟪Q, u⟫ ^ 2 < ⟪P, P⟫ * ⟪u, u⟫ - ⟪P, u⟫ ^ 2 →
    ⟪u, x A⟫ ≠ ⟪u, x B⟫ → ⟪u, W⟫ ≠ 0 → IsRupert (Finset.univ.image x)

/-- **Four vertices with a trapezoid as their shadow.** This is `TrapezoidShadowIsRupert` with a formula for the view. Let `A`, `B`, `C`, `D` be four vertices such that `AB` and `CD` are not parallel. Let `N` be perpendicular to `AB` and `CD`. There is only one direction in which the shadow of the four points can be an isosceles trapezoid with the bases
`AB` and `CD`: The vector `W` from the midpoint of `CD` to the midpoint of `AB` (times 2), projected to the plane perpendicular to `N`. The vector `u` is this projection, times `⟪N, N⟫`.

Suppose that in this view the outline is `ABCD`, that `AB` is longer than `CD`, and that `A` and `B` have different depths. Then the solid is Rupert.

Why: In this view `AB` and `CD` are parallel, because `u` is in the plane of their directions. The rest of `W` is parallel to `N`, so the line through the midpoints is perpendicular to the bases. The difference of depth of the midpoints is the length of the projection, and it is not zero.

If `AB` and `CD` are parallel, then `N = 0` and `u = 0`, and the theorem says nothing. In this case there can be many views with an isosceles trapezoid.

The example of `TrapezoidShadowIsRupert` is also an example here, and the formula gives `u = (0, 0, -2592)`. -/
def FourVerticesWithATrapezoidShadowIsRupert : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ³) (A B C D : Fin n), Function.Injective ![A, B, C, D] →
    let P := x B - x A
    let Q := x C - x D
    let W := x A + x B - (x C + x D)
    let N := cross P Q
    let u := ⟪N, N⟫ • W - ⟪N, W⟫ • N
    HasOutline x u ![A, B, C, D] →
    ⟪Q, Q⟫ * ⟪u, u⟫ - ⟪Q, u⟫ ^ 2 < ⟪P, P⟫ * ⟪u, u⟫ - ⟪P, u⟫ ^ 2 →
    ⟪u, x A⟫ ≠ ⟪u, x B⟫ → IsRupert (Finset.univ.image x)

/-- **A shadow with a mirror line that has a corner or a side at each end.** This contains `ShadowWithAMirrorLineIsRupert`. Look at the solid `V` along `u`. The vectors `e` and `n` are the other two directions of a right-angled frame, and the shadow has a mirror line parallel to `e`. At the lower end of the shadow there is a side `KK'` perpendicular to the mirror line,
or only one corner `K = K'`. At the upper end there is a side `NN'`, or only one corner `N = N'`. Every other point `p` of `V` is strictly inside the shadow, or it has a partner `q`, which is its mirror image on the screen, and the height of the two is strictly between `K` and `N`.

Suppose that in each pair the point on the side of `n` has the larger product with `u`. This includes the pairs `K`, `K'` and `N`, `N'`, if they are not single points. Also suppose that the midpoints of `KK'` and `NN'` have different depths. (This is not needed if both ends are single points.) Then the solid is Rupert.
There can be any number of pairs. If all pairs have the opposite order of depths, use `-n` for `n`.

Why: If both ends are single points, this is `ShadowWithAMirrorLineIsRupert`. If not, use the two turns in `TrapezoidShadowIsRupert`. Here the turn about the mirror line is the fast one, and it moves all pairs horizontally to the inside. The tilt is much slower. It moves the lower end up and the upper end down.

`TrapezoidShadowIsRupert` is not a special case, because there the order of depths at the short base is arbitrary. (With more pairs this would not work: The tilt must be the fast turn then, and it can move the other pairs in a wrong direction.)

An example is given by `K, K' = (3, 0, 1), (-3, 0, 0)`, the pair `(5, 4, 1)`, `(-5, 4, 0)`, `N = N' = (0, 9, 0)`, and the points `(0, 3, 6)`, `(0, 4, -6)`, with `u = (0, 0, 1)`. The shadow is a pentagon. -/
def ShadowWithAMirrorLineAndEndsIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (K K' N N' u e n : ℝ³), K ∈ V → K' ∈ V → N ∈ V → N' ∈ V → n ≠ 0 → ⟪e, u⟫ = 0 → ⟪n, u⟫ = 0 → ⟪n, e⟫ = 0 →
    ⟪n, (N + N') - (K + K')⟫ = 0 → ⟪e, K - K'⟫ = 0 → ⟪e, N - N'⟫ = 0 → ⟪e, K⟫ < ⟪e, N⟫ →
    (∃ p ∈ V, p ≠ K ∧ p ≠ N) →
    (K = K' ∨ 0 < ⟪n, K - K'⟫ * ⟪u, K - K'⟫) → (N = N' ∨ 0 < ⟪n, N - N'⟫ * ⟪u, N - N'⟫) →
    (⟪u, K + K'⟫ ≠ ⟪u, N + N'⟫ ∨ (K = K' ∧ N = N')) →
    (∀ p ∈ V, p ≠ K → p ≠ K' → p ≠ N → p ≠ N' → (∃ t : ℝ, p + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) ∨
      ∃ q ∈ V, ⟪n, (p + q) - (K + K')⟫ = 0 ∧ ⟪e, p - q⟫ = 0 ∧ ⟪e, K⟫ < ⟪e, p⟫ ∧ ⟪e, p⟫ < ⟪e, N⟫ ∧ 0 < ⟪n, p - q⟫ * ⟪u, p - q⟫) →
    IsRupert V

end TrapezoidShadow

section PentagonNextToACopy

open scoped RealInnerProductSpace

/-- **A passage with three contacts: two on a side and one at a corner.** The vectors `X`, `Y` give a picture `P` of the points `x` on a screen, and `X'`, `Y'` give another picture `Q`, which can also be moved. The two pairs of vectors have the same products. So both pictures are shadows of the
solid, up to one linear map of the screen. This is the case, for example, if one of the pictures is made from a mirror image of the solid. `D A B C` is positive if `C` is on the left of the line from `A` to `B`. Suppose that:
* The points `P (r 0)`, `P (r 1)`, ... are the corners of a strictly convex polygon, and its first side is horizontal. (For any other side, take other combinations of `X`, `Y` and of `X'`, `Y'`.)
* `Q a` and `Q b` are strictly inside the first side. `Q c` is at the corner `P (r m)`, which is not an end of this side. All other points of `Q` are strictly inside the polygon.
* In one of the two copies, the plane of the three contacts is not vertical: It is not parallel to `Y`, or not parallel to `Y'`. (For the outer copy, this is the plane through the first side and the corner `r m`.)

Then the solid is Rupert. The number of points and the number of corners are arbitrary. Nothing is assumed about the points of `P` that are not corners, and the depths of the points are only used in the last condition.

Why: Suppose that the plane is not vertical in the outer copy. Turn this copy a little about its first side. In the right direction, this moves the corner `r m` up on the screen, and the side stays where it is. Now move the inner picture up by half of this distance. Then `a` and `b` are above the side, and `c` is below its corner.
The horizontal position of the inner picture is still free. The first side is below the corner, so there is a direction from the corner to the inside that goes down, and `c` can move in this direction. For the inner copy, turn it about the line through `a` and `b`, in the same way.

The condition on the planes says that such a turn exists. If both planes are vertical, then a turn about the side does not change the height of the corner, to first order.

The passage does not have to be close to the trivial one. In `CopyWithContactsOnTheScreenIsRupert` there are three contacts, too, but there the condition on the depths is that each contact can move in any direction. Here it is enough that two of them move up and one moves down. -/
def ContactsOnASideAndAtACornerIsRupert : Prop :=
  ∀ (n k : ℕ) (x : Fin n → ℝ³) (X Y X' Y' : ℝ³) (g h : ℝ) (r : Fin (k + 3) → Fin n) (m : Fin (k + 3)) (a b c : Fin n), ⟪X, X⟫ = ⟪X', X'⟫ → ⟪X, Y⟫ = ⟪X', Y'⟫ → ⟪Y, Y⟫ = ⟪Y', Y'⟫ →
    let P : Fin n → Fin 2 → ℝ := fun i => ![⟪X, x i⟫, ⟪Y, x i⟫]
    let Q : Fin n → Fin 2 → ℝ := fun i => ![⟪X', x i⟫ + g, ⟪Y', x i⟫ + h]
    let D : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun A B C => (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)
    (∀ i j, j ≠ i → j ≠ i + 1 → 0 < D (P (r i)) (P (r (i + 1))) (P (r j))) → P (r 1) 1 = P (r 0) 1 →
    (Q a 1 = P (r 0) 1 ∧ P (r 0) 0 < Q a 0 ∧ Q a 0 < P (r 1) 0) → (Q b 1 = P (r 0) 1 ∧ P (r 0) 0 < Q b 0 ∧ Q b 0 < P (r 1) 0) → m ≠ 0 → m ≠ 1 → Q c = P (r m) →
    (∀ i, i ≠ a → i ≠ b → i ≠ c → ∀ j, 0 < D (P (r j)) (P (r (j + 1))) (Q i)) →
    (det3 (x (r 1) - x (r 0)) (x (r m) - x (r 0)) Y ≠ 0 ∨ det3 (x b - x a) (x c - x a) Y' ≠ 0) → IsRupert (Finset.univ.image x)

/-- **A right-angled tip, and a pentagon next to a copy with other axes.** The solid is `tipAndTwoTriangles a q`: the tip `0`, the vertices `a l` on three perpendicular axes, with the lengths `L l`, and `∑ m, q l m • a m`. No faces are assumed. The seven vertices have the numbers `0`, `1`, `2` (for `a`), `3`, `4`, `5`, and `6` for the tip,
and `c i` are the coordinates of the vertex `i`.

Take two copies. The outer copy has its axes in the order `u`, `v`, `w`, and the inner copy in the order `u'`, `v'`, `w'`. If this is the exchange of two axes, then the inner copy is a mirror image. Any of the three exchanges is possible, and also a cyclic order. The four numbers `p`, `r`, `κ`, `t` describe the pictures: `p`, `r` is the view, `t` is the
position in a slide, and `κ` is given by the lengths: `κ * r * (L v' + L v) = L v' - L v`. If the lengths of the axes `v` and `v'` are equal, then `κ = 0` and `r ≠ 0`. The outer picture `O` uses `κ`, `t`, and the inner picture `I` uses `-κ`, `-t`. In both pictures, the tip and the first axis are on the horizontal line with the height `0`, and
the ends of the axes `v` and `v'` are at the same point. The vertices `d`, `e` are any two vertices. Suppose that:
* On the horizontal line, the inner tip and the end of `u'` are strictly between the outer tip and the end of `u`.
* The outer picture has the strictly convex pentagon `6`, `u`, `d`, `e`, `v`.
* The four other points of the inner picture are strictly inside the pentagon.

Then the solid is Rupert. If the numbers `q`, `L`, `p`, `r`, `t` are rational, then `κ` is rational, too, and this is a finite test with rational numbers, for all exchanges and all lengths. All heights are independent of `t`, and all abscissas are affine in `t`. So each condition has the form `0 < α + β * t`, and for a given view, the good
numbers `t` are an interval with rational ends.

Why: The rows of the two screens are `(1, 0, p)` and `(0, 1, r)`, plus or minus `(p * t, r * t + p * κ, -t)` and `(0, r * κ, -κ)`. The products of the rows are equal for both signs. So the pictures are shadows of the two copies, up to one linear map. There are three contacts, and `ContactsOnASideAndAtACornerIsRupert` describes the small
motion that removes them. The second rows are `(0, 1 ± r * κ, r ∓ κ)`. The plane of the contacts is the plane of the first two axes. So the condition on the planes says that one of the numbers `r - κ` and `r + κ` is not zero.

For the outline that is used most, `d` is the vertex `3 + v` and `e` is the vertex `3 + u`. -/
def RightAngledTipWithAPentagonIsRupert : Prop :=
  ∀ (a : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (L : Fin 3 → ℝ), (∀ l m, l ≠ m → ⟪a l, a m⟫ = 0) → (∀ l, L l = ‖a l‖) → (∀ l, L l ≠ 0) →
    ∀ u v w u' v' w' : Fin 3, u ≠ v → v ≠ w → u ≠ w → u' ≠ v' → v' ≠ w' → u' ≠ w' → ∀ (d e : Fin 7) (p r κ t : ℝ), (r ≠ 0 ∨ κ ≠ 0) → κ * r * (L v' + L v) = L v' - L v →
    let B : Fin 3 → Fin 7 := ![0, 1, 2]
    let c : Fin 7 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], q 0, q 1, q 2, ![0, 0, 0]]
    let O : Fin 7 → Fin 2 → ℝ := fun i => ![(1 + p * t) * (c i u * L u) + (r * t + p * κ) * ((c i v - 1) * L v) + (p - t) * (c i w * L w), (1 + r * κ) * (c i v * L v) + (r - κ) * (c i w * L w)]
    let I : Fin 7 → Fin 2 → ℝ := fun i => ![(1 - p * t) * (c i u' * L u') - (r * t + p * κ) * ((c i v' - 1) * L v') + (p + t) * (c i w' * L w'), (1 - r * κ) * (c i v' * L v') + (r + κ) * (c i w' * L w')]
    let D : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun A B C => (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)
    (O 6 0 < I 6 0 ∧ I 6 0 < O (B u) 0) → (O 6 0 < I (B u') 0 ∧ I (B u') 0 < O (B u) 0) →
    (0 < D (O (B u)) (O d) (O 6) ∧ 0 < D (O (B u)) (O d) (O (B v))) → (0 < D (O d) (O e) (O 6) ∧ 0 < D (O d) (O e) (O (B u)) ∧ 0 < D (O d) (O e) (O (B v))) →
    (0 < D (O e) (O (B v)) (O 6) ∧ 0 < D (O e) (O (B v)) (O (B u))) →
    (∀ i, i ≠ 6 → i ≠ B u' → i ≠ B v' → 0 < D (O 6) (O (B u)) (I i) ∧ 0 < D (O (B u)) (O d) (I i) ∧ 0 < D (O d) (O e) (I i) ∧ 0 < D (O e) (O (B v)) (I i) ∧ 0 < D (O (B v)) (O 6) (I i)) →
    IsRupert (tipAndTwoTriangles a q)

end PentagonNextToACopy

section PiercingSumLarge

open scoped RealInnerProductSpace

/-- **A lower bound for the sum of the piercing numbers at a right-angled tip.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces and right angles at the tip. The outer normals of the three faces that have one vertex next to the tip have positive products
with the edges at the tip. The numbers `q i j` are the coordinates of `x 3`, `x 4`, `x 5` from the tip, in the basis of these edges. The line from the tip to `x (3 + i)` pierces the plane of `x 0`, `x 1`, `x 2`, and `c i` is the coefficient of `x i` at this point. If the solid is not locally Rupert,
then the sum of the three numbers `c i` is larger than `3 / 4`. The lengths of the edges are arbitrary. For the SeptopertM7 with right angles (`q i i = 2 / 7`, `q i j = 11 / 14`, equal lengths) the sum is `1`.

Why: Suppose that the sum is at most `3 / 4`. First, it is larger than `2 / 5`, because otherwise a test of `SixTestsForRightAnglesAtTheTip` succeeds with `r = 11 / 20`. Second, the conclusion of `ViewFromTipTriangleOfNotLocally` is true for all six orders: Its last condition is the sign
of a product. For two orders that exchange `i` and `j`, the sum of these products is the squared distance of `x (3 + i)` and `x (3 + j)`, so one of them is positive, and if one is not positive, then the inequalities for the remaining orders contradict each other. Third, take the order `i`, `j`, `k` for which
`c i - (1 - q i j) / R i` is smallest. Then the test of `SixTestsForRightAnglesAtTheTip` succeeds with `r = 4 / 5`. The systems of inequalities in the second and the third step are linear in the three squared lengths. They are refuted with explicit multipliers on 43 and on 56 boxes. -/
def LowerBoundForTheSumOfPiercingNumbers : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) →
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → ¬ IsLocallyRupert (Finset.univ.image x) →
    3 / 4 < c 0 + c 1 + c 2

end PiercingSumLarge

section OneLargeCoefficient

/-! ## Right angles at the tip, and exactly one coefficient that is not smaller than one

The solid is `tipAndTwoTriangles p q`, with `A l = ∑ m, q l m • p m`. The matrix `b` and the numbers `c` describe the nine faces around the tip as in `HasFacesAroundTheTip`, and `∑ l, H l * v l = 1` is the plane of the tenth face `A 0`, `A 1`, `A 2`. The large coefficient is `q k i`. -/

open scoped RealInnerProductSpace

/-- **A view with five corners at a large coefficient.** The lengths and the angles are arbitrary. Let `q k i` be at least `1`, and look in the direction `u` with the coordinates `0`, `q k i + q k j - 1`, `q k k` for `p i`, `p j`, `p k`. This is the point `A k - p i + (q k i - 1) • (p j - p i)`. The first two conditions
say that the faces `p k`, `A i`, `A j` and `A 0`, `A 1`, `A 2` are visible in this direction. Suppose that `p j` is higher than the tip, that `A j` is higher than `p k`, and that `A k` is higher than one of its two neighbors `A j` and `p j`. Then the solid is locally Rupert.

An example is `q = ![![1/4, 3/4, 3/4], ![3/4, 1/4, 3/4], ![5/4, 3/4, 1/4]]` with `i`, `j`, `k = 0, 1, 2` and perpendicular `p l` of length `1`. Here `u = p 1 + (1 / 4) • p 2`, and the heights of `p k`, `A j`, `A k`, `p j` are `1/4`, `7/16`, `13/16`, `1`. The case `q k i = 1` is allowed. Then two faces are parallel to `u`.

Why: Tilt the view a little away from `p i`. The outline is the pentagon tip, `p k`, `A j`, `A k`, `p j`. Neither the tip nor `p k` is a peak, and `A k` is not lower than both neighbors. So the view is unimodal. -/
def ViewFiveCornersAtLargeCoefficientLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → i ≠ j → j ≠ k → i ≠ k →
    1 ≤ q k i → 0 < q k k + (q k i + q k j - 1) * b k j → 0 < (q k i + q k j - 1) * H j + q k k * H k →
    let A := fun l => ∑ m, q l m • p m
    let u := (q k i + q k j - 1) • p j + q k k • p k
    0 < ⟪p j, u⟫ → ⟪p k, u⟫ < ⟪A j, u⟫ → ⟪A j, u⟫ < ⟪A k, u⟫ ∨ ⟪p j, u⟫ < ⟪A k, u⟫ → IsLocallyRupert (tipAndTwoTriangles p q)

/-- **Two inequalities for the lengths, from the view with five corners.** The solid is as in `ViewFiveCornersAtLargeCoefficientLocally`, with right angles at the tip, and `1 ≤ q j j + q j k`. If it is not locally Rupert and `p k` is lower than `p j` in the direction `u`, then `A k` is not higher than `A j` or `p j`.
Here this is written as two inequalities for the squared lengths of `p j` and `p k`. The length of `p i` does not occur.

An example is the matrix `q` of `ViewFiveCornersAtLargeCoefficientLocally` with three edges of length `1`. All conditions are true except that the solid is not locally Rupert: The first inequality would be `1/2 ≤ 1/8`. -/
def HeightsInTheViewWithFiveCorners : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → i ≠ j → j ≠ k → i ≠ k →
    1 ≤ q k i → 1 ≤ q j j + q j k → 0 < q k k + (q k i + q k j - 1) * b k j → 0 < (q k i + q k j - 1) * H j + q k k * H k → ¬ IsLocallyRupert (tipAndTwoTriangles p q) →
    q k k * ⟪p k, p k⟫ < (q k i + q k j - 1) * ⟪p j, p j⟫ →
    (q k i + q k j - 1) * (q k j - q j j) * ⟪p j, p j⟫ ≤ q k k * (q j k - q k k) * ⟪p k, p k⟫ ∧ q k k * q k k * ⟪p k, p k⟫ ≤ (q k i + q k j - 1) * (1 - q k j) * ⟪p j, p j⟫

/-- **A face next to a large coefficient is visible.** The solid has right angles at the tip and ten faces. The coefficient `q k i` is at least `1`, and the other five coefficients outside the diagonal are smaller than `1`. Three of the sums of a diagonal coefficient and another coefficient in the same row are at least `1`. If the solid is not locally Rupert, then the face `p k`, `A i`, `A j` is visible in the direction from `p i` to `A k`.
Here this is written as an inequality for the normal `b k` of this face: The number `(q k i - 1) * b k i + q k j * b k j + q k k` is the product of `b k` with `A k - p i`. The three lengths are arbitrary, and `i`, `j`, `k` can be any of the six orders.

An example is `q = ![![5/8, 7/8, 7/8], ![7/8, 3/8, 5/8], ![9/8, 7/8, 1/8]]` with `i`, `j`, `k = 0, 1, 2`. All conditions on `q` are true, `b 2 = ![9/17, -4/17, 1]`, and the number is `(1/8) * (9/17) - (7/8) * (4/17) + 1/8 = -1/68`. So this solid is locally Rupert for all lengths of the three edges.

Why: Suppose that the number is not positive. Then the piercing number `c k` is larger than `(1 - c i) * q k k / q k j`, and the sum of the three piercing numbers gives a lower bound for `q j k`. First use the view from `p j` to `A k`. It says that `A i` is not higher than `A k`. Therefore `A k` cannot be at least as high as `A i` in the view from `p j` to `A i`, and the edge from the tip to `p i` is short. Then the view from `p j` to `p i` says on which side of `p i` and `p j` the plane of the second triangle is lower.
Now the view from `p i` to `A j` is unimodal: Its two comparisons of heights follow from the views through two piercing points, and the lengths disappear from the inequalities. -/
def FaceNextToALargeCoefficientIsVisible : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → i ≠ j → j ≠ k → i ≠ k →
    1 ≤ q k i → (∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) → 1 ≤ q i i + q i j → 1 ≤ q j j + q j k → 1 ≤ q k k + q k j → ¬ IsLocallyRupert (tipAndTwoTriangles p q) → 0 < (q k i - 1) * b k i + q k j * b k j + q k k

/-- **Exactly one coefficient that is not smaller than one.** The solid has right angles at the tip and ten faces. The coefficient `q k i` is at least `1`, and the other five coefficients outside the diagonal are smaller than `1`. The sums `q l l + q l m` are at least `1`. If the solid is not locally Rupert, then in the view from `p j` to `A i` the vertex `A k` is higher than `p i`, and at least as high as `A i`.
The three lengths are arbitrary, and `i`, `j`, `k` can be any of the six orders.

An example is `q = ![![1/4, 3/4, 3/4], ![3/4, 1/4, 3/4], ![5/4, 3/4, 1/4]]` with `i`, `j`, `k = 0, 1, 2`. All conditions on `q` are true. If the lengths are `1`, then the heights of `p i`, `A k`, `A i` in this view are `1/4`, `5/16`, `7/16`. So `A k` is lower than `A i`, and the solid is locally Rupert.

Why: By `FaceNextToALargeCoefficientIsVisible`, the face `p k`, `A i`, `A j` is visible in the direction from `p i` to `A k`. So the view with five corners, or a view with the outline `p j`, `p k`, `A j`, `A k` as in `HeightsInAQuadrilateralView`, exists. Suppose that `A k` is not higher than `p i`. Then `p k` is short, and in one of these views `A k` is not higher than `A j`. Together with the views through two piercing points, the view from `p i` to `A j` gives a lower bound for the length of `p i`.
Then the view from `p j` to `A k` and the view along the edge from `p i` to `p j` say on which side of `p i` and `p j` the plane of the second triangle is lower. This contradicts the bounds for the diagonal coefficients. So `A k` is higher than `p i`. If it is also lower than `A i`, then the view from `p j` to `A i` is unimodal. -/
def HeightsForOneLargeCoeffAtRightAngledTip : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → i ≠ j → j ≠ k → i ≠ k →
    1 ≤ q k i → (∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) → (∀ l m, l ≠ m → 1 ≤ q l l + q l m) → ¬ IsLocallyRupert (tipAndTwoTriangles p q) →
    let A := fun l => ∑ m, q l m • p m
    ⟪p i, A i - p j⟫ < ⟪A k, A i - p j⟫ ∧ ⟪A i, A i - p j⟫ ≤ ⟪A k, A i - p j⟫

/-- **A view close to an edge, at a coefficient equal to one.** The solid has ten faces, and the lengths are arbitrary. The coefficient `q j i` is equal to `1`, and `q i i < 1`. The angle between the two faces at the edge from the tip to `p k` is not obtuse, and all other angles are arbitrary. Look in the direction `v = p j - a • p k` with `0 < a ≤ 1`. For `a = 1` this is the direction of the edge from `p k` to `p j`. Suppose:
- the faces `p i`, `A j`, `A k` and `A 0`, `A 1`, `A 2` are visible in the direction `v`,
- the vertices `p k`, `A i`, `A j` are lower than both `p i` and the tip in the direction `v`.

Then the solid is locally Rupert. `ViewCloseToAnEdgeLocally` is the same view for `q j i < 1`, with a different motion.

An example is `q = ![![1/4, 3/4, 3/4], ![3/4, 1/4, 3/4], ![1, 3/4, 1/4]]` with `i`, `j`, `k = 0, 2, 1` and perpendicular `p l` of lengths `1`, `2`, `1`. For `a = 1` the heights of the tip and `p 0` in the direction `p 2 - p 1` are `0`, and those of `p 1`, `A 0`, `A 2` are `-4`, `-9/4`, `-11/4`.

Why: Tilt the view a little, by `o` away from `p i`. The outline is the tip, `p i`, `A j`, perhaps `A i`, and `p k`. Because `q j i = 1`, the two sides at the tip and `p k` and at `p i` and `A j` are parallel at `o = 0`. Turn the solid such that on the screen each vertex moves parallel to these two sides, by its height minus a constant.
Then the vertices at the side from the tip to `p i` and those at the opposite side move to the inside. Along the two parallel sides the velocity is zero in the first order, and for `o > 0` the vertex `p i` moves to the inner side of the line from `p i` to `A j`, but `A j` moves to the outer side. A second turn, of size `o`, does not move the points on the line through the tip and `p k` to the side, and it moves `A j` to the inside. If the angle at this edge is not obtuse, then it does not move `p i` to the outside. So for a suitable size of this turn, all vertices move to the inside. -/
def ViewCloseToEdgeAtCoefficientOneLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → i ≠ j → j ≠ k → i ≠ k →
    q j i = 1 → q i i < 1 → ⟪p j, p k⟫ * ⟪p k, p i⟫ ≤ ⟪p k, p k⟫ * ⟪p j, p i⟫ → ∀ a : ℝ, 0 < a → a ≤ 1 → a * b i k < b i j → a * H k < H j →
    let A := fun l => ∑ m, q l m • p m
    let v := p j - a • p k
    (∀ X ∈ ({p k, A i, A j} : Set ℝ³), ⟪v, X⟫ < 0 ∧ ⟪v, X⟫ < ⟪v, p i⟫) → IsLocallyRupert (tipAndTwoTriangles p q)

/-- **Exactly one coefficient is equal to one, and the others are smaller.** The solid has right angles at the tip and ten faces. The coefficient `q k i` is `1`, and the other five coefficients outside the diagonal are smaller than `1`. The sums `q l l + q l m` are at least `1`. Then the solid is locally Rupert, for all lengths of the three edges at the tip.

An example is `q = ![![1/4, 3/4, 3/4], ![3/4, 1/4, 3/4], ![1, 3/4, 1/4]]` with `i`, `j`, `k = 0, 1, 2`.

Why: Suppose that the solid is not locally Rupert. By `HeightsForOneLargeCoeffAtRightAngledTip`, in the view from `p j` to `A i` the vertex `A k` is higher than `p i`, and at least as high as `A i`. This gives `q i i < 1`. Then `H k < H j`, that is, the plane of the second triangle is lower on the side of `p j`: Otherwise `ViewCloseToEdgeAtCoefficientOneLocally` applies, or a view from `p j` to a point between `p k` and `A i` is unimodal.
It follows that `q i i < q j i` and `q k k < q i k`. Now the view from `p k` to `A j` is unimodal. Its two comparisons of heights are inequalities for the numbers, and they are proved as in the case that all coefficients outside the diagonal are smaller than `1`. -/
def CoefficientOneAtRightAngledTipLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → i ≠ j → j ≠ k → i ≠ k →
    q k i = 1 → (∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) → (∀ l m, l ≠ m → 1 ≤ q l l + q l m) → IsLocallyRupert (tipAndTwoTriangles p q)

end OneLargeCoefficient

section LargeCoefficientAndSmallDiagonal

/-! ## A cap that is not beyond the middle corner

The solid is a tetrahedron with three caps with the labels of the section above: the hub `0`, the base `123`, the caps `4` on `012`, `5` on `023` and `6` on `013`, and the numbers of the caps of
`IsCapWithNumbers`. -/

open scoped RealInnerProductSpace

/-- **A large coefficient and a small diagonal coefficient.** The solid is `tipAndTwoTriangles p q`, with right angles at the tip and ten faces, as in `HeightsForOneLargeCoeffAtRightAngledTip`. The five coefficients outside the diagonal other than `q k i` are smaller than `1`, and in these five places the sums `q l l + q l m` are at least `1`. If
`q i i * (q k j + q k k) ≤ (q k i - 1) * (q i j + q i k - 1)`, then the solid is locally Rupert, for all lengths of the three edges at the tip. If the solid is not locally Rupert, then `q i j + q i k` is larger than `1`, so the inequality implies that `q k i` is larger than `1`. It is true if `q k i` is large, or if `q i i` is small. `i`, `j`, `k` can be any of the six orders.

An example is `q = ![![1/4, 3/4, 3/4], ![3/4, 1/4, 3/4], ![3/2, 3/4, 1/4]]` with `i`, `j`, `k = 0, 1, 2`. Here both sides of the inequality are `1/4`. For `q 2 0 = 5/4` the left side is `1/4` and the right side is `1/8`, so then the inequality is wrong.

Why: Suppose that the solid is not locally Rupert. Let `c l` be the piercing numbers: The line from the tip to `A l` meets the plane of `p 0`, `p 1`, `p 2` in a point, and `c l` is its coordinate for `p l`. The inequality says that `c i * (∑ m, q k m - 1) ≤ q k i - 1`. So the view in the direction with the coordinates `c i`, `1 - c i - c k`, `c k` has the outline `p j`, `p k`, `A j`, `A k`.
Its heights show that `c i` is less than `1/5` and that `q i i` is less than `5/24`. Now there are three views.
- The view from a point `u • p j` between the tip and `p j` to `p i`. For a suitable `u` all conditions are true, except perhaps that the face `p k`, `A i`, `A j` is visible.
- The view from `p i` to `p j`. If the first view does not apply, then this one applies, except if `H j ≤ H i`, that is, the plane of the second triangle is not lower on the side of `p j` than on the side of `p i`.
- The view from `p k` to `A j`. If the first two views do not apply, then `c j ≤ 1/3`, and the two comparisons of heights in this view are true. -/
def LargeCoefficientAndSmallDiagonalLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → i ≠ j → j ≠ k → i ≠ k →
    (∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) → (∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → 1 ≤ q l l + q l m) → q i i * (q k j + q k k) ≤ (q k i - 1) * (q i j + q i k - 1) → IsLocallyRupert (tipAndTwoTriangles p q)

end LargeCoefficientAndSmallDiagonal

section LargeCoefficientOnAShortEdge

open scoped RealInnerProductSpace

/-- **A large coefficient on a short edge.** The solid is `tipAndTwoTriangles p q`, with right angles at the tip and ten faces, as in `HeightsForOneLargeCoeffAtRightAngledTip`. The coefficient `q k i` is at least `1`. The other five coefficients outside the diagonal are smaller than `1`, and in these five places the sums `q l l + q l m` are at least `1`. If `q k i` times the square of the length of `p i` is at most `q k j` times the square of the length of `p j`, then the solid is locally Rupert, for every length of `p k`. `i`, `j`, `k` can be any of the six orders.

The condition says that the vertex `A k = ∑ m, q k m • p m` is not higher than the tip in the direction `p i - p j`. So if a solid of this kind is not locally Rupert, then `q k j * ⟪p j, p j⟫ < q k i * ⟪p i, p i⟫`.

An example is `q = ![![1/4, 3/4, 3/4], ![9/10, 1/10, 9/10], ![5/4, 3/4, 1/4]]` with `i`, `j`, `k = 0, 1, 2`. The solid is locally Rupert if `5 * ⟪p 0, p 0⟫ ≤ 3 * ⟪p 1, p 1⟫`, for example for perpendicular edges with the lengths `3`, `4` and any third length.

Why: Suppose that the solid is not locally Rupert. By `CoefficientOneAtRightAngledTipLocally` and `LargeCoefficientAndSmallDiagonalLocally`, we have `1 < q k i` and `(q k i - 1) * (q i j + q i k - 1) < q i i * (q k j + q k k)`. Now take the view from `p i` to `A j`. It shows that the solid is locally Rupert if one face is not hidden and `A k` is above `p i` and below `A j`.
- `A k` is always below `A j`. This follows from the view from `p i` to `A k`, in which `A k` is not higher than `A j`.
- `A k` is above `p i`: The views through two piercing points say that `p k` is short, because `p i` is short. If `A k` is not above `p i`, then this gives an upper and a lower bound for `q j j` that contradict each other. The difference is a polynomial with positive coefficients in `q k i - 1` and `q k k + q k j - 1`.
- The face is not hidden: The same views show that `q k k < 1 / 3`, that the square of `p i` is more than `3 / 5` of the square of `p j`, and that `q j j + q j i - 1` is not very small. -/
def LargeCoefficientOnShortEdgeLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → i ≠ j → j ≠ k → i ≠ k →
    1 ≤ q k i → (∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) → (∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → 1 ≤ q l l + q l m) → q k i * ⟪p i, p i⟫ ≤ q k j * ⟪p j, p j⟫ → IsLocallyRupert (tipAndTwoTriangles p q)

end LargeCoefficientOnAShortEdge

section ThreeLargeCoefficientsInACycle

open scoped RealInnerProductSpace

/-- **Three large coefficients in a cycle: every length and every angle.** The solid is `tipAndTwoTriangles p q` with independent `p 0`, `p 1`, `p 2`. There is no other condition on them. The solid has ten faces: the nine of `HasFacesAroundTheTip`, and the triangle `A 0`, `A 1`, `A 2` with `A l = ∑ m, q l m • p m`, in the plane
`∑ m, H m * v m = 1`. `π` is any order of the indices. Suppose for simplicity that it is the identity. The indices are modulo `3`, and `R l = ∑ m, q l m - 1`. The conditions are:
- `c (l + 1) * R l ≤ q l (l + 1) - 1` for all `l`. In particular the three coefficients `q 0 1`, `q 1 2`, `q 2 0` are larger than `1`.
- `q (l + 1) l - 1 ≤ c l * R (l + 1)` for all `l`. For example, the coefficients `q 1 0`, `q 2 1`, `q 0 2` are at most `1`.

Then the solid is locally Rupert. The other order of the cycle is given by an odd `π`.

An example is `q = ![![1/4, 5/4, 1/2], ![3/4, 1/4, 7/4], ![2, 1/2, 3/4]]` with `c = ![1/4, 1/7, 1/3]` and `H = ![1/5, 3/5, 2/5]`. The numbers `c (l + 1) * R l` are `1/7`, `7/12`, `9/16`, and the numbers `q l (l + 1) - 1` are `1/4`, `3/4`, `1`. The coefficients `3/4`, `1/2`, `1/2` are at
most `1`. So the solid is locally Rupert for any three independent edges, for example of the lengths `1`, `2`, `9` with angles of 100, 110 and 120 degrees.

Why: The first condition implies `∑ l, c l < 1`. So the planes of the faces `p 1`, `p 2`, `A 0` and so on have one common point `C`. Let `P l = p l - C`. Then `A l - C = b l • P (l + 1) + g l • P (l + 2)` with `b l = q l (l + 1) - c (l + 1) * R l` and `g l = q l (l + 2) - c (l + 2) * R l`. The two conditions are
`1 ≤ b l` and `g l ≤ 1`, and this is `SixVerticesThreeLargeCoefficientsLocally`. -/
def ThreeLargeCoefficientsInCycleLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3)), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ l, c (π (l + 1)) * (∑ m, q (π l) m - 1) ≤ q (π l) (π (l + 1)) - 1) → (∀ l, q (π (l + 1)) (π l) - 1 ≤ c (π l) * (∑ m, q (π (l + 1)) m - 1)) → IsLocallyRupert (tipAndTwoTriangles p q)

/-- **A coefficient larger than one, and a corner that is not higher than the tip.** The solid is `tipAndTwoTriangles p q`. The angles at the tip are right angles, and the lengths are arbitrary. `A l = ∑ m, q l m • p m`. The conditions are:
- `q j k` is at least `1`.
- `q i k` is not much larger than `1`: `q i k - 1 < c k * (∑ m, q i m - 1)`. For example, `q i k ≤ 1`.
- `q i j` is not much larger than `1`: `q k k * (q i j - 1) < q i k * q k j`. For example, `q i j - 1 ≤ c j * (∑ m, q i m - 1)`.
- `A k` is not higher than the tip in the direction `p j - p k`: `q k j * ⟪p j, p j⟫ ≤ q k k * ⟪p k, p k⟫`.

Then the solid is locally Rupert. There is no condition on `q k i` or `q k j`.

An example is `q = ![![1/4, 5/4, 1/4], ![1/2, 1/4, 5/4], ![3/2, 1, 1/2]]` with `c = ![1/3, 1/4, 1/4]` and `H = ![0, 2/3, 2/3]`, for `i = 2`, `j = 0`, `k = 1`. There `q 0 1 = 5/4`, `q 2 1 = 1`, and the third condition is `1/8 < 1/2`. The last condition is `2 * ⟪p 0, p 0⟫ ≤ ⟪p 1, p 1⟫`. For example, the
lengths are `1`, `3/2`, `1`.

Why: Suppose that the solid is not locally Rupert. There is a set of views, near `p j`, where the faces `p i`, `p k`, `A j` and `p i`, `p j`, `A k` can be seen from the side. Look at one of its corners.
- If `q k i - 1 < c i * (∑ m, q k m - 1)`, take the view `c i • p i + (1 - c i - c k) • p j + c k • p k`. After a small tilt the outline is `p i`, `p j`, `p k`, `A j`, and `p j` and `A j` are the peaks. So `p k` is not higher than `p j`, that is `c k * ⟪p k, p k⟫ ≤ (1 - c i - c k) * ⟪p j, p j⟫`. This implies
`q k k * ⟪p k, p k⟫ < q k j * ⟪p j, p j⟫`.
- Otherwise keep the coordinates `q k j` and `q k k` of `A k`, and make the coordinate of `p i` smaller until the face `p j`, `p k`, `A i` is seen from the side. The second and the third condition say that the faces `p j`, `A i`, `A k` and `p k`, `A i`, `A j` and `A 0`, `A 1`, `A 2` are visible there. After a small tilt
the outline is `p j`, `p k`, `A j`, `A k`, and the coordinate of `p j` is a little smaller than `q k j`. `A j` is higher than `p k`, because `1 ≤ q j k`. It is not unimodal, so `p j` and `A j` are the peaks, and `p k` is not higher than `p j`. This is `q k k * ⟪p k, p k⟫ < q k j * ⟪p j, p j⟫` again. -/
def LargeCoefficientAndLowCornerLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → i ≠ j → j ≠ k → i ≠ k →
    1 ≤ q j k → q i k - 1 < c k * (∑ m, q i m - 1) → q k k * (q i j - 1) < q i k * q k j → q k j * ⟪p j, p j⟫ ≤ q k k * ⟪p k, p k⟫ → IsLocallyRupert (tipAndTwoTriangles p q)

/-- **Three coefficients larger than one in a cycle, some of them close to one.** The angles at the tip are right angles. The coefficients `q l (l + 1)` are larger than `1`, and the coefficients `q (l + 1) l` are at most `1` (`π` is the identity). Suppose that for each `l` one of these is true:
- `q (l + 1) (l + 2)` is not close to `1`: `c (l + 2) * R (l + 1) ≤ q (l + 1) (l + 2) - 1`.
- `A (l + 1)` is not lower than `A l` in the direction `p l - p (l + 2)`.
- `H (l + 2) ≤ H l`.

If `∑ l, c l = 1`, suppose also that for some `l` the heights of `A (l + 1)` and `A l` in the direction `p l - p (l + 2)` are different. Then the solid is locally Rupert. There is no condition on the lengths alone. If the first case is true for all `l`, this is
`ThreeLargeCoefficientsInCycleLocally` for right angles.

An example is `q = ![![1/4, 5/4, 1/4], ![1/2, 1/4, 5/4], ![3/2, 1, 1/2]]` with `c = ![1/3, 1/4, 1/4]` and `H = ![0, 2/3, 2/3]`. The first case is true for `l = 0` and `l = 2`. For `l = 1` it is false: `c 0 * R 2 = 2/3` and `q 2 0 - 1 = 1/2`. But the third case is true for `l = 1`, because `H 0 ≤ H 1`.
So the solid is locally Rupert for three perpendicular edges of any lengths.

Why: Suppose that the solid is not locally Rupert. Let `y l` be the smaller one of `c (l + 2)` and `(q (l + 1) (l + 2) - 1) / R (l + 1)`, and `V l = ∑ m, c m • p m + (1 - ∑ m, c m) • p l`. Next to the direction `V l + (c (l + 2) - y l) • (p l - p (l + 2))` the outline is the quadrilateral `p (l + 1)`, `p l`, `A (l + 1)`, `A l`. There are two peaks, so `A (l + 1)` is not higher than `A l`. These
views exist also if `q (l + 1) (l + 2)` is close to `1`. Multiply the inequality for `l` by `E l = ⟪V (l + 1), V (l + 2)⟫`, which is positive, and add the three. Each `R l` appears twice with opposite signs. What remains is a sum of terms that are not negative, and `∑ l, E l * (c (l + 2) - y l) * ⟪A (l + 1) - A l, p l - p (l + 2)⟫ ≤ 0`. It is negative if `∑ l, c l < 1`. If `∑ l, c l = 1`, then all three
`y l` are smaller than `c (l + 2)`. So the second case is false for some `l`, or there is equality for all `l`. The first case is false too. Then `A l` is higher than the tip in the direction `p (l + 2) - p l`, by `LargeCoefficientAndLowCornerLocally`. If the third case is true for this `l`, look nearly along the edge
from `p l` to `p (l + 2)`. After a small tilt the outline has the corners `0`, `p (l + 1)`, `A l`, `A (l + 1)`, `p (l + 2)`. The heights go up from the tip over `p (l + 1)` and `A l` to `A (l + 1)`, and `p (l + 2)` is higher than the tip. So the view is unimodal, and the solid is locally Rupert. -/
def ThreeLargeCoeffsInCycleWithCasesLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3)), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) →
    (∀ l, 1 < q (π l) (π (l + 1))) → (∀ l, q (π (l + 1)) (π l) ≤ 1) →
    (∑ l, c l = 1 → ∃ l, ⟪p (π (l + 2)), p (π (l + 2))⟫ * (q (π (l + 1)) (π (l + 2)) - q (π l) (π (l + 2))) ≠ ⟪p (π l), p (π l)⟫ * (q (π (l + 1)) (π l) - q (π l) (π l))) →
    (∀ l, c (π (l + 2)) * (∑ m, q (π (l + 1)) m - 1) ≤ q (π (l + 1)) (π (l + 2)) - 1 ∨
      ⟪p (π (l + 2)), p (π (l + 2))⟫ * (q (π (l + 1)) (π (l + 2)) - q (π l) (π (l + 2))) ≤ ⟪p (π l), p (π l)⟫ * (q (π (l + 1)) (π l) - q (π l) (π l)) ∨
      H (π (l + 2)) ≤ H (π l)) → IsLocallyRupert (tipAndTwoTriangles p q)

/-- **A motion at a view with the tip as a corner.** The solid is `tipAndTwoTriangles p q`. The angles at the tip are right angles. `A l = ∑ m, q l m • p m`. The coefficient `q k i` is larger than `1`, and `q j i` and `q k j` are at most `1`. Choose numbers `0 < s ≤ 1` and `t ≤ 1`. The view is `s • p j - p k`, and the
speed of the motion depends on `t`. The conditions are:
- `b j k < s` and `s * H j ≤ H k`. These say which faces are visible. If `q i j > 1`, then `b j k < 0`.
- `q i i ≤ t * q k i`. Also `t = 1`, or `(q k i - 1) * q i k * (q i j + s * q i k - 1) ≤ t * (q i i * q k k * (q k j + s * q k k))`.
- `M = s * q k j * ⟪p j, p j⟫ - q k k * ⟪p k, p k⟫` is positive, that is, `A k` is higher than the tip at the view.
- `t * M < s * q i j * ⟪p j, p j⟫ - q i k * ⟪p k, p k⟫`.

Then the solid is locally Rupert. For `t = 1` the last condition says that `A i` is higher than `A k` at the view, and then the view is unimodal. For `t < 1` it is weaker, and there can be two peaks.

For fixed `q`, `s`, `t` the last two conditions say that `⟪p k, p k⟫ / ⟪p j, p j⟫` is small. So if a solid is not locally Rupert, there is a lower bound for this ratio that depends only on the coefficients. The length of `p i` does not occur.

An example is `q = ![![1/4, 5/4, 1/4], ![1/2, 1/4, 5/4], ![3/2, 1, 1/2]]` with `c = ![1/3, 1/4, 1/4]` and `H = ![0, 2/3, 2/3]`, for `i = 0`, `j = 1`, `k = 2`, `s = 1`, `t = 1/3`. There `b 1 2 = -3/2` and `H 1 = H 2`. The second condition is `1/4 ≤ 1/2` and `1/16 ≤ 1/16`. The third one is
`⟪p 2, p 2⟫ < 2 * ⟪p 1, p 1⟫`, and it implies the last one.

Why: Look along `s • p j - p k`, with a small tilt toward `p i`. The outline has the corners `0`, `p i`, `A k`, `A i`, `p j`. On the screen use the coordinate of `p i`, called `I`, and `J = v j + s * v k`. The corners are `(0, 0)`, `(1, 0)`, `(q k i, K)`, `(q i i, 1 + C)`, `(0, 1)`. Rotate the solid such that a
point moves with the speed `- a * v k` in the direction `I`, and shift it up by `B`, with `0 < B < M` (for `⟪p j, p j⟫ = 1`). Then `p i` moves up. `A k` moves to the left, and down if `a` is small. It moves to the inner side of the side from `p i` to `A k` if `a > a₀`, for a number `a₀` that is proportional to
`M - B`. Take `a` slightly larger than `a₀`. Then `A k` moves nearly along this side, toward `p i`, and so to the inner side of the next side too. `A i` moves to the left and down. It is on the inner side of its two sides if it moves down fast enough, and this is the last condition for a good choice of `B`: a small `B`
if `t < 1`, and `B` close to `M` if `t = 1`. `p j` moves down, because `B < M < s`. A small shift to the right moves the tip and `p j` to the inner side of the side between them. So all ends of all five sides move to the inner side, and a small motion of this kind is a passage. If `s * H j = H k`, the tilt
also makes `s` a little smaller. -/
def TipAsACornerWithAMotionLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3) (s t : ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) → (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → i ≠ j → j ≠ k → i ≠ k →
    0 < s → s ≤ 1 → t ≤ 1 → 1 < q k i → q j i ≤ 1 → q k j ≤ 1 → b j k < s → s * H j ≤ H k →
    q i i ≤ t * q k i → (t = 1 ∨ (q k i - 1) * q i k * (q i j + s * q i k - 1) ≤ t * (q i i * q k k * (q k j + s * q k k))) →
    q k k * ⟪p k, p k⟫ < s * q k j * ⟪p j, p j⟫ → t * (s * q k j * ⟪p j, p j⟫ - q k k * ⟪p k, p k⟫) < s * q i j * ⟪p j, p j⟫ - q i k * ⟪p k, p k⟫ → IsLocallyRupert (tipAndTwoTriangles p q)

end ThreeLargeCoefficientsInACycle

section SixVerticesFirst

/-! ## Six vertices, and the common point of three planes

A solid of the type of the Septopert has six vertices `P l`, `A l` and a tip. The three planes of the faces `P 1`, `P 2`, `A 0` and so on usually have one common point. Take it as the origin. Then `A l` is a combination of only two of the `P m`, and the coefficients do not depend on the tip. The indices are modulo `3`. -/

open scoped RealInnerProductSpace

/-- **Six vertices that are locally Rupert with every tip.** `P 0`, `P 1`, `P 2` are independent, and `A l = b l • P (l + 1) + g l • P (l + 2)` with `1 ≤ b l` and `0 < g l ≤ 1`. Then the convex hull of these six points is locally Rupert. It stays locally Rupert if more points are added, as many as we like: each of them
is a point of this hull, or a point `∑ l, c l • P l` with `0 < c l` and `∑ l, c l < 1`. By `TipsOfSixVertices` the points of the second kind are all possible tips. The lengths and the angles are arbitrary.

An example is `b l = 1` and `g l = 1/2`, so `A 0 = P 1 + P 2 / 2` and so on, for any independent `P l`. A tip is `(P 0 + P 1 + P 2) / 4`. Another one is `P 0 / 2 + P 1 / 4 + P 2 / 5`.

If the three coefficients `g l` are the large ones, exchange two of the indices.

Why: Suppose that it is not locally Rupert. The signs of the faces show that in the direction `P l`, with a small tilt, the outline is the quadrilateral `P (l + 1)`, `P l`, `A (l + 1)`, `A l`. Only the coefficients matter for this. They also show that the diagonal from `P l` to `A l` is not below the other one where the two cross
in the shadow. There are two peaks, so both `P l` and `A l` are at least as high as `P (l + 1)` and `A (l + 1)`. Let `D l = ⟪P l, P l⟫` and `E l = ⟪P (l + 1), P (l + 2)⟫`. All heights in the direction `P l` are combinations of `D l`, `E (l + 1)`, `E (l + 2)`, and three of the four comparisons are:
- `0 ≤ (b l - 1) * E (l + 2) + g l * E (l + 1)`,
- `(b (l + 1) - g l) * E (l + 1) + g (l + 1) * D l ≤ b l * E (l + 2)`,
- `b (l + 1) * E (l + 1) ≤ (1 - g (l + 1)) * D l`.

These nine inequalities contradict each other. No more geometry is needed:
- If `E (l + 2) ≤ 0`, then `0 ≤ E (l + 1)` by the first one, and then the second one is false. So all `E l` are positive.
- Let `F l = D (l + 2) * E (l + 2) - E l * E (l + 1)`. The second one, and the third one for `l + 2`, imply `0 < b l * F l`.
- Multiply the second one by `E l` and add the three. The terms with `b` cancel in pairs. What remains is `∑ l, g l * F l ≤ 0`. -/
def SixVerticesThreeLargeCoefficientsLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (b g : Fin 3 → ℝ) (V : Finset ℝ³), LinearIndependent ℝ P → (∀ l, 1 ≤ b l) → (∀ l, 0 < g l ∧ g l ≤ 1) →
    let A := fun l => b l • P (l + 1) + g l • P (l + 2)
    (∀ l, P l ∈ V) → (∀ l, A l ∈ V) → (∀ v ∈ V, v ∈ convexHull ℝ (Set.range P ∪ Set.range A) ∨ ∃ c : Fin 3 → ℝ, (∀ l, 0 < c l) ∧ ∑ l, c l < 1 ∧ v = ∑ l, c l • P l) → IsLocallyRupert V

/-- **A row with two large numbers, and a large answer.** `P 0`, `P 1`, `P 2` are independent, and `A l = b l • P (l + 1) + g l • P (l + 2)` with positive `b l` and `g l`. So the coefficients of `A 0`, `A 1`, `A 2` at `P 0`, `P 1`, `P 2` are the rows `(0, b 0, g 0)`, `(g 1, 0, b 1)`, `(b 2, g 2, 0)`. Suppose that:
- `1 ≤ b 0` and `1 ≤ g 0`: both coefficients of `A 0` are large.
- `1 ≤ g 1`: the coefficient of `A 1` at `P 0` is large. This is the answer to `b 0`, the coefficient of `A 0` at `P 1`. The case `g 0 = g 1 = 1 < b 0` is excluded.
- `b 2 ≤ 1`, and `g 2 ≤ 1` or `b 1 * (b 0 - 1) ≤ g 0 * (g 1 - 1)`. The other two coefficients of `A 1` and `A 2` are arbitrary otherwise.
- Two inequalities for `b` and `g`. They say that `A 0` and `A 1` are on the inner side of the planes of `P 0`, `A 1`, `A 2` and of `P 1`, `A 2`, `A 0`. All other faces follow.

Then the convex hull of the six points is locally Rupert. It stays locally Rupert if more points are added, as many as we like: each of them is a point of this hull, or a point `∑ l, c l • P l` with `0 < c l` and `∑ l, c l < 1`. By `TipsOfSixVertices` the points of the second kind are all possible tips. The lengths and the angles are arbitrary.
The names of the `P l` can be permuted. So this is about any vertex `A i` with two large coefficients that is answered by one other `A j`. If there is exactly one tip and both `b 0` and `g 1` are larger than `1`, then `SixVerticesReciprocalLargePairLocally` says more. The new cases here are
several tips, no tip, and `b 0 = 1` or `g 1 = 1`.

An example is `A 0 = 2 • P 1 + 2 • P 2`, `A 1 = 2 • P 0 + P 2 / 2`, `A 2 = (3/4) • P 0 + (3/4) • P 1`, for any independent `P l`. A tip is `(P 0 + P 1 + P 2) / 4`.

Why: Suppose that it is not locally Rupert. Write `e l m` for the coefficient of `A l` at `P m`. A view in the cone of the `P l` hides every tip, and the signs of the other faces depend only on the coefficients. If the outline is a quadrilateral, then the two ends of its higher diagonal are at least as high as the two other corners. If it is a triangle, the solid is locally Rupert. Only a few views are needed.
- Next to `P 2` the outline is `P 2`, `A 0`, `A 2`, `A 1`, or without `A 2`. So `A 0` and `A 1` are at least as high as `P 2`.
- In the direction `P 1`, with a small tilt, the outline is `P 0`, `P 1`, `A 0`, `A 1`. The diagonal from `P 1` to `A 1` is the higher one if `e 1 2 * (e 0 1 - 1) ≤ e 0 2 * (e 1 0 - 1)`.
- Suppose that this is true. In the direction `v = (e 0 1 - 1) • P 1 + e 0 2 • P 2` the outline is `P 1`, `P 2`, `A 1`, `A 2`. If the diagonal from `P 1` is the higher one, then `P 1` is not lower than `P 2` at `v`. But `A 0` is not higher than `P 1` in the direction `P 1`, and not lower than `P 2` in the direction `P 2`,
and these three contradict each other. If the diagonal from `P 2` is the higher one, then `A 2` is not lower than `A 1` at `v`. But `A 1` is not lower than `P 0` in the direction `P 1`, and not lower than `P 2` in the direction `P 2`, and it follows that `A 1` is higher than `A 2` at `v`.
- Suppose that it is false. Then `e 2 1 ≤ 1`. If `1 ≤ e 1 2`, exchange `P 0` and `P 1`. If `e 1 2 < 1`, take the direction `v = (e 0 2 - 1) * e 1 0 • P 0 + e 0 1 * (1 - e 1 2) • P 1`, where `P 2`, `A 0`, `A 1` are seen on a line. Now `P 0` is not lower than `A 1`. In a sum of the two inequalities for `P 2` the length of `P 2` cancels, and it follows that the height of `P 0` is not positive.
But `P 0` is not lower than `P 1` in the direction `P 1`, so `⟪P 0, P 1⟫` is positive, a contradiction.

If `b 0 = 1` or `g 1 = 1`, the first view need not exist. Then the direction `P 0` shows that `⟪P 0, P 2⟫` is not negative, or the direction `P 2` with another tilt shows that `P 2` is not higher than `P 0` and `A 0`, and this is enough. -/
def SixVerticesWithAnsweredLargeRowLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (b g : Fin 3 → ℝ) (V : Finset ℝ³), LinearIndependent ℝ P → (∀ l, 0 < b l ∧ 0 < g l) →
    b 0 * b 1 * (1 - b 2) + g 0 * g 2 * (1 - g 1) < b 1 * g 2 → b 1 * b 2 * (1 - b 0) + g 1 * g 0 * (1 - g 2) < b 2 * g 0 →
    1 ≤ b 0 → 1 ≤ g 0 → 1 ≤ g 1 → (b 0 = 1 ∨ 1 < g 0 ∨ 1 < g 1) → b 2 ≤ 1 → (g 2 ≤ 1 ∨ b 1 * (b 0 - 1) ≤ g 0 * (g 1 - 1)) →
    let A := fun l => b l • P (l + 1) + g l • P (l + 2)
    (∀ l, P l ∈ V) → (∀ l, A l ∈ V) → (∀ v ∈ V, v ∈ convexHull ℝ (Set.range P ∪ Set.range A) ∨ ∃ c : Fin 3 → ℝ, (∀ l, 0 < c l) ∧ ∑ l, c l < 1 ∧ v = ∑ l, c l • P l) → IsLocallyRupert V

/-- **All tips for six given vertices.** `P 0`, `P 1`, `P 2` are independent, and `A l = b l • P (l + 1) + g l • P (l + 2)` with positive `b l` and `g l`. The last condition on `b` and `g` says that `A l` is strictly inside of the plane of `P l`, `A (l + 1)`, `A (l + 2)`. Then the solid with the tip
`T = ∑ l, c l • P l` has the nine faces of `HasFacesAroundTheTip` if and only if all `c l` are positive and their sum is less than `1`. That is, `T` is strictly inside of the tetrahedron with the vertices `0`, `P 0`, `P 1`, `P 2`.

An example is `b l = g l = 3/4`: the last condition is `9/32 < 9/16`. With `c l = 1/4` the coefficients from the tip are `q l l = 1/2` and `q l m = 5/4`.

Why: First, `1 < b l + g l` for all `l`. Suppose that `b l + g l ≤ 1`, and let `x = (b (l + 1) - 1) * b (l + 2) - (g (l + 2) - 1) * g (l + 1)`. The last condition for `l + 1` implies `x < 0`, and for `l + 2` it implies `0 < x`. Now let `s = 1 - ∑ l, c l`. From the tip, `A l` has the coefficients `q l l = c l * (b l + g l - 1) / s`, `q l (l + 1) = b l + c (l + 1) * (b l + g l - 1) / s`, `q l (l + 2) = g l + c (l + 2) * (b l + g l - 1) / s`, and their sum is `1 + (b l + g l - 1) / s`. If `T` is a tip, then this sum is larger than `1`, so `0 < s`, and
then `0 < q l l` implies `0 < c l`. For the other direction, the planes of `P (l + 1)`, `P (l + 2)`, `A l` go through `0`, and `T` is on the correct side because `0 < c l`. For any other face the plane is `F = 1` with a linear form `F` that is at most `1` at the `P l`. So `F` is less than `1` at `T`. -/
def TipsOfSixVertices : Prop :=
  ∀ (P : Fin 3 → ℝ³) (b g c : Fin 3 → ℝ), LinearIndependent ℝ P → (∀ l, 0 < b l ∧ 0 < g l) →
    (∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2)) →
    let T := ∑ l, c l • P l
    (∃ (q n : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ), LinearIndependent ℝ (fun l => P l - T) ∧ (∀ l, ∑ m, q l m • (P m - T) = b l • P (l + 1) + g l • P (l + 2) - T) ∧ HasFacesAroundTheTip q n d) ↔ (∀ l, 0 < c l) ∧ ∑ l, c l < 1

/-- **Six vertices with small coefficients: the angles at the common point of the three planes are acute.** The six vertices `P l`, `A l` are as in `TipsOfSixVertices`, and all `b l` and `g l` are less than `1`. `V` contains them, and every other point of `V` is in their convex hull or is a possible tip. Suppose that `V` is not
locally Rupert. Then the angles between the `P l` are acute, and `⟪P l, P m⟫ ≤ ⟪P l, P l⟫`. So the triangles `0`, `P l`, `P m` have no obtuse angle. The angles at the tip can be obtuse.

An example is `b l = g l = 3/4` with three perpendicular `P l` of any lengths. The angles are not acute, so this is locally Rupert, with every tip.

Why: In the direction `P l`, with a small tilt, the outline is `P (l + 1)`, `P l`, `P (l + 2)`, `A l`, because the coefficients are less than `1`. The higher diagonal is the one from `P l` to `A l`. So `x = ⟪P (l + 1), P l⟫` and `y = ⟪P (l + 2), P l⟫` are at most `⟪P l, P l⟫` and at most `b l * x + g l * y`, the height of `A l`. The sum of the
coefficients is larger than `1` and both are less than `1`. So `x` and `y` are both positive or both zero. If one product of two of the `P l` is zero, then all are zero. Then look in the direction `P l - t • P (l + 1)` for a small `t > 0`. The outline is the same, but `A l` is lower than `P (l + 2)`. So the view is unimodal. -/
def AnglesAtCommonPointOfThreePlanesAreAcute : Prop :=
  ∀ (P : Fin 3 → ℝ³) (b g : Fin 3 → ℝ) (V : Finset ℝ³), LinearIndependent ℝ P → (∀ l, 0 < b l ∧ 0 < g l) →
    (∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2)) → (∀ l, b l < 1 ∧ g l < 1) →
    let A := fun l => b l • P (l + 1) + g l • P (l + 2)
    (∀ l, P l ∈ V) → (∀ l, A l ∈ V) → (∀ v ∈ V, v ∈ convexHull ℝ (Set.range P ∪ Set.range A) ∨ ∃ c : Fin 3 → ℝ, (∀ l, 0 < c l) ∧ ∑ l, c l < 1 ∧ v = ∑ l, c l • P l) → ¬ IsLocallyRupert V →
    ∀ l m, l ≠ m → 0 < ⟪P l, P m⟫ ∧ ⟪P l, P m⟫ ≤ ⟪P l, P l⟫

end SixVerticesFirst

section EdgeShadowRules

/-! ## Edge shadows in the coefficients of a solid

`EdgeThroughPlaneOfItsShadowLocally` for the solids with a tip and two triangles, and for bipyramids over a pentagon. The hypotheses are inequalities for the coefficients, or signs of determinants. No length and no angle occurs. -/

open scoped RealInnerProductSpace

/-- **Three rules for the coefficients of a solid with a tip and two triangles.** The solid is `tipAndTwoTriangles p q`, with `A l = ∑ m, q l m • p m`. The matrix `b` and the numbers `c` describe the nine faces around the tip as in `HasFacesAroundTheTip`. Let `R l = ∑ m, q l m - 1`, so `q l l = c l * R l`. Let `i`, `j`, `k` be the three indices in any order. Suppose that the solid is not locally Rupert. Then:
* If `1 + c i * R j < q j i` and `∑ m, b j m * q j m < b j i`, then `q i j / R i < q k j / R k`.
* If `1 < q j i < 1 + c i * R j` and `b j i < ∑ m, b j m * q j m`, then `q k i / R k < q j i / R j`.
* If `q i j < q j j` and `c k * (R j - R i) < q j k - q i k`, then `q i j / R i < q k j / R k`.

The vectors `p m` are only independent, so the lengths and angles are arbitrary. In each rule the hypotheses say that the shadow along an edge is a quadrilateral.

An example for the first rule is `q = ![![1/2, 5/4, 5/4], ![5/2, 1/2, 5/2], ![5/4, 5/4, 1/2]]` with `i = 0`, `j = 1`, `k = 2`. Here `R = (2, 9/2, 2)` and `c = (1/4, 1/9, 1/4)`, and the second row of `b` is `(-1/7, 1, -1/7)`. The hypotheses of the rule are `17/8 < 5/2` and `-3/14 < -1/7`. But `q 0 1 / R 0 = q 2 1 / R 2`. So this solid is locally Rupert for every choice of the `p m`.

Why: Look along an edge. If the shadow is a quadrilateral and the plane of its three other corners meets the edge, then the solid is locally Rupert, by `EdgeThroughPlaneOfItsShadowLocally`. The four sides of the shadow are edges between a visible and a hidden face, or belong to a face that is seen from the side. So the shadow follows from the signs of four faces.
* Take the edge from `p i` to `A j`. The faces `p i`, `p k`, `A j` and `p i`, `A j`, `A k` are seen from the side. The first inequality of the first rule says that the face `p j`, `p k`, `A i` is hidden, and the second one says the same for `p j`, `A i`, `A k`. Then the shadow is `p i`, `p k`, `A i`, `A k`. The point `A j` is always on the inner side of the plane of the last three. The point `p i` is on the outer side
  or in the plane if the conclusion is false.
* If the same two faces are visible, and `1 < q j i`, then the shadow is `p i`, `p k`, `p j`, `A k`. The plane of `p k`, `p j`, `A k` has `p i` on one side, and it has `A j` on the other side or contains it if the conclusion is false.
* Take the edge from `A i` to `A j`. The first inequality of the third rule says that the face `p i`, `p k` and the tip is hidden, and the second one says the same for the face `p i`, `p j`, `A k`. The shadow is `A i`, `p k`, `p i`, `A k`.

The tenth face `A 0`, `A 1`, `A 2` need not be assumed. It follows from the nine others. -/
def ShapeRulesForATipAndTwoTriangles : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q b : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ), LinearIndependent ℝ p → HasFacesAroundTheTip q b c → ¬ IsLocallyRupert (tipAndTwoTriangles p q) →
    let R := fun l => ∑ m, q l m - 1
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      (1 + c i * R j < q j i → ∑ m, b j m * q j m < b j i → q i j * R k < q k j * R i) ∧
      (1 < q j i → q j i < 1 + c i * R j → b j i < ∑ m, b j m * q j m → q k i * R j < q j i * R k) ∧
      (q i j < q j j → c k * (R j - R i) < q j k - q i k → q i j * R k < q k j * R i)

/-- **Six vertices with a reciprocal pair of large coefficients, for every tip.** The six vertices `P l` and `A l = b l • P (l + 1) + g l • P (l + 2)` and the tip `∑ l, c l • P l` are as in `TipsOfSixVertices`. The indices are modulo `3`. Suppose that the coefficient of `A j` at `P (j + 1)` and the coefficient of
`A (j + 1)` at `P j` are both larger than `1`. Then the solid is locally Rupert. The other four coefficients are arbitrary, the tip is any possible tip, and the lengths and angles are arbitrary.

An example is `A 0 = 2 • P 1 + (1/2) • P 2`, `A 1 = (1/2) • P 2 + 2 • P 0`, `A 2 = (3/4) • P 0 + (3/4) • P 1`, with `j = 0`, for any independent `P l`. A tip is `(P 0 + P 1 + P 2) / 4`.

So if a solid of this kind is not locally Rupert and no coefficient is equal to `1`, then at most three coefficients are larger than `1`, at most one for each pair of indices. If there are three, they do not form a cycle, by `SixVerticesThreeLargeCoefficientsLocally`.

Why: Let `i`, `j`, `k` be the three indices, and write `e l m` for the coefficient of `A l` at `P m`. So `1 < e i j` and `1 < e j i`. Suppose that the solid is not locally Rupert.
* Look along the edge from `P i` to `A j` and along the edge from `P j` to `A i`. For at least one of them the shadow is a quadrilateral with the corners `P i`, `P k`, `A i`, `A k`, or `P j`, `P k`, `A j`, `A k`, because `1 < e k i + e k j`. Exchange `i` and `j` such that it is the first one. By the first rule in `ShapeRulesForATipAndTwoTriangles`, `e i j * (e k i - 1) < e k j * (e i k - 1)`.
* If `1 ≤ e k i`, then `1 < e i k`. So both coefficients of `A i` and both coefficients at `P i` are large. Then use the same rule for the two edges from `P j` and from `P k` to `A i`. The two inequalities contradict each other. So `e k i < 1`.
* Look in the direction `P k`, with a small tilt. The outline is `P k`, `A i`, `A k`, `A j`, or a triangle without `A k`. The inequality above says that the diagonal from `A i` to `A j` is the higher one. So `A i` and `A j` are at least as high as `P k`.
* Suppose that `e i k < 1`. If `1 < e j k`, or if `e j k = 1` and `e k j ≤ 1`, the two cases at the beginning of the next point apply, with `i` and `j` exchanged where needed. Otherwise look along the edge from `P k` to `A i`, such that `A i` hides `P k`. The outline is `P i`, `P j`, `A i`, `A j`, and the tip can be a corner between `P i` and `P j`. The views in the directions `P i`, `P j`, `P k` show that `P i` and `P k` are not lower than the origin and that `P j` is higher than `P k`. It follows that `A i` is higher than
`P j`, that `A j` is not lower than `P i`, and that the tip is lower than `P i` or `P j`. So the only possible peaks are `A i` and `A j`, which are neighbors. The view is unimodal, a contradiction.
* Suppose that `1 ≤ e i k`. If `e k j ≤ 1`, this is `SixVerticesWithAnsweredLargeRowLocally`. If `1 < e k j` and `1 < e j k`, then both coefficients of `A j` and both coefficients at `P j` are large, and this is a contradiction as before. So let `1 < e k j` and `e j k ≤ 1`. Then the shadow along the edge from `P j` to `A i` cannot be a quadrilateral, and this
implies `e i k * (e j i - 1) < e j k * (e i j - 1)`. Now look at the views between `P j` and `P i` where the face `P k`, `A i`, `A j` is hidden and the face `P j`, `A i`, `A k` is visible. If there is one, then `P i` is not lower than `A j` there, and this contradicts the inequalities for the directions `P k` and `P j`. If there is none, then the shadow along the edge from `P j` to `A k` is a quadrilateral,
and the rule for this edge says `e j k * (e i j - 1) < e i k * (e j i - 1)`, a contradiction. -/
def SixVerticesReciprocalLargePairLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (b g c : Fin 3 → ℝ) (j : Fin 3), LinearIndependent ℝ P → (∀ l, 0 < b l ∧ 0 < g l) →
    (∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2)) → (∀ l, 0 < c l) → ∑ l, c l < 1 →
    1 < b j → 1 < g (j + 1) →
    IsLocallyRupert (Finset.univ.image P ∪ Finset.univ.image (fun l => b l • P (l + 1) + g l • P (l + 2)) ∪ {∑ l, c l • P l})

end EdgeShadowRules

section ChainOfLargeCoefficients

open scoped RealInnerProductSpace

/-- **A chain of large coefficients.** `P 0`, `P 1`, `P 2` are independent, and `A l = b l • P (l + 1) + g l • P (l + 2)` with positive `b l` and `g l`. So the coefficients of `A 0`, `A 1`, `A 2` at `P 0`, `P 1`, `P 2` are the rows `(0, b 0, g 0)`, `(g 1, 0, b 1)`, `(b 2, g 2, 0)`. The tip is `∑ l, c l • P l`. Suppose that:
- `1 ≤ b 0` and `1 ≤ b 1`: `A 0` has a large coefficient at `P 1`, and `A 1` has one at `P 2`.
- `g 1`, `b 2`, `g 2` are less than `1`. The remaining coefficient `g 0`, of `A 0` at `P 2`, can be small or large.
- Let `F = 1` be the plane through `P 0`, `P 2`, `A 2`. Then `1 ≤ F (A 0) ≤ F (A 1)`. In words: `A 0` is in this plane or on its outer side, and `A 1` is at least as far on that side. This is `g 2 ≤ b 0 * (1 - b 2) + g 2 * g 0 ≤ g 2 * (g 1 + b 1)`. The first inequality is always true if `1 ≤ g 0`, and the second one if `g 0 ≤ b 1`.
- One inequality for `b` and `g`. It says that `A 0` is on the inner side of the plane of `P 0`, `A 1`, `A 2`. All other faces follow, and by `TipsOfSixVertices` the conditions on `c` give all possible tips.

Then the solid is locally Rupert. The lengths and the angles are arbitrary. The names of the `P l` can be permuted. If `g 0 < 1`, or `g 0 = 1 < b 1`, then `SixVerticesWithShortChainOfLargeLocally` says more: there can be any number of tips.

An example is `A 0 = P 1 + (9/4) • P 2`, `A 1 = (3/4) • P 0 + 2 • P 2`, `A 2 = (3/4) • P 0 + (3/4) • P 1` with the tip `(P 0 + P 1 + P 2) / 4`, for any independent `P l`. Here `F` is `1`, `1/3`, `1` at `P 0`, `P 1`, `P 2`, so `F (A 0) = 31/12` and `F (A 1) = 11/4`. The coefficient `9/4` is larger than `2`, so this is not one of the simple cases.

Why: Suppose that it is not locally Rupert. Write `D l = ⟪P l, P l⟫`, and `E 0 = ⟪P 1, P 2⟫`, `E 1 = ⟪P 0, P 2⟫`, `E 2 = ⟪P 0, P 1⟫`. If an outline is a quadrilateral, then both ends of its higher diagonal are at least as high as the other two corners. Four views are used.
- In the direction `P 2`, with a small tilt, the outline is `P 0`, `P 2`, `A 0`, `A 2`. The diagonal from `P 0` to `A 0` is the higher one because `1 ≤ F (A 0)`. So `D 2 ≤ E 1` and `g 2 * E 0 ≤ (1 - b 2) * E 1`.
- In the direction `P 0` the outline is `P 0`, `P 1`, `A 0`, `A 1`, and `P 0`, `A 0` are the higher corners. So `b 1 * E 1 ≤ (1 - g 1) * D 0` and `g 1 * D 0 + b 1 * E 1 ≤ b 0 * E 2 + g 0 * E 1`.
- In the direction `P 0 - P 2` the outline is `P 1`, `A 0`, `A 1`, `P 2` and the tip. `A 0` is not lower than `P 1`, and `A 1` is higher than `P 2`. If the tip is lower than `P 1` or `P 2`, then only `A 0` and `A 1` can be peaks. They are neighbors, so the view is unimodal. So the tip is at least as high as `P 1` and `P 2`. This is a lower bound for `c 0`.
- The last direction is `X = A 0 - A 1` if `b 1 ≤ g 0`, and `X = A 0 - A 1 + (b 1 - g 0) • P 2 = b 0 • P 1 - g 1 • P 0` otherwise. The lower bound for `c 0` says that the tip is hidden here. So the outline is a quadrilateral again: `P 1`, `P 2`, `A 1`, `A 2` with the higher diagonal from `P 1` to `A 1`, or `P 0`, `P 1`, `P 2`, `A 1` with the same higher diagonal. In both cases it follows that `A 1` is not lower than `P 0` in the direction `X`.
But the inequalities for `P 2` and `P 0` say that `A 1` is lower than `P 0` in the direction `X` if `g 0 < b 1`. If `b 1 ≤ g 0`, the same is true with "not higher", because of `F (A 0) ≤ F (A 1)`. Then all these inequalities are equalities, so the products of `X` with all `P l` are zero, and `X = 0`. This is false. -/
def SixVerticesWithChainOfLargeCoeffsLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (b g c : Fin 3 → ℝ), LinearIndependent ℝ P → (∀ l, 0 < b l ∧ 0 < g l) → b 0 * b 1 * (1 - b 2) + g 0 * g 2 * (1 - g 1) < b 1 * g 2 → (∀ l, 0 < c l) → ∑ l, c l < 1 →
    1 ≤ b 0 → 1 ≤ b 1 → g 1 < 1 → b 2 < 1 → g 2 < 1 → g 2 ≤ b 0 * (1 - b 2) + g 2 * g 0 → b 0 * (1 - b 2) + g 2 * g 0 ≤ g 2 * (g 1 + b 1) →
    IsLocallyRupert (Finset.univ.image P ∪ Finset.univ.image (fun l => b l • P (l + 1) + g l • P (l + 2)) ∪ {∑ l, c l • P l})

/-- **A short chain of large coefficients: any number of tips.** `P 0`, `P 1`, `P 2` are independent, and `A l = b l • P (l + 1) + g l • P (l + 2)` with positive `b l` and `g l`. Suppose that:
- `1 ≤ b 0` and `1 ≤ b 1`: `A 0` has a large coefficient at `P 1`, and `A 1` has one at `P 2`.
- `g 1`, `b 2`, `g 2` are less than `1`, and `g 0 ≤ 1`. The case `g 0 = b 1 = 1` is excluded.
- `A 0` is in the plane through `P 0`, `P 2`, `A 2` or on its outer side. This is `g 2 ≤ b 0 * (1 - b 2) + g 2 * g 0`.
- One inequality for `b` and `g`. It says that `A 0` is on the inner side of the plane of `P 0`, `A 1`, `A 2`. All other faces follow.

Then the convex hull of the six points is locally Rupert. It stays locally Rupert if more points are added, as many as we like: each of them is a point of this hull, or a point `∑ l, c l • P l` with `0 < c l` and `∑ l, c l < 1`. By `TipsOfSixVertices` the points of the second kind are all possible tips. The lengths and the angles are arbitrary.
For one tip, `SixVerticesWithChainOfLargeCoeffsLocally` contains this, and also a part of the case `1 ≤ g 0`.

An example is `A 0 = P 1 + (3/4) • P 2`, `A 1 = P 2 + P 0 / 2`, `A 2 = (3/4) • P 0 + (3/4) • P 1`, for any independent `P l`. Two tips are `(P 0 + P 1 + P 2) / 4` and `P 0 / 2 + P 1 / 4 + P 2 / 5`.

Why: Suppose that it is not locally Rupert. Only the directions of the `P l` are used, with small tilts, and the tips are hidden there. With the names of `SixVerticesWithChainOfLargeCoeffsLocally`:
- The directions `P 2` and `P 0` give `0 < D 2 ≤ E 1`, `g 2 * E 0 ≤ (1 - b 2) * E 1`, `b 1 * E 1 ≤ (1 - g 1) * D 0` and `g 1 * D 0 + b 1 * E 1 ≤ b 0 * E 2 + g 0 * E 1`.
- In the direction `P 1` the outline is `P 0`, `P 1`, `P 2`, `A 1`. The diagonal from `P 1` to `A 1` is the higher one. So `A 1` is not lower than `P 0`, that is `(1 - g 1) * E 2 ≤ b 1 * E 0`.
These imply `(g 2 * b 1 - g 2 * g 0 * (1 - g 1) - b 0 * b 1 * (1 - b 2)) * E 1 ≤ 0`. But the first factor is positive, because `A 0` is on the inner side of the plane of `P 0`, `A 1`, `A 2`. -/
def SixVerticesWithShortChainOfLargeLocally : Prop :=
  ∀ (P : Fin 3 → ℝ³) (b g : Fin 3 → ℝ) (V : Finset ℝ³), LinearIndependent ℝ P → (∀ l, 0 < b l ∧ 0 < g l) → b 0 * b 1 * (1 - b 2) + g 0 * g 2 * (1 - g 1) < b 1 * g 2 →
    1 ≤ b 0 → 1 ≤ b 1 → g 1 < 1 → b 2 < 1 → g 2 < 1 → g 0 ≤ 1 → (g 0 < 1 ∨ 1 < b 1) → g 2 ≤ b 0 * (1 - b 2) + g 2 * g 0 →
    let A := fun l => b l • P (l + 1) + g l • P (l + 2)
    (∀ l, P l ∈ V) → (∀ l, A l ∈ V) → (∀ v ∈ V, v ∈ convexHull ℝ (Set.range P ∪ Set.range A) ∨ ∃ c : Fin 3 → ℝ, (∀ l, 0 < c l) ∧ ∑ l, c l < 1 ∧ v = ∑ l, c l • P l) → IsLocallyRupert V

end ChainOfLargeCoefficients

section OneWrongSign

open scoped RealInnerProductSpace

/-- **The rows from the quadrilaterals next to the tip.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with the nine faces other than `x 3`, `x 4`, `x 5`. The numbers `q i j` are the coordinates of `x 3`, `x 4`, `x 5` from the tip, in the basis of the
three edges `p j = x j - x 6` at the tip. The faces `x 0`, `x 4`, `x 5` and `x 1`, `x 3`, `x 5` and `x 2`, `x 3`, `x 4` each have one vertex next to the tip. Let `g l` be the normal of the one with `x l`, with `⟨g l, p l⟩ = 1`. The number `n l m` is `⟨g l, p m⟩`. The hypotheses
`n l l = 1` and `∑ m, q j m * n l m = 1` for `j ≠ l` say exactly this, so `n` depends only on `q`. Suppose that the solid is not locally Rupert, that `j`, `k` and `i` are different, and that `n j i` and `n k i` are positive. Let `w = p i - s • p j - t • p k` with `s, t ≥ 0`, where
`w` has no negative product with `g j` and with `g k`. Then `p j` is not above the tip in the direction `w`, and it is not higher than the vertex `x (3 + i)`.

Why: Near such a `w` there are views whose shadow has the four corners `x 6`, `x j`, `x (3 + i)`, `x k`, and there the corners `x 6` and `x (3 + i)` are on one diagonal. A solid which is not locally Rupert has alternating heights at every shadow with four corners. Take the limit. -/
def QuadrilateralRowsNextToTipOfNotLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q n : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ l, n l l = 1) → (∀ l j, j ≠ l → ∑ m, q j m * n l m = 1) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < n j i → 0 < n k i → ∀ (s t : ℝ) (w : ℝ³), 0 ≤ s → 0 ≤ t → 0 ≤ n j i - s - t * n j k → 0 ≤ n k i - s * n k j - t →
      w = (![x 0, x 1, x 2] i - x 6) - s • (![x 0, x 1, x 2] j - x 6) - t • (![x 0, x 1, x 2] k - x 6) →
      ⟪![x 0, x 1, x 2] j - x 6, w⟫ ≤ 0 ∧ ⟪![x 0, x 1, x 2] j - x 6, w⟫ ≤ ⟪![x 3, x 4, x 5] i - x 6, w⟫

/-- **Locally Rupert, by three rows from quadrilaterals next to the tip.** The solid is as in `QuadrilateralRowsNextToTipOfNotLocally`, with all ten faces, and `q i l < 1` for `i ≠ l`. One of the six products `n` off the diagonal may be negative: take `i`, `j`, `k` such that
`n i j` is that one. No condition on `n i j` or `n k j` is needed. Suppose that `n j i`, `n k i`, `n j k`, `n i k` are positive, that `n k i * n j k ≤ n j i` and `n j i * n k j ≤ n k i`, and the last inequality, with `z = min (n i k) (n j k / n j i)`, `A = q k k / (q i k * n k i)`,
`Δ = q k i * z - q i i * A` and `l = (1 - q k j) * z - (1 - q i j) * A`. Then the solid is locally Rupert. The lengths and the angles are arbitrary. So this is a condition on the nine numbers `q` alone. The last inequality holds if `0 ≤ l` and `0 < Δ`.

The sums `q i i + q i j` may all be at least `1`, so `LocallyForTwoCoordinatesWithSumBelowOne` does not contain this. An example is given by the rows `(1/4, 17/20, 4/5)`, `(37/50, 2/5, 16/25)`, `(49/50, 4/5, 1/5)`, with `i = 0`, `j = 1`, `k = 2`; here `n 0 1 < 0`.
For the SeptopertM18 all six products are `17/86`, the other hypotheses hold, and the last inequality fails, because `Δ < 0`.

Why: Suppose that the solid is not locally Rupert. Then the angles at the tip are not acute. Take the rows of `QuadrilateralRowsNextToTipOfNotLocally` at the three directions `p i - n k i • p k`, `p k - z • p i` and `p i - n j i • p j`. A combination with positive factors
of the three rows has no terms with the squared lengths of `p j`, `p k`. The product of `p i`, `p k` cancels too. The altitudes in the face with the edges to `x i` and `x k` bound the product of `p i`, `p j` by the squared length of `p i` (`AltitudeBelowOneAtAnyMetric`).
With the last inequality the combination is negative. -/
def LocallyForThreeQuadrilateralRowsAtTip : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q n : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) → (∀ l, n l l = 1) → (∀ l j, j ≠ l → ∑ m, q j m * n l m = 1) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < n j i → 0 < n k i → 0 < n j k → 0 < n i k → n k i * n j k ≤ n j i → n j i * n k j ≤ n k i →
      ∀ z A Δ l : ℝ, z = min (n i k) (n j k / n j i) → A = q k k / (q i k * n k i) → Δ = q k i * z - q i i * A → l = (1 - q k j) * z - (1 - q i j) * A →
      max 0 (-l) * min ((q i i + q i k - 1) / q i j) ((q k i + q k k - 1) / q k j) < Δ → IsLocallyRupert (Finset.univ.image x)

/-- The inequalities for the multiplier `B` and the triple `(α, β, γ)` in `OneSplitForOneWrongSign`. The letters are `r = q j i`, `d = q j j`, `e = q j k`, `l = q k i`, `s = q k j`, `t = q k k`. -/
noncomputable def OneSplitTest (r d e l s t τ μ L b α β γ B : ℝ) : Prop :=
  let A := (γ * μ + B * t) / (L * e)
  let N := -α + β * τ + B * b * (1 - s) - A * (1 - r)
  0 ≤ B ∧ 0 ≤ A ∧ α * τ ≤ b * l * B ∧ 0 ≤ -α * μ - γ * τ + B * (l - b * t) + A * (1 - r) * L ∧ 0 ≤ γ - β * μ - B * (1 - s) + A * (e - L * d) ∧
    0 < β - A * d ∧ 0 < β - A * d + (t + s - 1) / l * N

/-- **A pentagon view for the type of the Septopert.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. Let `p l = x l - x 6` and `x (3 + l) - x 6 = ∑ m, q l m • p m`, and let `i`, `j`, `k` be different. The view is along
`u = p j - τ • p i + μ • p k`, where `(1 - q k i) / q k j ≤ τ ≤ 1` and `μ (q k i + q k j - 1) = q k k (1 - τ)`. Suppose that the outer normals of the faces `G j`, `G k` next to the tip and of the face away from the tip have a positive product with `u`, and that `G i` does not.
If the height of `x j` over the tip is positive and the heights of `x k`, `x (3 + j)`, `x (3 + k)` increase, then the solid is locally Rupert. The lengths and the angles are arbitrary.

Why: The outline has the corners `x j`, `x (3 + k)`, `x (3 + j)`, `x k`, `x 6`, and the heights are unimodal. -/
def ViewNextToAnEdgeForOneWrongSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ (i j k : Fin 3),
    i ≠ j →
    j ≠ k →
    i ≠ k →
    q k i < 1 →
    ∀ (τ μ : ℝ),
    1 - q k i ≤ τ * q k j →
    τ ≤ 1 →
    μ * (q k i + q k j - 1) = q k k * (1 - τ) →
    ∀ (u : ℝ³),
    u = (![x 0, x 1, x 2] j - x 6) - τ • (![x 0, x 1, x 2] i - x 6) + μ • (![x 0, x 1, x 2] k - x 6) →
    ∀ (G : Fin 3 → ℝ³),
    (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) →
    ∀ (h : ℝ³),
    IsOuterNormal x {3, 4, 5} h →
    ⟪G i, u⟫ ≤ 0 →
    0 < ⟪G j, u⟫ →
    0 < ⟪G k, u⟫ →
    0 < ⟪h, u⟫ →
    0 < ⟪![x 0, x 1, x 2] j - x 6, u⟫ →
    ⟪![x 0, x 1, x 2] k - x 6, u⟫ < ⟪![x 3, x 4, x 5] j - x 6, u⟫ →
    ⟪![x 3, x 4, x 5] j - x 6, u⟫ < ⟪![x 3, x 4, x 5] k - x 6, u⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **The view along an edge from the base to the cap.** The solid is as in `ViewNextToAnEdgeForOneWrongSign`, and `u = x (3 + k) - x i`, which is the end `τ = (1 - q k i) / q k j` of the interval. Then the only condition on the normals is that the normal of the face with only `x k`
does not have a positive product with `p i`, and the only conditions on the coordinates are `q k i < 1` and `q j k < 1`. -/
def ViewAlongAnEdgeForOneWrongSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ (i j k : Fin 3),
    i ≠ j →
    j ≠ k →
    i ≠ k →
    q k i < 1 →
    q j k < 1 →
    ∀ (m : ℝ³),
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) m →
    ⟪m, ![x 0, x 1, x 2] i - x 6⟫ ≤ 0 →
    ∀ (u : ℝ³),
    u = ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i →
    0 < ⟪![x 0, x 1, x 2] j - x 6, u⟫ →
    ⟪![x 0, x 1, x 2] k - x 6, u⟫ < ⟪![x 3, x 4, x 5] j - x 6, u⟫ →
    ⟪![x 3, x 4, x 5] j - x 6, u⟫ < ⟪![x 3, x 4, x 5] k - x 6, u⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **The row of a quadrilateral view.** The solid is as in `ViewNextToAnEdgeForOneWrongSign` (the face away from the tip is not needed). It is not locally Rupert, `a`, `b`, `c` are different, and `u = p a - s • p c` with `0 < s`. If the normals of the faces with only `x b` and only `x c`
have a positive product with `p a` and a nonnegative product with `u`, then in the direction `u` the vertex `x b` is not higher than `x (3 + a)` and not higher than the tip.

Why: In the views `p a - e • p b - f • p c` next to `u`, the outline is the quadrilateral `x 6`, `x b`, `x (3 + a)`, `x c`, and the heights must alternate. -/
def RowOfAQuadrilateralView : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ (a b c : Fin 3),
    a ≠ b →
    b ≠ c →
    a ≠ c →
    ∀ (s : ℝ),
    0 < s →
    ∀ (G : Fin 3 → ℝ³),
    (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) →
    0 < ⟪G b, ![x 0, x 1, x 2] a - x 6⟫ →
    0 < ⟪G c, ![x 0, x 1, x 2] a - x 6⟫ →
    ∀ (u : ℝ³),
    u = (![x 0, x 1, x 2] a - x 6) - s • (![x 0, x 1, x 2] c - x 6) →
    0 ≤ ⟪G b, u⟫ →
    0 ≤ ⟪G c, u⟫ →
    ⟪![x 0, x 1, x 2] b - x 6, u⟫ ≤ ⟪![x 3, x 4, x 5] a - x 6, u⟫ ∧ ⟪![x 0, x 1, x 2] b - x 6, u⟫ ≤ 0

/-- **One split.** The solid is as in `ViewNextToAnEdgeForOneWrongSign`, with `q i l < 1` for `i ≠ l`. Let `n l m` be the product of the normal `G l` with `p m`, normalized by `n l l = 1`. Suppose `n k i ≤ 0 < n j k` and take `L`, `b` as stated. The view is
`p j - τ • p i + μ • p k`. If there are multipliers `B₁`, `B₂` that pass `OneSplitTest` for the two triples, then the solid is locally Rupert. The lengths and the angles are arbitrary: the tests are linear inequalities in `B`.

Why: The rows of two quadrilateral views and of one altitude give nonnegative functions of the Gram matrix of `p`. The tests say that these and the signs of its entries prove that the heights of `x k`, `x (3 + j)`, `x (3 + k)` increase in the view. The height of `x j` is positive. -/
def OneSplitForOneWrongSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3),
    i ≠ j →
    j ≠ k →
    i ≠ k →
    ∀ (G : Fin 3 → ℝ³),
    (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) →
    ∀ (n : Fin 3 → Fin 3 → ℝ),
    (∀ l m, n l m = ⟪G l, ![x 0, x 1, x 2] m - x 6⟫) →
    (∀ l, n l l = 1) →
    n k i ≤ 0 →
    0 < n j k →
    ∀ (L b : ℝ),
    0 < L →
    L ≤ n k j →
    L * n i k ≤ n i j →
    0 < b →
    b ≤ n i k →
    b * n j i ≤ n j k →
    ∀ (τ μ : ℝ),
    1 - q k i ≤ τ * q k j →
    τ ≤ 1 →
    μ * (q k i + q k j - 1) = q k k * (1 - τ) →
    ∀ (h : ℝ³),
    IsOuterNormal x {3, 4, 5} h →
    0 < ⟪h, (![x 0, x 1, x 2] j - x 6) - τ • (![x 0, x 1, x 2] i - x 6) + μ • (![x 0, x 1, x 2] k - x 6)⟫ →
    ∀ (B₁ B₂ : ℝ),
    OneSplitTest (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) τ μ L b (q j i) (q j j) (1 - q j k) B₁ →
    OneSplitTest (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) τ μ L b (q k i - q j i) (q k j - q j j) (q j k - q k k) B₂ →
    IsLocallyRupert (Finset.univ.image x)

/-- **One split, for the view along the edge from `x i` to `x (3 + k)`.** This is `OneSplitForOneWrongSign` at `τ = (1 - q k i) / q k j`. No condition on the face away from the tip is needed. -/
def OneSplitAlongAnEdgeForOneWrongSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3),
    i ≠ j →
    j ≠ k →
    i ≠ k →
    ∀ (G : Fin 3 → ℝ³),
    (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) →
    ∀ (n : Fin 3 → Fin 3 → ℝ),
    (∀ l m, n l m = ⟪G l, ![x 0, x 1, x 2] m - x 6⟫) →
    (∀ l, n l l = 1) →
    n k i ≤ 0 →
    0 < n j k →
    ∀ (L b : ℝ),
    0 < L →
    L ≤ n k j →
    L * n i k ≤ n i j →
    0 < b →
    b ≤ n i k →
    b * n j i ≤ n j k →
    ∀ (B₁ B₂ : ℝ),
    OneSplitTest (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) ((1 - q k i) / q k j) (q k k / q k j) L b (q j i) (q j j) (1 - q j k) B₁ →
    OneSplitTest (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) ((1 - q k i) / q k j) (q k k / q k j) L b (q k i - q j i) (q k j - q j j) (q j k - q k k) B₂ →
    IsLocallyRupert (Finset.univ.image x)

/-- **One quadrilateral, the first test for the type of the Septopert.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces, and `q i l < 1` for `i ≠ l`. Let `p l = x l - x 6` and
`x (3 + l) - x 6 = ∑ m, q l m • p m`, and let `i`, `j`, `k` be different. Let `n l m` be the product of the normal `G l` of the face next to the tip that contains only `x l` of `x 0`, `x 1`, `x 2` with `p m`, normalized by `n l l = 1`.
Suppose `0 < n j k`, take `0 < B ≤ n i k` with `B * n j i ≤ n j k`, and let `g` be one of two quotients of the coordinates, with the guard that belongs to it. If `L = c j - c k * g` is not negative and the last inequality holds, then
the solid is locally Rupert. Here `c l` is the piercing number of `x (3 + l)`. The lengths and the angles are arbitrary, and no view has to be found.

Why: If the solid is not locally Rupert, then one quadrilateral view, two views through two piercing points and two views next to altitudes give inequalities for the Gram matrix of `p`. Its entries off the diagonal are not positive. A combination of the inequalities with the signs of the entries is impossible. -/
def OneQuadrilateralForOneWrongSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (G : Fin 3 → ℝ³), (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) →
    ∀ (n : Fin 3 → Fin 3 → ℝ), (∀ l m, n l m = ⟪G l, ![x 0, x 1, x 2] m - x 6⟫) → (∀ l, n l l = 1) →
    ∀ (R c : Fin 3 → ℝ), (∀ l, R l = ∑ m, q l m - 1) → (∀ l, c l = q l l / R l) →
    ∀ (B : ℝ), 0 < B → B ≤ n i k → B * n j i ≤ n j k →
    0 < n j k →
    ∀ (a D A P N : ℝ), a = 1 - c j - c k → D = (q k k + q k i - 1) / q k j → A = B * q k i - R k * a →
    P = B * (1 - q k j) + R k * c j → N = 1 - q k j + R k * c j →
    ∀ (g : ℝ), (0 < n i j ∧ g = (q j j + q j i - 1) / q j k) ∨ (0 < n j i ∧ g = (q i i + q i j - 1) / q i k) →
    ∀ (L : ℝ), L = c j - c k * g → 0 ≤ L →
    0 < L * A - N * g * a + min 0 (L * P - N * g * (a - c j)) * D →
    IsLocallyRupert (Finset.univ.image x)

/-- **One quadrilateral, the second test for the type of the Septopert.** The solid and the letters are as in `OneQuadrilateralForOneWrongSign`. Suppose that `0 < n j k` and `0 < n i j`, that `w = c k - D * c j` is not negative, and that the last inequality holds. Then the solid is locally Rupert.

Why: The same quadrilateral view and the same view through two piercing points. The second altitude row bounds `V` by a multiple of `X`, and it is `W`, not `V`, that is bounded by the first one. -/
def OneQuadrilateralSecondTestOneSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (G : Fin 3 → ℝ³), (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) →
    ∀ (n : Fin 3 → Fin 3 → ℝ), (∀ l m, n l m = ⟪G l, ![x 0, x 1, x 2] m - x 6⟫) → (∀ l, n l l = 1) →
    ∀ (R c : Fin 3 → ℝ), (∀ l, R l = ∑ m, q l m - 1) → (∀ l, c l = q l l / R l) →
    ∀ (B : ℝ), 0 < B → B ≤ n i k → B * n j i ≤ n j k →
    0 < n j k → 0 < n i j →
    ∀ (a D A P N : ℝ), a = 1 - c j - c k → D = (q k k + q k i - 1) / q k j → A = B * q k i - R k * a →
    P = B * (1 - q k j) + R k * c j → N = 1 - q k j + R k * c j →
    ∀ (E Q w : ℝ), E = (q j j + q j i - 1) / q j k → Q = 1 - q k j + q k k * (1 - B) + R k * c j → w = c k - D * c j → 0 ≤ w →
    0 < w * A - N * D * a + min 0 (w * Q - N * D * (a - c k)) * E →
    IsLocallyRupert (Finset.univ.image x)

/-- **Ten rows next to an edge, for the type of the Septopert.** The solid and the letters are as in `OneQuadrilateralForOneWrongSign`, and the view is as in `ViewNextToAnEdgeForOneWrongSign`: along `u = p j - τ • p i + μ • p k`, with the signs of the four normals on `u` as there.
The numbers `L`, `B`, `M` belong to three quadrilateral views. Let `X`, `Y`, `Z` be squares of lengths and `-U`, `-V`, `-W` products of the edges at the tip. Suppose that for all positive `X`, `Y`, `Z` and all nonnegative `U`, `V`, `W` that satisfy the ten rows, the two expressions are positive.
They are the differences of the heights of `x (3 + j)` and `x k`, and of `x (3 + k)` and `x (3 + j)`. Then the solid is locally Rupert. The hypothesis is a statement about two linear functions on a cone, so multipliers of the rows prove it.

Why: If the solid is not locally Rupert, then the Gram matrix of `p` satisfies the ten rows: three altitudes, three views through two piercing points and four inequalities from quadrilateral views. So the heights increase from `x k` over `x (3 + j)` to `x (3 + k)`. The height of `x j` over the tip is positive. -/
def TenRowsNextToAnEdgeForOneWrongSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (G : Fin 3 → ℝ³), (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) →
    ∀ (n : Fin 3 → Fin 3 → ℝ), (∀ l m, n l m = ⟪G l, ![x 0, x 1, x 2] m - x 6⟫) → (∀ l, n l l = 1) →
    ∀ (R c : Fin 3 → ℝ), (∀ l, R l = ∑ m, q l m - 1) → (∀ l, c l = q l l / R l) →
    ∀ (B : ℝ), 0 < B → B ≤ n i k → B * n j i ≤ n j k →
    ∀ (L : ℝ), 0 < L → L ≤ n k j → L * n i k ≤ n i j →
    ∀ (M : ℝ), 0 < M → M ≤ n j k → M * n i j ≤ n i k →
    ∀ (τ μ : ℝ), 1 - q k i ≤ τ * q k j → τ ≤ 1 → μ * (q k i + q k j - 1) = q k k * (1 - τ) →
    ∀ (u : ℝ³), u = (![x 0, x 1, x 2] j - x 6) - τ • (![x 0, x 1, x 2] i - x 6) + μ • (![x 0, x 1, x 2] k - x 6) →
    ∀ (h : ℝ³), IsOuterNormal x {3, 4, 5} h →
    ⟪G i, u⟫ ≤ 0 → 0 < ⟪G j, u⟫ → 0 < ⟪G k, u⟫ → 0 < ⟪h, u⟫ →
    ∀ (E D C : ℝ), E = (q j j + q j i - 1) / q j k → D = (q k k + q k i - 1) / q k j → C = (q k k + q k j - 1) / q k i →
    (∀ X Y Z U V W : ℝ, 0 < X → 0 < Y → 0 < Z → 0 ≤ U → 0 ≤ V → 0 ≤ W →
      0 ≤ E * X - V →
      0 ≤ D * X - U →
      0 ≤ C * Y - U →
      0 ≤ (1 - c i - c k) * Y - c i * X - (c i - (1 - c i - c k)) * U + c k * V - c k * W →
      0 ≤ (1 - c j - c k) * X - c j * U + (1 - c j - c k - c k) * V + c j * W - c k * Z →
      0 ≤ q j j * Y - L * q j k * Z + (1 - q j i) * U - (1 - q j i) * L * V - (q j k - L * q j j) * W →
      0 ≤ q k k * Z - B * q k i * X - B * (1 - q k j) * U - (q k i - B * q k k) * V + (1 - q k j) * W →
      0 ≤ V - M * U →
      0 ≤ U - L * V →
      0 ≤ W - B * U →
      0 < q j j * Y - (1 - q j k) * μ * Z - q j i * τ * X + (q j j * τ - q j i) * U - (q j i * μ + (1 - q j k) * τ) * V + (1 - q j k - q j j * μ) * W ∧
      0 < (q k j - q j j) * Y - (q j k - q k k) * μ * Z - (q k i - q j i) * τ * X + ((q k j - q j j) * τ - (q k i - q j i)) * U
        - ((q k i - q j i) * μ + (q j k - q k k) * τ) * V + (q j k - q k k - (q k j - q j j) * μ) * W) →
    IsLocallyRupert (Finset.univ.image x)

/-- **A second pentagon view for the type of the Septopert.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. Let `p l = x l - x 6` and `x (3 + l) - x 6 = ∑ m, q l m • p m`, and let `i`, `j`, `k` be different. The view is along the edge direction
`u = x (3 + j) - x k`. Suppose that `q j k < 1 ≤ q j j + q j k`, and that the normal `g` of the face next to the tip with only `x j` of `x 0`, `x 1`, `x 2`, normalized by `⟨g, p j⟩ = 1`, has `0 ≤ ⟨g, p i⟩`. If the height of `x i` over the tip is positive and the heights of `x j`, `x (3 + i)`, `x (3 + j)` increase, then the
solid is locally Rupert. The lengths and the angles are arbitrary.

Why: Tilt the view such that the faces `x 0`, `x 2`, `x 4`, numbered for `i = 0`, `j = 1`, `k = 2`, and `x 2`, `x 3`, `x 4` are hidden. The outline has the corners `x 6`, `x j`, `x (3 + i)`, `x (3 + j)`, `x i`, and the heights are unimodal. -/
def SecondViewAlongAnEdgeForOneWrongSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ (i j k : Fin 3),
    i ≠ j →
    j ≠ k →
    i ≠ k →
    q j k < 1 →
    1 ≤ q j j + q j k →
    ∀ (g : ℝ³),
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) g →
    ⟪g, ![x 0, x 1, x 2] j - x 6⟫ = 1 →
    0 ≤ ⟪g, ![x 0, x 1, x 2] i - x 6⟫ →
    ∀ (u : ℝ³),
    u = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k →
    0 < ⟪![x 0, x 1, x 2] i - x 6, u⟫ →
    ⟪![x 0, x 1, x 2] j - x 6, u⟫ < ⟪![x 3, x 4, x 5] i - x 6, u⟫ →
    ⟪![x 3, x 4, x 5] i - x 6, u⟫ < ⟪![x 3, x 4, x 5] j - x 6, u⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **A third pentagon view for the type of the Septopert.** The solid and the letters are as in `SecondViewAlongAnEdgeForOneWrongSign`, and the view is along the edge direction `u = x (3 + j) - x i`. Suppose that `q j i < 1 ≤ q j j + q j i`, and that `0 ≤ ⟨g, p k⟩`. If the height of `x k` over the tip is positive and the heights of
`x j`, `x (3 + k)`, `x (3 + j)` increase, then the solid is locally Rupert. The lengths and the angles are arbitrary.

Why: Tilt the view such that the faces `x 0`, `x 2`, `x 4` and `x 0`, `x 4`, `x 5`, numbered for `i = 0`, `j = 1`, `k = 2`, are hidden. The outline has the corners `x 6`, `x k`, `x (3 + j)`, `x (3 + k)`, `x j`, and the heights are unimodal. -/
def ThirdViewAlongAnEdgeForOneWrongSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ (i j k : Fin 3),
    i ≠ j →
    j ≠ k →
    i ≠ k →
    q j i < 1 →
    1 ≤ q j j + q j i →
    ∀ (g : ℝ³),
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) g →
    ⟪g, ![x 0, x 1, x 2] j - x 6⟫ = 1 →
    0 ≤ ⟪g, ![x 0, x 1, x 2] k - x 6⟫ →
    ∀ (u : ℝ³),
    u = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i →
    0 < ⟪![x 0, x 1, x 2] k - x 6, u⟫ →
    ⟪![x 0, x 1, x 2] j - x 6, u⟫ < ⟪![x 3, x 4, x 5] k - x 6, u⟫ →
    ⟪![x 3, x 4, x 5] k - x 6, u⟫ < ⟪![x 3, x 4, x 5] j - x 6, u⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **Three edge directions for the type of the Septopert.** The solid and the letters are as in `SecondViewAlongAnEdgeForOneWrongSign`. Let `n l m` be the product of the normal `G l` with `p m`, normalized by `n l l = 1`, and let `W = x (3 + k) - x i`, `V = x (3 + j) - x k`, `U = x (3 + j) - x i`.
The solid is locally Rupert if one of these three holds, each with its own conditions: In the direction `W` the height of `x j` over the tip is positive and the heights of `x k`, `x (3 + j)`, `x (3 + k)` increase. In the direction `V` the height of `x i` is positive and the heights of `x j`, `x (3 + i)`, `x (3 + j)` increase. In the direction `U` the height of `x k` is positive and the heights of `x j`, `x (3 + k)`, `x (3 + j)` increase.
The main case is `n k i ≤ 0` with the other five products positive.

Why: These are `ViewAlongAnEdgeForOneWrongSign`, `SecondViewAlongAnEdgeForOneWrongSign` and `ThirdViewAlongAnEdgeForOneWrongSign`. -/
def ThreeViewsAlongEdgesForOneWrongSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ (i j k : Fin 3),
    i ≠ j →
    j ≠ k →
    i ≠ k →
    ∀ (G : Fin 3 → ℝ³),
    (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) →
    ∀ (n : Fin 3 → Fin 3 → ℝ),
    (∀ l m, n l m = ⟪G l, ![x 0, x 1, x 2] m - x 6⟫) →
    (∀ l, n l l = 1) →
    ∀ (W V U : ℝ³),
    W = ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i →
    V = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k →
    U = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i →
    (q k i < 1 ∧ q j k < 1 ∧ n k i ≤ 0 ∧ 0 < ⟪![x 0, x 1, x 2] j - x 6, W⟫ ∧ ⟪![x 0, x 1, x 2] k - x 6, W⟫ < ⟪![x 3, x 4, x 5] j - x 6, W⟫ ∧
        ⟪![x 3, x 4, x 5] j - x 6, W⟫ < ⟪![x 3, x 4, x 5] k - x 6, W⟫) ∨
      (q j k < 1 ∧ 1 ≤ q j j + q j k ∧ 0 ≤ n j i ∧ 0 < ⟪![x 0, x 1, x 2] i - x 6, V⟫ ∧ ⟪![x 0, x 1, x 2] j - x 6, V⟫ < ⟪![x 3, x 4, x 5] i - x 6, V⟫ ∧
        ⟪![x 3, x 4, x 5] i - x 6, V⟫ < ⟪![x 3, x 4, x 5] j - x 6, V⟫) ∨
      (q j i < 1 ∧ 1 ≤ q j j + q j i ∧ 0 ≤ n j k ∧ 0 < ⟪![x 0, x 1, x 2] k - x 6, U⟫ ∧ ⟪![x 0, x 1, x 2] j - x 6, U⟫ < ⟪![x 3, x 4, x 5] k - x 6, U⟫ ∧
        ⟪![x 3, x 4, x 5] k - x 6, U⟫ < ⟪![x 3, x 4, x 5] j - x 6, U⟫) →
    IsLocallyRupert (Finset.univ.image x)

/-- **The height of a vertex next to the tip at a directed corner.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. Let `p l = x l - x 6` and `x (3 +
l) - x 6 = ∑ m, q l m • p m`, with `q i l < 1` for `i ≠ l`, and let
`i`, `j`, `k` be different. If the solid is not locally Rupert, then the height of `p j` over the tip is positive in the direction from `x i` to `x (3 + k)`. No condition on the products of the
normals with the edges at the tip is needed, and the lengths and the angles are arbitrary.

Why: The angles at the tip are not acute (`NoAcuteAngleAtTipOfNotLocally`). The side of the base at the foot of an altitude (`PiercingNumberAndSideBelowOne`) bounds
the squared length of `p k`, and then the Cauchy-Schwarz inequality for `p j` and `p k` gives the claim. -/
def HeightAtDirectedCornerOfNotLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    0 < ⟪![x 0, x 1, x 2] j - x 6, ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i⟫

/-- **The view at a directed corner.** The solid and the letters are as in `HeightAtDirectedCornerOfNotLocally`. Let `m`, `o`, `r` be
different, let `g` be an outer normal of the face with only `x m` among `x 0`, `x 1`, `x 2`, and let `v = x (3 + m) - x o`. Suppose that `⟪g, v⟫ > 0`, that is,
the face behind the corner is seen from the front. If in the direction `v` the heights of `x m`, `x (3 + r)`, `x (3 + m)` increase, then the solid is locally
Rupert. The lengths and the angles are arbitrary.

The condition on `g` follows from signs: Let `n l = ⟪g, x l - x 6⟫`. It holds if `n o ≤ 0`, and also if `0 ≤ n r` and `1 ≤ q m m + q m o`
(`MinimalityExtra.DirectedCorners.guard_of_signs`, which uses `q m o < 1` and `q r m < 1`). Why: `x m` is on the face of `g`, so
`⟪g, v⟫ = q m m * n m + q m r * n r - (1 - q m o) * n o`, where `n o < n m`, `0 < n m` and `q m o < 1`. In the first case all terms are nonnegative and the first is positive. In the second
case `x (3 + r)` is on the face too, and `⟪g, v⟫ ≥ (1 - q m o) * (n m - n o)`.

Why the solid is locally Rupert: These are two of the views in `ThreeViewsAlongEdgesForOneWrongSign`. There the height of `p r` also has to be positive, and by
`HeightAtDirectedCornerOfNotLocally` it is, if the solid is not locally Rupert. -/
def LocallyRupertForAViewAtADirectedCorner : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (m o r : Fin 3), m ≠ o → m ≠ r → o ≠ r →
    ∀ (g : ℝ³),
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] m) g →
    ∀ (v : ℝ³),
    v = ![x 3, x 4, x 5] m - ![x 0, x 1, x 2] o →
    0 < ⟪g, v⟫ →
    ⟪![x 0, x 1, x 2] m - x 6, v⟫ < ⟪![x 3, x 4, x 5] r - x 6, v⟫ →
    ⟪![x 3, x 4, x 5] r - x 6, v⟫ < ⟪![x 3, x 4, x 5] m - x 6, v⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **The pentagon at a vertex of the cap, for the type of the Septopert with one wrong sign.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with the nine faces other than `x
3`, `x 4`, `x 5`. Let `p l = x l - x 6` and
`x (3 + l) - x 6 = ∑ m, q l m • p m`, let `i`, `j`, `k` be different, and let `V = x (3 + j) - x k`. Suppose that `q i k < 1`, `q j k < 1` and `1 ≤ q j j + q j k`, that the normal `H` of the face with only `x
k` next to the tip has a negative product with `p i`, and that the normal `G`
of the face with only `x j` has a positive product with `V`. If in the direction `V` the height of `x (3 + j)` over the tip is positive, and `x i` is higher than `x (3 + j)`, while `x j` and `x (3 + i)` are
lower than `x (3 + j)`, then the solid is locally Rupert. The lengths and the angles are arbitrary.

Why: At the views along `V - t • p k` with a small `t > 0`, the outline is the pentagon `x 6`, `x i`, `x (3 + j)`, `x (3 + i)`, `x j`, and `x k`, `x (3 + k)` are inside. A small rotation and translation moves
all five corners strictly into the outline. The rotation is chosen so
that the velocity on the screen is a shear along the heights. -/
def ShearInThePentagonForOneWrongSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → q i k < 1 → q j k < 1 → 1 ≤ q j j + q j k →
    ∀ (G H : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) G → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) H →
    ⟪H, ![x 0, x 1, x 2] i - x 6⟫ < 0 →
    ∀ V : ℝ³, V = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k → 0 < ⟪G, V⟫ →
    ⟪![x 3, x 4, x 5] j - x 6, V⟫ < ⟪![x 0, x 1, x 2] i - x 6, V⟫ →
    0 < ⟪![x 3, x 4, x 5] j - x 6, V⟫ →
    ⟪![x 0, x 1, x 2] j - x 6, V⟫ < ⟪![x 3, x 4, x 5] j - x 6, V⟫ →
    ⟪![x 3, x 4, x 5] i - x 6, V⟫ < ⟪![x 3, x 4, x 5] j - x 6, V⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **A sweep of views from an edge direction, for the type of the Septopert with one wrong sign.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces.
Let `p l = x l - x 6` and `x (3 + l) - x 6 = ∑ m, q l m • p m`, with `q l m < 1` for `l ≠ m`. Let `i`, `j`, `k` be different, with `1 ≤ q j j + q j k`, let `F`, `G`, `K` be the normals of the faces with
only `x i`, `x j`, `x k` next to the tip, and `h` the normal of the face `x 3`, `x 4`, `x 5`. The product of `K` with `p i` is negative (the wrong sign), the products of `F` with `p j`, `p k`, of `G` with
`p i`, `p k`, of `K` with `p j`, and of `h` with `p i` have the signs stated. Let `V = x (3 + j) - x k`. If in the direction `V` the vertex `x (3 + j)` is higher than `x j`, and either `x (3 + i)` is not
higher than `x j` or `(q i i + q i j - 1) / q i k ≤ (q j i + q j j - 1) / q j k`, then the solid is locally Rupert. The lengths and the angles are arbitrary.

Why: Unlike `ShearInThePentagonForOneWrongSign`, `x i` need not be higher than `x (3 + j)` in the direction `V`. If it is not, move the view from `V` towards `V + z • (p i - p k)`. The outline stays the
pentagon `x 6`, `x i`, `x (3 + j)`, `x (3 + i)`, `x j` until the side from `x (3 + j)` to `x (3 + i)` of the shadow is parallel to the side from `x 6` to `x i`. Either `x (3 + j)` becomes lower than
`x i` on the way, and then the same shear along the heights works, or another velocity field works next to the end. If `x (3 + i)` is higher than `x j`, the order of the quotients gives the view at a
directed corner (`LocallyRupertForAViewAtADirectedCorner`). -/
def SweepFromAnEdgeForOneWrongSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → 1 ≤ q j j + q j k →
    ∀ (F G K h : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) F → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) G →
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) K → IsOuterNormal x {3, 4, 5} h →
    0 < ⟪F, ![x 0, x 1, x 2] j - x 6⟫ → 0 ≤ ⟪F, ![x 0, x 1, x 2] k - x 6⟫ → 0 ≤ ⟪G, ![x 0, x 1, x 2] i - x 6⟫ → 0 ≤ ⟪G, ![x 0, x 1, x 2] k - x 6⟫ →
    0 < ⟪K, ![x 0, x 1, x 2] j - x 6⟫ → ⟪K, ![x 0, x 1, x 2] i - x 6⟫ < 0 → 0 ≤ ⟪h, ![x 0, x 1, x 2] i - x 6⟫ →
    ∀ V : ℝ³, V = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k →
    ⟪![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j, V⟫ ≤ 0 ∨ (q i i + q i j - 1) / q i k ≤ (q j i + q j j - 1) / q j k →
    0 < ⟪![x 3, x 4, x 5] j - ![x 0, x 1, x 2] j, V⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **The exchange of two heights across the wrong sign.** The solid is as in `ShearInThePentagonForOneWrongSign`, with all ten faces and `q l m < 1` for `l ≠ m`, and it is not locally Rupert. Suppose that the
normal `G` of the face with only `x i` next to the tip has no negative
product with `p k`. If `x (3 + k)` is not higher than `x i` in the direction `V = x (3 + j) - x k`, then `x (3 + j)` is lower than `x i`.

Why: `x (3 + j) - x i` is a combination, with positive factors, of `x (3 + k) - x i` and `p k - ⟪G, p k⟫ / ⟪G, p i⟫ • p i`. The second one has a negative height, because the height of `p i` is positive and the
one of `p k` is negative. -/
def ExchangeAcrossTheWrongSign : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    ∀ (G : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) G → 0 ≤ ⟪G, ![x 0, x 1, x 2] k - x 6⟫ →
    ∀ V : ℝ³, V = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k →
    ⟪![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i, V⟫ ≤ 0 → ⟪![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i, V⟫ < 0

/-- **Locally Rupert, for one wrong sign and two heights which do not increase.** The solid is as in `ExchangeAcrossTheWrongSign`, the signs and `V` are as in `ShearInThePentagonForOneWrongSign`, and `⟪G, p k⟫
≥ 0` for the normal `G` of the face with only `x i`. If `x (3 + j)` has a
positive height over the tip and is higher than `x j`, while `x (3 + k)` is not higher than `x i` and `x (3 + i)` is not higher than `x j`, then the solid is locally Rupert.

Why: By `ExchangeAcrossTheWrongSign` the vertex `x i` is higher than `x (3 + j)`. Then use `ShearInThePentagonForOneWrongSign`. -/
def LocallyOneSignAndTwoLevelHeights : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    (∀ i l, i ≠ l → q i l < 1) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → 1 ≤ q j j + q j k →
    ∀ (F G H : ℝ³), IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) F → IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) G →
    IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) H →
    0 ≤ ⟪F, ![x 0, x 1, x 2] k - x 6⟫ → ⟪H, ![x 0, x 1, x 2] i - x 6⟫ < 0 →
    ∀ V : ℝ³, V = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k → 0 < ⟪G, V⟫ →
    ⟪![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i, V⟫ ≤ 0 →
    ⟪![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j, V⟫ ≤ 0 →
    0 < ⟪![x 3, x 4, x 5] j - x 6, V⟫ →
    0 < ⟪![x 3, x 4, x 5] j - ![x 0, x 1, x 2] j, V⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **A pivot motion in a quadrilateral.** The tip is `x 6`, and `x 0`, `x 1`, `x 2` are the other vertices of an octahedron with the cap on the face `x 0`, `x 1`, `x 2`; `p l = x l - x 6` and
`x (3 + l) - x 6 = ∑ m, q l m • p m`. Let `p i`, `p j`, `p k` be independent (so `i`, `j`, `k` are different), and let `t > 0`. The view is next to `U = t • p i + p j`. There the vertices `x i`, `x k`, `x (3 + i)`,
`x j` are meant to be the corners of the outline, and the other three points are inside it. No faces and no signs are assumed.

The first conditions say that `0 < q i k < 1`, that the four corners form a convex quadrilateral (`q i i < t * (q i j + q i k - 1)`), and that `x (3 + j)` and `x (3 + k)` are strictly inside its four
sides. The last ones are on the metric: with `A = p i - p j`, `B = p i - p k`, `C = x i - x (3 + i)`, the heights `⟪A, U⟫` and `⟪B, U⟫` are positive, and three inequalities for the velocities at the corners hold.

Why: rotate and translate so that the velocity on the screen is affine in the height and the position, points from the side `x j`, `x i` into the quadrilateral and from the side `x i`, `x k` too; the three
inequalities say that it also points inward on the two other sides. -/
def PivotInAQuadrilateral : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ l, ![x 3, x 4, x 5] l - x 6 = ∑ m, q l m • (![x 0, x 1, x 2] m - x 6)) →
    ∀ (i j k : Fin 3),
    det3 (![x 0, x 1, x 2] i - x 6) (![x 0, x 1, x 2] j - x 6) (![x 0, x 1, x 2] k - x 6) ≠ 0 →
    ∀ t : ℝ, 0 < t → 0 < q i k → q i k < 1 → q i i < t * (q i j + q i k - 1) →
    (∀ l, l = j ∨ l = k → 0 < q l k ∧ (q l i - t * q l j) + q l k < 1 ∧
      (t * q i j - q i i) * (q l k - 1) < (q l i - t * q l j) * (1 - q i k) ∧
      (q i i + t * (1 - q i j)) * q l k < (q l i - t * q l j + t) * q i k) →
    ∀ U A B C : ℝ³, U = t • (![x 0, x 1, x 2] i - x 6) + (![x 0, x 1, x 2] j - x 6) →
    A = ![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j → B = ![x 0, x 1, x 2] i - ![x 0, x 1, x 2] k →
    C = ![x 0, x 1, x 2] i - ![x 3, x 4, x 5] i →
    0 < ⟪A, U⟫ → 0 < ⟪B, U⟫ → ⟪B, B⟫ * ⟪A, U⟫ / ⟪B, U⟫ < ⟪A, B⟫ →
    ∀ L M : ℝ, L = (⟪A, A⟫ * ⟪C, U⟫ / ⟪A, U⟫ - ⟪A, C⟫) / (1 + t) → M = ⟪B, C⟫ - ⟪B, B⟫ * ⟪C, U⟫ / ⟪B, U⟫ →
    0 < M + (1 + (q i i + t * (1 - q i j)) / q i k) * L →
    0 < M + (1 + (t * q i j - q i i) / (1 - q i k)) * L →
    IsLocallyRupert (Finset.univ.image x)

end OneWrongSign

end MinimalityExtra
