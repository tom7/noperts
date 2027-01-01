module

public import MinimalityExtra.CappedOctahedron.Statements10

/-!
# Statements about octahedra with one capped face (type 34), part 11

A solid whose shadow fits into a triangle that the solid contains, and its use for an octahedron with one capped face: If a side of the base is at least
six times as long as the height of the tip, then the solid goes through its own base triangle. These passages are not local. The proofs are in
`TriangleHoldsShadow` and `SideOfBase`.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

/-- **A solid is Rupert if it contains a triangle that holds one of its shadows.** Let `P 0`, `P 1`, `P 2` be three points of the solid that are not on a
line, and let `s 0`, `s 1`, `s 2` be a congruent triangle anywhere in space. Look at the solid along a vector `w` perpendicular to the second triangle.
Suppose that each vertex is seen in the triangle `s`, but not on the side from `s 1` to `s 2`. Then the solid is Rupert. The vertices may be seen on the two
other sides of the triangle.

Nothing else is assumed: `V` is any finite set of points, the points `P l` need not be vertices, and the triangles may have different orientations.
`TriangleHoldsBoxAroundShadowIsRupert` is about a box around the shadow. Here the shadow itself has to fit.

Why: Move the shadow a little away from the corner `s 0`. Then it is strictly inside the triangle, and the triangle is a part of the shadow of the solid
along the normal of `P 0`, `P 1`, `P 2`. -/
def TriangleHoldsShadowIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (P s : Fin 3 → ℝ³) (w : ℝ³), AffineIndependent ℝ P → (∀ l, P l ∈ convexHull ℝ (V : Set ℝ³)) →
    (∀ i j, ‖P i - P j‖ = ‖s i - s j‖) → (∀ i j, ⟪w, s i - s j⟫ = 0) →
    (∀ v ∈ V, ∃ (a : Fin 3 → ℝ) (k : ℝ), v = ∑ l, a l • s l + k • w ∧ ∑ l, a l = 1 ∧ 0 < a 0 ∧ 0 ≤ a 1 ∧ 0 ≤ a 2) → IsRupert V

/-- **A capped octahedron goes through its base triangle upside down.** Seven points: a tip `T`, a base `B 0`, `B 1`, `B 2`, and three points `A l` with
`A l - T = ∑ m, q l m • (B m - T)`. Let `T + u` be the foot of `T` on the plane of the base, with `u = ∑ l, d l • (B l - T)` and `∑ l, d l = 1`, and let
`W = ‖u‖` be the height of the tip. Let `R l = ∑ m, q l m - 1`. So `A l` is `R l` times as far from the plane as `T`, on the other side. Choose a corner
`B i` with `0 ≤ d i`, and let `f` be the foot of the altitude `h` from `B i` on the side `B j B k` of length `s`. Let `τ` be the distance of `T` from the
line of this side, so `τ ^ 2 = W ^ 2 + (d i * h) ^ 2`. Suppose that `0 ≤ R l`, `0 ≤ q l i ≤ 1`, and `τ ^ 2 * R l ≤ q l i * (d i * h ^ 2 + W * ‖f - B j‖)` for
all `l`. If `τ ^ 2` and `d i * h ^ 2 - W * ‖f - B k‖` are less than `s * (τ - W)`, then the solid is Rupert.

No face is assumed, and the numbers `d l` are only the coordinates of the foot of the tip. The condition `0 ≤ d i` can be replaced by
`0 ≤ d i * h ^ 2 + W * ‖f - B j‖`.

Why: Look along the side `B j B k`. Turn this shadow over and put it into the base triangle: The corner `B i` is on the side `B j B k` of the triangle, and the
line of `T`, `B j`, `B k` is parallel to this side, near the corner `B i` of the triangle. The inequalities say that all points are in the triangle
(`TriangleHoldsShadowIsRupert`). -/
def CappedOctahedronGoesThroughItsBaseUpsideDown : Prop :=
  ∀ (T : ℝ³) (B A : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ) (u : ℝ³), (∀ l, A l - T = ∑ m, q l m • (B m - T)) →
    ∑ l, d l = 1 → u = ∑ l, d l • (B l - T) → u ≠ 0 → (∀ l, ⟪u, B l - T⟫ = ‖u‖ ^ 2) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → 0 ≤ d i →
    ∀ f ∈ segment ℝ (B j) (B k), ⟪B i - f, B k - B j⟫ = 0 →
    ∀ τ : ℝ, 0 ≤ τ → τ ^ 2 = ‖u‖ ^ 2 + d i ^ 2 * ‖B i - f‖ ^ 2 →
    (∀ l, 0 ≤ ∑ m, q l m - 1 ∧ 0 ≤ q l i ∧ q l i ≤ 1) →
    (∀ l, τ ^ 2 * (∑ m, q l m - 1) ≤ q l i * (d i * ‖B i - f‖ ^ 2 + ‖u‖ * ‖f - B j‖)) →
    τ ^ 2 < ‖B k - B j‖ * (τ - ‖u‖) →
    d i * ‖B i - f‖ ^ 2 - ‖u‖ * ‖f - B k‖ < ‖B k - B j‖ * (τ - ‖u‖) →
    IsRupert (insert T (univ.image B ∪ univ.image A))

/-- **A capped octahedron goes through its base triangle upside down, if the foot of the tip is at the piercing numbers.** The letters are those of
`CappedOctahedronGoesThroughItsBaseUpsideDown`, with `c` for the coordinates of the foot of the tip. Suppose that `0 ≤ R l` and `c i * R l ≤ q l i ≤ 1` for all
`l`. In a capped octahedron this holds if `c i` is the piercing number of `A i`. Then three inequalities are sufficient, and they contain only `c i` and the
base triangle: `W ≤ c i * ‖f - B j‖`, and `τ ^ 2` and `c i * h ^ 2 - W * ‖f - B k‖` are less than `s * (τ - W)`. Here `s * ‖f - B j‖` is the product of
the two sides at `B j`. The best choice for `B j` is the end of the side that is farther from `f`.

Why: `q l i * (c i * h ^ 2 + W * ‖f - B j‖)` is at least `R l` times `c i ^ 2 * h ^ 2 + W ^ 2 = τ ^ 2`. -/
def CappedOctahedronGoesThroughItsBaseUpsideDownOverTheFoot : Prop :=
  ∀ (T : ℝ³) (B A : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (u : ℝ³), (∀ l, A l - T = ∑ m, q l m • (B m - T)) →
    ∑ l, c l = 1 → u = ∑ l, c l • (B l - T) → u ≠ 0 → (∀ l, ⟪u, B l - T⟫ = ‖u‖ ^ 2) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → 0 ≤ c i →
    (∀ l, 0 ≤ ∑ m, q l m - 1 ∧ c i * (∑ m, q l m - 1) ≤ q l i ∧ q l i ≤ 1) →
    ∀ f ∈ segment ℝ (B j) (B k), ⟪B i - f, B k - B j⟫ = 0 →
    ∀ τ : ℝ, 0 ≤ τ → τ ^ 2 = ‖u‖ ^ 2 + c i ^ 2 * ‖B i - f‖ ^ 2 →
    ‖u‖ ≤ c i * ‖f - B j‖ →
    τ ^ 2 < ‖B k - B j‖ * (τ - ‖u‖) →
    c i * ‖B i - f‖ ^ 2 - ‖u‖ * ‖f - B k‖ < ‖B k - B j‖ * (τ - ‖u‖) →
    IsRupert (insert T (univ.image B ∪ univ.image A))

/-- **A capped octahedron is Rupert, if a side of the base is at least six times as long as the height of the tip, and the sum of the piercing numbers is
one.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. The numbers `q i l` are the coordinates of `x 3`, `x 4`,
`x 5` from the tip, in the basis of the three edges at the tip. Suppose that `q i l < 1` for `i ≠ l`, and that the sum of the three piercing numbers
`q i i / (∑ l, q i l - 1)` is `1`. Suppose that one side of the base is at least six times as long as the distance of the tip from some point `f` of the plane
of the base. (The best choice of `f` is the foot of the tip.) Then the solid is Rupert. The passage is not a local one.

Why: Suppose that the solid is not Rupert. Then it is not locally Rupert, so the foot of the tip has the piercing numbers as coordinates
(`PiercingSumOneGivesEqualHeights`). Take the corner with the largest piercing number, and look along the opposite side
(`CappedOctahedronGoesThroughItsBaseUpsideDownOverTheFoot`). The side is long enough: The altitudes in the two faces at the tip next to this corner
(`AltitudeBelowOneAtAnyMetric`) bound the altitudes of the base from the two other corners, and the angles at the tip are not acute
(`NoAcuteAngleAtTipOfNotLocally`). -/
def CappedOctahedronWithASideOfSixHeights : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) → ∑ i, q i i / (∑ l, q i l - 1) = 1 →
    ∀ f ∈ affineSpan ℝ {x 0, x 1, x 2}, ∀ a b : Fin 3, 6 * ‖x 6 - f‖ ≤ ‖![x 0, x 1, x 2] a - ![x 0, x 1, x 2] b‖ → IsRupert (univ.image x)

/-- **The foot of the altitude is not close to a side, for edges that are not acute.** Let `p 0`, `p 1`, `p 2` have the same height in the direction of
`u = ∑ l, c l • p l`, where the numbers `c l` are not negative and have the sum `1`, and let no two of the edges make an acute angle. So `u` is the altitude from
the origin to the plane of the three points. Let `D i = ⟪p j - p i, p k - p i⟫`, and let `D l ≤ m` for all `l`. Then `‖u‖ ^ 2 ≤ 2 * (c k * (1 - c k)) * m`. So
each coordinate `c k` of the foot is at least `‖u‖ ^ 2 / (2 * m)`.

Why: The angle between `p j` and `p k` gives `‖u‖ ^ 2 + c i ^ 2 * D i ≤ c j * (1 - c j) * D j + c k * (1 - c k) * D k`, and the same holds with `i` and `j` exchanged.
Multiply by `c j` and `c i` and add. -/
def FootCoordinateBoundForEdgesNotAcute : Prop :=
  ∀ (p : Fin 3 → ℝ³) (c D : Fin 3 → ℝ) (u : ℝ³) (m : ℝ),
    (∀ l, 0 ≤ c l) → ∑ l, c l = 1 → u = ∑ l, c l • p l → (∀ l, ⟪p l, u⟫ = ‖u‖ ^ 2) → (∀ i j, i ≠ j → ⟪p i, p j⟫ ≤ 0) →
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → D i = ⟪p j - p i, p k - p i⟫) → (∀ l, D l ≤ m) →
    ∀ k, ‖u‖ ^ 2 ≤ 2 * (c k * (1 - c k)) * m

/-- **No piercing number is small, if their sum is one and the solid is not locally Rupert.** With the letters of `FootCoordinateBoundForEdgesNotAcute` for the
edges at the tip and the piercing numbers: `‖u‖ ^ 2 ≤ 2 * (c k * (1 - c k)) * m`, where `m` is at least as large as the product of the two sides at each corner of
the base. If all sides of the base are shorter than `6 * ‖u‖`, as in a solid that is not Rupert (`CappedOctahedronWithASideOfSixHeights`), then this gives
`1 / 72 < c k`.

Why: The three edges have the same height (`PiercingSumOneGivesEqualHeights`), and no angle at the tip is acute. -/
def PiercingNumberBoundForPiercingSumOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c D : Fin 3 → ℝ) (u : ℝ³) (m : ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i, c i = q i i / (∑ l, q i l - 1)) → ∑ i, c i = 1 →
    let p : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6
    u = ∑ l, c l • p l →
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → D i = ⟪p j - p i, p k - p i⟫) → (∀ l, D l ≤ m) →
    ¬ IsLocallyRupert (Finset.univ.image x) → ∀ k, ‖u‖ ^ 2 ≤ 2 * (c k * (1 - c k)) * m

end MinimalityExtra
