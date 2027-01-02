module

public import MinimalityExtra.CappedOctahedron.Statements11

/-!
# Statements about octahedra with one capped face (type 34), part 17

Very short conditions for locally Rupert. The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. So the three
neighbors of the *tip* `x 6` are the vertices `x 0`, `x 1`, `x 2` of the *base*, and `p l = x l - x 6` are the three edges at the tip. Let `q i l` be the
coordinates of `x (3 + i) - x 6` in the basis `p`, with `q i l < 1` for `i ≠ l`. The piercing number of `x (3 + i)` is `c i = q i i / (∑ l, q i l - 1)`.
The face with `x a` and without the other two vertices of the base is the face `a`. Its outer normal `m` has `0 < ⟪m, p a⟫`. In all statements the
indices are different. The proofs are in `ShortConditions.lean`.

An example for the setting (not for one of the conditions) is each solid of the family with a threefold symmetry. All conditions are meant to be used
in the opposite direction: a solid that is not locally Rupert satisfies none of them.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

section ConditionsOnTheEdgesAtTheTip

/-! ## Conditions on the lengths and angles at the tip only -/

/-- **The square of one edge at the tip is small.** If the square of the length of the edge from the tip to one neighbor is smaller than minus the scalar
product of the edges to the other two neighbors, then the solid is locally Rupert. Neither `q` nor the signs of any normal enter.

Example: `p j` of length `1`, and `p i`, `p k` of length `2` with an angle of 120 degrees between them.

Why: This is a part of `LocallyForTipProductsAboveSquare`. -/
def LocallyForSquareTipEdgeBelowTipProduct : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    let p : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ‖p j‖ ^ 2 + ⟪p i, p k⟫ < 0 →
    IsLocallyRupert (Finset.univ.image x)

/-- **The two products with one edge at the tip are large.** If `(‖p j‖ ^ 2 + ⟪p i, p k⟫) ^ 2 < 4 * ⟪p i, p j⟫ * ⟪p j, p k⟫`, then the solid is locally
Rupert. So a solid that is not locally Rupert has `‖p j‖ ^ 2 + ⟪p i, p k⟫ ≥ 2 * √(⟪p i, p j⟫ * ⟪p j, p k⟫)`.

Example: `‖p j‖ ^ 2 = 1`, `⟪p i, p k⟫ = -1`, `⟪p i, p j⟫ = ⟪p j, p k⟫ = -1/2`.

Why: The face `j` contains `x (3 + i)` and `x (3 + k)`, so its normal has `0 ≤ ⟪m, p i⟫` or `0 ≤ ⟪m, p k⟫`. A view along an altitude gives a
quadratic inequality in `c i / (1 - c i)`, resp. `c k / (1 - c k)`, and the arithmetic mean is at least the geometric mean. -/
def LocallyForTipProductsAboveSquare : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    let p : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → (‖p j‖ ^ 2 + ⟪p i, p k⟫) ^ 2 < 4 * ⟪p i, p j⟫ * ⟪p j, p k⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **The two products with one edge at the tip, against an angle of the base.** Let `D = ⟪p i - p j, p k - p j⟫`. If
`D ^ 2 < 16 * ⟪p i, p j⟫ * ⟪p j, p k⟫`, then the solid is locally Rupert.

Example: three edges of length `1` with all three products `-9/20` have `D ^ 2 = 841/400 < 16 * 81/400`.

Why: `D` is `(‖p j‖ ^ 2 + ⟪p i, p k⟫) - ⟪p i, p j⟫ - ⟪p j, p k⟫`, so this follows from `LocallyForTipProductsAboveSquare`. -/
def LocallyForTipProductsAboveBaseProduct : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    let p : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ⟪p i - p j, p k - p j⟫ ^ 2 < 16 * ⟪p i, p j⟫ * ⟪p j, p k⟫ →
    IsLocallyRupert (Finset.univ.image x)

end ConditionsOnTheEdgesAtTheTip

section ConditionsWithOneSign

/-! ## Conditions on lengths, angles and piercing numbers, with the sign of one normal -/

/-- **Two points of two sides of the base, seen from the tip under an obtuse angle.** Suppose that the normal of the face `j` has `0 ≤ ⟪m, p i⟫`. Take
the point that divides the side `x j`, `x i` in the ratio `c i : 1 - c i`, and the point that divides the side `x j`, `x k` in the ratio
`1 - c i : c i`. If their vectors from the tip have a negative product, then the solid is locally Rupert.

Example: `c i = 1/2` gives the midpoints of the two sides at `x j`.

Why: A view along an altitude of the face of the tip, `x i` and `x j`, with `Γ = c i / (1 - c i)` in `TwoCutsFromAltitudeBelowOne`. -/
def LocallyForObtuseBetweenTwoPointsOfBaseSides : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i, c i = q i i / (∑ l, q i l - 1)) →
    let p : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ m : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m → 0 ≤ ⟪m, p i⟫ → ⟪(1 - c i) • p j + c i • p i, c i • p j + (1 - c i) • p k⟫ < 0 →
    IsLocallyRupert (Finset.univ.image x)

/-- **A product at the tip against an angle of the base.** Suppose that the normal of the face `j` has `0 ≤ ⟪m, p i⟫`, and that
`c i * ⟪p i - p j, p k - p j⟫ < -⟪p j, p k⟫`. Then the solid is locally Rupert.

Example: the condition holds if `c i` is small and the angle between `p j` and `p k` is obtuse.

Why: This follows from `LocallyForObtuseBetweenTwoPointsOfBaseSides`, as no angle at the tip is acute. -/
def LocallyForTipProductAboveBaseProduct : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i, c i = q i i / (∑ l, q i l - 1)) →
    let p : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ m : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m → 0 ≤ ⟪m, p i⟫ → c i * ⟪p i - p j, p k - p j⟫ < -⟪p j, p k⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **A product at the tip against the square of an edge.** Suppose that the normal of the face `j` has `0 ≤ ⟪m, p i⟫`, and that
`c i * ‖p j‖ ^ 2 < (1 - c i) * -⟪p j, p k⟫`. Then the solid is locally Rupert.

Example: as for `LocallyForTipProductAboveBaseProduct`.

Why: The view of `LocallyForObtuseBetweenTwoPointsOfBaseSides`. -/
def LocallyForTipProductAboveSquare : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i, c i = q i i / (∑ l, q i l - 1)) →
    let p : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ m : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m → 0 ≤ ⟪m, p i⟫ → c i * ‖p j‖ ^ 2 < (1 - c i) * -⟪p j, p k⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **The same with two coordinates instead of the piercing number.** Suppose that the normal of the face `j` has `0 ≤ ⟪m, p i⟫`, and that
`(q i i + q i j - 1) * ‖p j‖ ^ 2 < q i k * -⟪p j, p k⟫`. Then the solid is locally Rupert. The left side may be negative.

Example: `q i i + q i j < 1` and no acute angle between `p j` and `p k`.

Why: If `q i i + q i j < 1`, this is `LocallyForTwoCoordinatesWithSumBelowOne`. Otherwise `Γ = (q i i + q i j - 1) / q i k` in
`TwoCutsFromAltitudeBelowOne`. -/
def LocallyForTipProductAboveSquareByCoordinates : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i, c i = q i i / (∑ l, q i l - 1)) →
    let p : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ m : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m → 0 ≤ ⟪m, p i⟫ → (q i i + q i j - 1) * ‖p j‖ ^ 2 < q i k * -⟪p j, p k⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **Two midpoints of sides of the base, seen from the tip under an obtuse angle.** Take the midpoints of the sides `x j`, `x i` and `x j`, `x k`. Suppose
that the normal of the face `j` has `0 ≤ ⟪m, p i⟫` and `0 ≤ ⟪m, p k⟫`, and that for `l = i` and for `l = k` either `c l ≤ 1/2` or the normal `m'` of
the face `l` has `0 ≤ ⟪m', p j⟫`. If the vectors from the tip to the two midpoints have a negative product, then the solid is locally Rupert. It is
not known whether the condition for `l` can be dropped.

Example: a regular base triangle with the tip close to its center has this angle obtuse.

Why: Two rows of `TwoCutsFromAltitudeBelowOne` with a positive combination. -/
def LocallyForObtuseBetweenTwoBaseMidpoints : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i, c i = q i i / (∑ l, q i l - 1)) →
    let p : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ m : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m → 0 ≤ ⟪m, p i⟫ → 0 ≤ ⟪m, p k⟫ →
    (c i ≤ 1 / 2 ∨ ∃ m', IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m' ∧ 0 ≤ ⟪m', p j⟫) →
    (c k ≤ 1 / 2 ∨ ∃ m', IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) m' ∧ 0 ≤ ⟪m', p j⟫) →
    ⟪p j + p i, p j + p k⟫ < 0 →
    IsLocallyRupert (Finset.univ.image x)

end ConditionsWithOneSign

section ConditionsOnTheShape

/-! ## Conditions on the shape only, for all lengths and angles at the tip -/

/-- **One product of a normal is large, the other is not negative.** Suppose that `0 ≤ ⟪m, p k⟫` and `c k * (⟪m, p a⟫ - ⟪m, p k⟫) < (1 - c k) * ⟪m, p b⟫`.
Then the solid is locally Rupert. With `n l = ⟪m, p l⟫ / ⟪m, p a⟫` this is `n k ≥ 0` and `(1 - c k) * n b > c k * (1 - n k)`. It is enough that
`n k ≥ 0` and `n b > c k / (1 - c k)`.

Example: `c k = 1/5`, `n k = 0`, `n b = 1/2`.

Why: By `LocallyForTwoCoordinatesWithSumBelowOne` the face `a` has `q k k + q k a ≥ 1`. -/
def LocallyForBaseNormalLeaningByPiercingNumber : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i, c i = q i i / (∑ l, q i l - 1)) →
    let p : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6
    ∀ a b k : Fin 3, a ≠ b → b ≠ k → a ≠ k →
    ∀ m : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] a) m → 0 ≤ ⟪m, p k⟫ → c k * (⟪m, p a⟫ - ⟪m, p k⟫) < (1 - c k) * ⟪m, p b⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **The product of the two products of a normal is large.** Suppose that `c b * c k * ⟪m, p a⟫ ^ 2 < ⟪m, p b⟫ * ⟪m, p k⟫`. Then the solid is locally
Rupert. No sign is assumed.

Example: `c b = c k = 1/4` and `⟪m, p b⟫ = ⟪m, p k⟫ = ⟪m, p a⟫ / 2`.

Why: Both products are positive, and `LocallyForBaseNormalLeaningByPiercingNumber` gives two linear inequalities. They imply the bound. -/
def LocallyForBaseNormalProductAbovePiercingProduct : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i, c i = q i i / (∑ l, q i l - 1)) →
    let p : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6
    ∀ a b k : Fin 3, a ≠ b → b ≠ k → a ≠ k →
    ∀ m : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] a) m → c b * c k * ⟪m, p a⟫ ^ 2 < ⟪m, p b⟫ * ⟪m, p k⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **The sum of the two products of a normal is at least the sum of two piercing numbers.** Let `n l = ⟪m, p l⟫ / ⟪m, p a⟫`. Suppose that
`(1 - c a) * n b + c a` and `(1 - c a) * n k + c a` are positive (so this holds if `n b, n k ≥ 0`), and that `c b + c k ≤ n b + n k`. Then the solid
is locally Rupert.

Example: `c b = c k = 1/5` and `n b = n k = 1/4`.

Why: The two positivities and `LocallyForTwoCoordinatesWithSumBelowOne` give `q b b + q b a ≥ 1` and `q k k + q k a ≥ 1`. The two equations of the face
`a` can then be solved for `n b`, `n k`, and the difference is bilinear in two numbers of `(0, 1]`. -/
def LocallyForBaseNormalSumAbovePiercingSum : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i, c i = q i i / (∑ l, q i l - 1)) →
    let p : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6
    ∀ a b k : Fin 3, a ≠ b → b ≠ k → a ≠ k →
    ∀ m : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] a) m → 0 < (1 - c a) * ⟪m, p b⟫ + c a * ⟪m, p a⟫ → 0 < (1 - c a) * ⟪m, p k⟫ + c a * ⟪m, p a⟫ →
      (c b + c k) * ⟪m, p a⟫ ≤ ⟪m, p b⟫ + ⟪m, p k⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **The sum of the two products of a normal and one piercing number is above one.** Suppose that `(1 - c a) * ⟪m, p a⟫ < ⟪m, p b⟫ + ⟪m, p k⟫`, that is
`n b + n k + c a > 1`. Then the solid is locally Rupert. This contains `LocallyForBaseNormalSumAboveOne`, where `n b + n k > 1` is assumed together
with a condition on `q`.

Example: `c a = 1/3` and `n b = n k = 2/5`.

Why: The sum of the piercing numbers is at most one, so this follows from `LocallyForBaseNormalSumAbovePiercingSum`. -/
def LocallyForBaseNormalSumAbovePiercingComplement : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i, c i = q i i / (∑ l, q i l - 1)) →
    let p : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6
    ∀ a b k : Fin 3, a ≠ b → b ≠ k → a ≠ k →
    ∀ m : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] a) m → (1 - c a) * ⟪m, p a⟫ < ⟪m, p b⟫ + ⟪m, p k⟫ →
    IsLocallyRupert (Finset.univ.image x)

end ConditionsOnTheShape

end MinimalityExtra
