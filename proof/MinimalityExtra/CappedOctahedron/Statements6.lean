module

public import MinimalityExtra.CappedOctahedron.Statements5

/-!
# Statements about octahedra with one capped face (type 34), part 6 of 7

Definitions of propositions (`def ... : Prop`) in the namespace and the style of `MinimalityExtra.lean`. The proofs are in
`MinimalityExtra/OneWrongSignNearTests.lean` and `MinimalityExtra/OneWrongSignOneView.lean`. Sections:

* One wrong sign for the type of the Septopert: tests with four rows
* One wrong sign: one tilted view

In all statements the solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces, `P l = x l - x 6` are the edges from
the tip, `Q a = x (3 + a) - x 6 = ∑ b, q a b • P b` with `q a b < 1` for `a ≠ b`, and `G l` is the normal of the face with only `x l` next to the tip,
scaled such that `⟪G l, P l⟫ = 1`.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

section OneWrongSignFourRowTests

/-! ## One wrong sign for the type of the Septopert: tests with four rows -/

/-- The number `s` of a row of an altitude. -/
noncomputable def altitudeNumber (q : Fin 3 → Fin 3 → ℝ) (a d : Fin 3) (g : ℝ) : ℝ :=
  max (piercingNumber q a / (1 - piercingNumber q a)) ((piercingNumber q a - piercingNumber q d * g) / (1 - piercingNumber q a - piercingNumber q d))

/-- **Two quadrilateral rows, an altitude row and a product.** The weights `m₁`, `m₂`, `m₃` solve three equations (`II`, `JJ`, `KK`) which say that the
squares of the edges cancel in the weighted sum of the rows. The three strict inequalities say that the products of two edges keep a positive
coefficient.

Why: If the solid is not locally Rupert, then the rows are nonnegative and the products of two edges at the tip are not positive, so the weighted
sum would have two signs. -/
def TwoQuadRowsProductAndAltitudeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    let P : Fin 3 → ℝ³ := fun i => ![x 0, x 1, x 2] i - x 6
    let Q : Fin 3 → ℝ³ := fun i => ![x 3, x 4, x 5] i - x 6
    (∀ i, Q i = ∑ j, q i j • P j) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ G : Fin 3 → ℝ³, (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) → (∀ l, ⟪G l, P l⟫ = 1) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ c κ t g m₁ m₂ m₃ : ℝ,
    0 ≤ c →
    0 ≤ κ →
    0 < g →
    0 ≤ m₁ →
    0 ≤ m₂ →
    0 < m₃ →
    0 < ⟪G i, P k⟫ →
    0 < ⟪G j, P k⟫ →
    0 < ⟪G j, P i⟫ →
    0 < ⟪G k, P i⟫ →
    c ≤ ⟪G i, P k⟫ →
    c * ⟪G j, P i⟫ ≤ ⟪G j, P k⟫ →
    κ ≤ ⟪G j, P i⟫ →
    κ * ⟪G k, P j⟫ ≤ ⟪G k, P i⟫ →
    q i i + q i k - 1 = g * q i j →
    0 ≤ t * ⟪Q j - P k, P i - Q k⟫ →
    (1 - q k i) * q i i - m₁ * c * q k i + m₂ * q i i + t * (q j i * (1 - q k i)) = 0 →
    q k j * (1 - q i j) - m₂ * κ * q i j - t * (q j j * q k j) = 0 →
    -(q k k * q i k) + m₁ * q k k + t * (q k k * (1 - q j k)) + m₃ * g = 0 →
    0 < -((1 - q k i) * (1 - q i j)) - q k j * q i i + m₁ * (c * (1 - q k j)) + m₂ * (q i j - κ * q i i) + m₃ * altitudeNumber q i j g + t * (q j j * (1 - q k i) - q j i * q k j) →
    0 < (1 - q k i) * q i k - q k k * q i i + m₁ * (q k i - c * q k k) - m₂ * (1 - q i k) + m₃ * (altitudeNumber q i j g * g) - t * (q j i * q k k + (1 - q j k) * (1 - q k i)) →
    0 < q k k * (1 - q i j) - q k j * q i k - m₁ * (1 - q k j) + m₂ * (κ * (1 - q i k)) + m₃ + t * ((1 - q j k) * q k j - q j j * q k k) →
    0 ≤ ⟪P i - Q k, Q i - P j⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **Two rows of views through two piercing points and an altitude row.**

Why: The same cancellation of the squares as in `TwoQuadRowsProductAndAltitudeLocally`. -/
def TwoPiercingRowsAndAnAltitudeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    let P : Fin 3 → ℝ³ := fun i => ![x 0, x 1, x 2] i - x 6
    let Q : Fin 3 → ℝ³ := fun i => ![x 3, x 4, x 5] i - x 6
    (∀ i, Q i = ∑ j, q i j • P j) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ G : Fin 3 → ℝ³, (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) → (∀ l, ⟪G l, P l⟫ = 1) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ g m₁ m₂ m₃ : ℝ,
    0 < g →
    0 ≤ m₁ →
    0 ≤ m₂ →
    0 < m₃ →
    0 ≤ ⟪G k, P i⟫ →
    q i i + q i k - 1 = g * q i j →
    (1 - q k i) * q i i - m₁ * piercingNumber q i = 0 →
    q k j * (1 - q i j) - m₂ * piercingNumber q j = 0 →
    -(q k k * q i k) + (m₁ + m₂) * (1 - piercingNumber q i - piercingNumber q j) + m₃ * g = 0 →
    0 < -((1 - q k i) * (1 - q i j)) - q k j * q i i - m₁ * piercingNumber q j - m₂ * piercingNumber q i + m₃ * altitudeNumber q i j g →
    0 < (1 - q k i) * q i k - q k k * q i i + m₁ * (piercingNumber q i - (1 - piercingNumber q i - piercingNumber q j)) + m₂ * piercingNumber q i + m₃ * (altitudeNumber q i j g * g) →
    0 < q k k * (1 - q i j) - q k j * q i k + m₁ * piercingNumber q j + m₂ * (piercingNumber q j - (1 - piercingNumber q i - piercingNumber q j)) + m₃ →
    0 ≤ ⟪P i - Q k, Q i - P j⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **A quadrilateral row, a pentagon row and an altitude row.**

Why: The same cancellation of the squares as in `TwoQuadRowsProductAndAltitudeLocally`. -/
def QuadPentagonAndAltitudeRowsLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    let P : Fin 3 → ℝ³ := fun i => ![x 0, x 1, x 2] i - x 6
    let Q : Fin 3 → ℝ³ := fun i => ![x 3, x 4, x 5] i - x 6
    (∀ i, Q i = ∑ j, q i j • P j) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ G : Fin 3 → ℝ³, (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) → (∀ l, ⟪G l, P l⟫ = 1) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ c g m₁ m₂ m₃ : ℝ,
    0 ≤ c →
    0 < g →
    0 ≤ m₁ →
    0 ≤ m₂ →
    0 < m₃ →
    0 < ⟪G i, P k⟫ →
    0 < ⟪G j, P k⟫ →
    c ≤ ⟪G i, P k⟫ →
    c * ⟪G j, P i⟫ ≤ ⟪G j, P k⟫ →
    0 ≤ ⟪G k, P i⟫ →
    q k i * (q j j + q j k - 1) ≤ q j i * (q k j + q k k - 1) →
    0 ≤ ⟪G k, Q k - P i⟫ →
    q i i + q i k - 1 = g * q i j →
    (1 - q k i) * q i i - m₁ * c * q k i + m₂ * ((1 - q k i) * q j i) + m₃ * g = 0 →
    q k j * (1 - q i j) - m₂ * (q k j * q j j) = 0 →
    -(q k k * q i k) + m₁ * q k k + m₂ * (q k k * (1 - q j k)) = 0 →
    0 < -((1 - q k i) * (1 - q i j)) - q k j * q i i + m₁ * (c * (1 - q k j)) + m₂ * ((1 - q k i) * q j j - q k j * q j i) + m₃ →
    0 < (1 - q k i) * q i k - q k k * q i i + m₁ * (q k i - c * q k k) - m₂ * ((1 - q k i) * (1 - q j k) + q k k * q j i) + m₃ * (altitudeNumber q k j g * g) →
    0 < q k k * (1 - q i j) - q k j * q i k - m₁ * (1 - q k j) + m₂ * (q k j * (1 - q j k) - q k k * q j j) + m₃ * altitudeNumber q k j g →
    0 ≤ ⟪P i - Q k, Q i - P j⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **Two quadrilateral rows and the altitude row of the other side.**

Why: The same cancellation of the squares as in `TwoQuadRowsProductAndAltitudeLocally`. -/
def TwoQuadRowsAndOtherAltitudeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    let P : Fin 3 → ℝ³ := fun i => ![x 0, x 1, x 2] i - x 6
    let Q : Fin 3 → ℝ³ := fun i => ![x 3, x 4, x 5] i - x 6
    (∀ i, Q i = ∑ j, q i j • P j) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ G : Fin 3 → ℝ³, (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) → (∀ l, ⟪G l, P l⟫ = 1) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ c κ g m₁ m₂ m₃ : ℝ,
    0 ≤ c →
    0 ≤ κ →
    0 < g →
    0 ≤ m₁ →
    0 ≤ m₂ →
    0 < m₃ →
    0 < ⟪G i, P k⟫ →
    0 < ⟪G j, P k⟫ →
    0 < ⟪G j, P i⟫ →
    0 < ⟪G k, P i⟫ →
    c ≤ ⟪G i, P k⟫ →
    c * ⟪G j, P i⟫ ≤ ⟪G j, P k⟫ →
    κ ≤ ⟪G j, P i⟫ →
    κ * ⟪G k, P j⟫ ≤ ⟪G k, P i⟫ →
    q i i + q i j - 1 = g * q i k →
    (1 - q k i) * q i i - m₁ * c * q k i + m₂ * q i i = 0 →
    q k j * (1 - q i j) - m₂ * κ * q i j + m₃ * g = 0 →
    -(q k k * q i k) + m₁ * q k k = 0 →
    0 < -((1 - q k i) * (1 - q i j)) - q k j * q i i + m₁ * (c * (1 - q k j)) + m₂ * (q i j - κ * q i i) + m₃ * (altitudeNumber q i k g * g) →
    0 < (1 - q k i) * q i k - q k k * q i i + m₁ * (q k i - c * q k k) - m₂ * (1 - q i k) + m₃ * altitudeNumber q i k g →
    0 < q k k * (1 - q i j) - q k j * q i k - m₁ * (1 - q k j) + m₂ * (κ * (1 - q i k)) + m₃ →
    0 ≤ ⟪P i - Q k, Q i - P j⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **A piercing row, a pentagon row with the factor `1` and an altitude row.** The product `(Q i - P j) · (Q k - Q i)` is assumed not to be negative.

Why: The same cancellation of the squares as in `TwoQuadRowsProductAndAltitudeLocally`. -/
def PiercingPentagonAndAltitudeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    let P : Fin 3 → ℝ³ := fun i => ![x 0, x 1, x 2] i - x 6
    let Q : Fin 3 → ℝ³ := fun i => ![x 3, x 4, x 5] i - x 6
    (∀ i, Q i = ∑ j, q i j • P j) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ G : Fin 3 → ℝ³, (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) → (∀ l, ⟪G l, P l⟫ = 1) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ g m₁ m₂ m₃ : ℝ,
    0 < g →
    0 ≤ m₁ →
    0 < m₂ →
    0 ≤ m₃ →
    0 ≤ ⟪G j, P i⟫ →
    q j k * (q i i + q i j - 1) ≤ q i k * (q j i + q j j - 1) →
    0 ≤ ⟪G j, Q j - P k⟫ →
    q i i + q i j - 1 = g * q i k →
    q i i * (q k i - q i i) + m₂ * g - m₃ * (q i i * q j i) = 0 →
    -((1 - q i j) * (q k j - q i j)) - m₁ * piercingNumber q j + m₃ * (q j j * (1 - q i j)) = 0 →
    q i k * (q k k - q i k) + m₁ * (1 - piercingNumber q j - piercingNumber q i) + m₃ * (q i k * (1 - q j k)) = 0 →
    0 < q i i * (q k j - q i j) - (1 - q i j) * (q k i - q i i) - m₁ * piercingNumber q i + m₂ * (altitudeNumber q j k g * g) + m₃ * (q j i * (1 - q i j) - q j j * q i i) →
    0 < q i i * (q k k - q i k) + q i k * (q k i - q i i) + m₁ * piercingNumber q i + m₂ + m₃ * (q i i * (1 - q j k) - q i k * q j i) →
    0 < -((1 - q i j) * (q k k - q i k)) + q i k * (q k j - q i j) + m₁ * (piercingNumber q j - (1 - piercingNumber q j - piercingNumber q i)) + m₂ * altitudeNumber q j k g - m₃ * (q i k * q j j + (1 - q j k) * (1 - q i j)) →
    0 ≤ ⟪Q i - P j, Q k - Q i⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **A piercing row, a pentagon row with a factor `μ` and an altitude row.** The product `(Q i - P j) · (Q k - Q i)` is assumed not to be negative.

Why: The same cancellation of the squares as in `TwoQuadRowsProductAndAltitudeLocally`. -/
def PiercingPentagonFactorAltitudeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    let P : Fin 3 → ℝ³ := fun i => ![x 0, x 1, x 2] i - x 6
    let Q : Fin 3 → ℝ³ := fun i => ![x 3, x 4, x 5] i - x 6
    (∀ i, Q i = ∑ j, q i j • P j) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ G : Fin 3 → ℝ³, (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) → (∀ l, ⟪G l, P l⟫ = 1) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ μ g m₁ m₂ m₃ : ℝ,
    0 < g →
    0 ≤ m₁ →
    0 < m₂ →
    0 ≤ m₃ →
    0 ≤ ⟪G j, P k⟫ →
    PentagonRowConditions q j k i μ →
    0 ≤ ⟪G k, Q k - P i⟫ →
    q k k + q k j - 1 = g * q k i →
    q i i * (q k i - q i i) - m₁ * piercingNumber q i + m₃ * (q j i * (1 - q k i)) = 0 →
    -((1 - q i j) * (q k j - q i j)) + m₁ * (1 - piercingNumber q i - piercingNumber q k) + m₂ * g - m₃ * (q j j * q k j) = 0 →
    q i k * (q k k - q i k) + m₃ * (q k k * (μ - q j k)) = 0 →
    0 < q i i * (q k j - q i j) - (1 - q i j) * (q k i - q i i) + m₁ * (piercingNumber q i - (1 - piercingNumber q i - piercingNumber q k)) + m₂ + m₃ * ((1 - q k i) * q j j - q k j * q j i) →
    0 < q i i * (q k k - q i k) + q i k * (q k i - q i i) - m₁ * piercingNumber q k + m₂ * altitudeNumber q k i g - m₃ * ((1 - q k i) * (μ - q j k) + q k k * q j i) →
    0 < -((1 - q i j) * (q k k - q i k)) + q i k * (q k j - q i j) + m₁ * piercingNumber q k + m₂ * (altitudeNumber q k i g * g) + m₃ * (q k j * (μ - q j k) - q k k * q j j) →
    0 ≤ ⟪Q i - P j, Q k - Q i⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **A quadrilateral row, a pentagon row with a factor `μ` and an altitude row.** The product `(Q i - P j) · (Q k - Q i)` is assumed not to be negative.

Why: The same cancellation of the squares as in `TwoQuadRowsProductAndAltitudeLocally`. -/
def QuadPentagonFactorAltitudeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    let P : Fin 3 → ℝ³ := fun i => ![x 0, x 1, x 2] i - x 6
    let Q : Fin 3 → ℝ³ := fun i => ![x 3, x 4, x 5] i - x 6
    (∀ i, Q i = ∑ j, q i j • P j) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ G : Fin 3 → ℝ³, (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) → (∀ l, ⟪G l, P l⟫ = 1) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ c μ g m₁ m₂ m₃ : ℝ,
    0 ≤ c →
    0 < ⟪G i, P k⟫ →
    0 < ⟪G j, P k⟫ →
    c ≤ ⟪G i, P k⟫ →
    c * ⟪G j, P i⟫ ≤ ⟪G j, P k⟫ →
    0 < g →
    0 ≤ m₁ →
    0 < m₂ →
    0 ≤ m₃ →
    PentagonRowConditions q j k i μ →
    0 ≤ ⟪G k, Q k - P i⟫ →
    q k k + q k j - 1 = g * q k i →
    q i i * (q k i - q i i) - m₁ * c * q k i + m₃ * (q j i * (1 - q k i)) = 0 →
    -((1 - q i j) * (q k j - q i j)) + m₂ * g - m₃ * (q j j * q k j) = 0 →
    q i k * (q k k - q i k) + m₁ * q k k + m₃ * (q k k * (μ - q j k)) = 0 →
    0 < q i i * (q k j - q i j) - (1 - q i j) * (q k i - q i i) + m₁ * (c * (1 - q k j)) + m₂ + m₃ * ((1 - q k i) * q j j - q k j * q j i) →
    0 < q i i * (q k k - q i k) + q i k * (q k i - q i i) + m₁ * (q k i - c * q k k) + m₂ * altitudeNumber q k i g - m₃ * ((1 - q k i) * (μ - q j k) + q k k * q j i) →
    0 < -((1 - q i j) * (q k k - q i k)) + q i k * (q k j - q i j) - m₁ * (1 - q k j) + m₂ * (altitudeNumber q k i g * g) + m₃ * (q k j * (μ - q j k) - q k k * q j j) →
    0 ≤ ⟪Q i - P j, Q k - Q i⟫ →
    IsLocallyRupert (Finset.univ.image x)

end OneWrongSignFourRowTests

section OneWrongSignOneView

/-! ## One wrong sign: one tilted view -/

/-- **One tilted view.** The view is `P i + s P j`, tilted a little toward `P k`. The hypotheses say that `s` is in the range where the outline is a
pentagon or, at the upper end, a quadrilateral, and that `x (3 + i)` is above `x j`.

Why: At this view all corners of the outline can be moved inward. -/
def OneTiltedViewAtATipLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    let P : Fin 3 → ℝ³ := fun i => ![x 0, x 1, x 2] i - x 6
    let Q : Fin 3 → ℝ³ := fun i => ![x 3, x 4, x 5] i - x 6
    (∀ i, Q i = ∑ j, q i j • P j) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ G : Fin 3 → ℝ³, (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) → (∀ l, ⟪G l, P l⟫ = 1) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ s : ℝ,
    q j j ≤ s * (q j i + q j k - 1) →
    s * q i i ≤ q i j + q i k - 1 →
    0 ≤ ⟪G k, P i⟫ →
    0 < 1 + s * ⟪G i, P j⟫ →
    0 < ⟪G j, P i⟫ + s →
    0 < ⟪G k, P i⟫ + s * ⟪G k, P j⟫ →
    s * q i i = q i j + q i k - 1 ∨ ⟪Q i - P j, P i + s • P j⟫ ≤ 0 →
    ⟪Q j, P i + s • P j⟫ < ⟪P i, P i + s • P j⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **The tilted view next to the height crossing.** The number `s` is the height crossing of `x (3 + i)` and `x j`, clipped to the range of the
outline.

Why: `OneTiltedViewAtATipLocally` with this number. The product row says that the face at `x i` is visible there. -/
def ClippedTiltedViewLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    let P : Fin 3 → ℝ³ := fun i => ![x 0, x 1, x 2] i - x 6
    let Q : Fin 3 → ℝ³ := fun i => ![x 3, x 4, x 5] i - x 6
    (∀ i, Q i = ∑ j, q i j • P j) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ G : Fin 3 → ℝ³, (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) → (∀ l, ⟪G l, P l⟫ = 1) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    let s : ℝ := max (q j j / (q j i + q j k - 1))
      (min (⟪Q i - P j, P i⟫ / -⟪Q i - P j, P j⟫) ((q i j + q i k - 1) / q i i))
    0 ≤ ⟪G j, P i⟫ →
    0 ≤ ⟪G k, P i⟫ →
    0 < ⟪G k, P j⟫ →
    0 ≤ ⟪P i - Q k, Q i - P j⟫ →
    ⟪Q j, P i + s • P j⟫ < ⟪P i, P i + s • P j⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **One product decides.** No lengths and angles are needed beyond the sign of one product, if `q i i * q j j < (1 - q i j) * (1 - q j i)`.

Why: This inequality puts `x (3 + i)` above `x j` at the clipped number. -/
def TiltedViewWithProductRowLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    let P : Fin 3 → ℝ³ := fun i => ![x 0, x 1, x 2] i - x 6
    let Q : Fin 3 → ℝ³ := fun i => ![x 3, x 4, x 5] i - x 6
    (∀ i, Q i = ∑ j, q i j • P j) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ G : Fin 3 → ℝ³, (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) → (∀ l, ⟪G l, P l⟫ = 1) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    0 ≤ ⟪G j, P i⟫ →
    0 ≤ ⟪G k, P i⟫ →
    0 < ⟪G k, P j⟫ →
    0 ≤ ⟪P i - Q k, Q i - P j⟫ →
    q i i * q j j < (1 - q i j) * (1 - q j i) →
    IsLocallyRupert (Finset.univ.image x)

/-- **One wrong sign, on the near side of the cap.** The product of the normal at `x i` with `P j` is not positive and the other five are positive,
and `h (P j) ≤ h (P k)` for the normal `h` of the face `3 4 5`.

Why: The side gives the product row, and then `TiltedViewWithProductRowLocally` applies. -/
def OneWrongSignNearSideOfCapLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    let P : Fin 3 → ℝ³ := fun i => ![x 0, x 1, x 2] i - x 6
    let Q : Fin 3 → ℝ³ := fun i => ![x 3, x 4, x 5] i - x 6
    (∀ i, Q i = ∑ j, q i j • P j) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ G : Fin 3 → ℝ³, (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) → (∀ l, ⟪G l, P l⟫ = 1) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ h : ℝ³,
    ⟪G i, P j⟫ ≤ 0 →
    0 < ⟪G i, P k⟫ →
    0 < ⟪G j, P i⟫ →
    0 < ⟪G j, P k⟫ →
    0 < ⟪G k, P i⟫ →
    0 < ⟪G k, P j⟫ →
    IsOuterNormal x {3, 4, 5} h →
    ⟪h, P j⟫ ≤ ⟪h, P k⟫ →
    q i i * q j j < (1 - q i j) * (1 - q j i) →
    IsLocallyRupert (Finset.univ.image x)

end OneWrongSignOneView

end MinimalityExtra
