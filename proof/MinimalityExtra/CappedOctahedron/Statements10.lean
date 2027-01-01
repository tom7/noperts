module

public import MinimalityExtra.CappedOctahedron.Statements9

/-!
# Statements about octahedra with one capped face (type 34), part 10

Short conditions. The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. Let `p l = x l - x 6` be the edges
at the tip, and let `q i l` be the coordinates of `x (3 + i) - x 6` in the basis `p`, with `q i l < 1` for `i ≠ l`. Let `R i = ∑ l, q i l - 1`. The
piercing number of `x (3 + i)` is `c i = q i i / R i`. The face with `x a` and without the other two vertices `x b`, `x k` of the base is the face
`a`. The proofs are in `SimpleShapeConditions.lean` and
`ThreeVerticesAtOneHeight.lean`.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

section SimpleShapeConditions

/-! ## Conditions on the shape only, for all lengths and angles at the tip -/

/-- **A normal of a side face leans far to the other two base vertices.** Let `m` be the outer normal of the face `a`. Suppose that
`⟪m, p a⟫ < ⟪m, p b⟫ + ⟪m, p k⟫`, that is: the fourth corner `x b + x k - x 6` of the parallelogram on the two edges `p b`, `p k` is beyond the
plane of the face `a`. Suppose also that `q k k ≤ q k b` or `q b b ≤ q b k` (true if `c b + c k ≤ 1`). Then the solid is locally Rupert.

Why: The face `a` contains `x (3 + k)` and `x (3 + b)`, so `q k k + q k a < 1` or `q b b + q b a < 1`. The product of `m` with the third edge is
positive, so `LocallyForTwoCoordinatesWithSumBelowOne` applies. -/
def LocallyForBaseNormalSumAboveOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    let p : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6
    ∀ a b k : Fin 3, a ≠ b → b ≠ k → a ≠ k → (q k k ≤ q k b ∨ q b b ≤ q b k) →
    ∀ m : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] a) m → ⟪m, p a⟫ < ⟪m, p b⟫ + ⟪m, p k⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **One small pair of coordinates, and a second row.** Suppose that `q a a + q a k < 1`. Suppose that `q b b + q b k ≤ 1`, or
`(q k a + q k b - 1) * (q b b + q b k - 1) ≤ q k k * q b a`. Then the solid is locally Rupert.

In particular two rows with `q a a + q a k < 1` and `q b b + q b k < 1` are enough.

Why: The face `k` contains `x (3 + a)` and `x (3 + b)`, and `x b` is below it. This gives a lower bound for the product of its normal with `p a`,
and `LocallyForTwoCoordinatesWithSumBelowOne` applies. -/
def LocallyForPairBelowOneAndSecondRow : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ a b k : Fin 3, a ≠ b → b ≠ k → a ≠ k → q a a + q a k < 1 →
    (q b b + q b k ≤ 1 ∨ (q k a + q k b - 1) * (q b b + q b k - 1) ≤ q k k * q b a) →
    IsLocallyRupert (Finset.univ.image x)

/-- **One small pair of coordinates, and the piercing numbers in order.** Suppose that `q a a + q a k < 1` and `c b ≤ c k`. Then the solid is locally
Rupert. So if one row has both `q a a + q a b < 1` and `q a a + q a k < 1`, then the solid is locally Rupert. Nothing is assumed about the sum of the
piercing numbers.

Why: This is a special case of `LocallyForPairBelowOneAndSecondRow`. -/
def LocallyForPairBelowOneAndLargerPiercingNumber : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i, c i = q i i / (∑ l, q i l - 1)) →
    ∀ a b k : Fin 3, a ≠ b → b ≠ k → a ≠ k → q a a + q a k < 1 → c b ≤ c k → IsLocallyRupert (Finset.univ.image x)

end SimpleShapeConditions

section AltitudeConditions

/-! ## The sides of the base, if the piercing numbers have the sum one -/

/-- **A bound for a product at a base corner, for edges that are not acute.** Let `p 0`, `p 1`, `p 2` have the same height in the direction of
`u = ∑ l, c l • p l`, where the `c l` have the sum `1`, and let no two of them make an acute angle. So `u` is the altitude from the origin to the
plane of the three points. Let `D i = ⟪p j - p i, p k - p i⟫`, and let `Δ = D 0 * D 1 + D 1 * D 2 + D 2 * D 0`, the square of twice the area of
the base triangle. Then `D i * ‖u‖ ^ 2 ≤ c j * c k * Δ`, if `c j`, `c k ≥ 0`. Adding two of these: the altitude of the base from `p k` has a
square of at least `‖u‖ ^ 2 / (c k * (1 - c k))`.

Why: If `D i ≤ 0`, there is nothing to show. Otherwise `‖u‖ ^ 2 ≤ S - c l * D l` for `S = ∑ l, c l * (1 - c l) * D l`, because no angle is acute,
and `c j * c k * Δ - D i * (S - c i * D i) = (c i * D i - c j * D j) * (c i * D i - c k * D k)`. -/
def BaseCornerBoundForEdgesNotAcute : Prop :=
  ∀ (p : Fin 3 → ℝ³) (c D : Fin 3 → ℝ) (u : ℝ³) (Δ : ℝ),
    ∑ l, c l = 1 → u = ∑ l, c l • p l → (∀ l, ⟪p l, u⟫ = ‖u‖ ^ 2) → (∀ i j, i ≠ j → ⟪p i, p j⟫ ≤ 0) →
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → D i = ⟪p j - p i, p k - p i⟫) → Δ = D 0 * D 1 + D 1 * D 2 + D 2 * D 0 →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 ≤ c j → 0 ≤ c k → D i * ‖u‖ ^ 2 ≤ c j * c k * Δ

/-- **The base of a solid that is not locally Rupert, if the piercing numbers have the sum one.** With the letters of
`BaseCornerBoundForEdgesNotAcute` for the edges at the tip and the piercing numbers: `D i * ‖u‖ ^ 2 ≤ c j * c k * Δ`.

Why: The three edges have the same height (`PiercingSumOneGivesEqualHeights`), and no angle at the tip is acute. -/
def BaseCornerBoundForPiercingSumOne : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c D : Fin 3 → ℝ) (u : ℝ³) (Δ : ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i, c i = q i i / (∑ l, q i l - 1)) → ∑ i, c i = 1 →
    let p : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6
    u = ∑ l, c l • p l →
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → D i = ⟪p j - p i, p k - p i⟫) → Δ = D 0 * D 1 + D 1 * D 2 + D 2 * D 0 →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → D i * ‖u‖ ^ 2 ≤ c j * c k * Δ

/-- **The view along an altitude, if the piercing numbers have the sum one.** Let `c b ≤ c k`, let `u = ∑ l, c l • p l`, and let
`Δ` be the square of twice the area of the base triangle, written as `‖p b - p a‖ ^ 2 * ‖p k - p a‖ ^ 2 - ⟪p b - p a, p k - p a⟫ ^ 2`. Suppose that
`R a * ‖u‖ ^ 2 * ‖p a - p k‖ ^ 2 < (q a b - c b * R a) * c b * Δ`. Then the solid is locally Rupert.

Why: Suppose not. Then `u` is the altitude from the tip to the base. The view is the altitude from the tip in the face with the edges `p a`, `p k`.
`AltitudeBelowOneAtAnyMetric` says that `x (3 + a)` is not lower than `x a`, which contradicts the inequality. The sign of the normal that it needs
follows from `PiercingNumberAndSideBelowOne` and `c b ≤ c k`. -/
def LocallyForPiercingSumOneAndAltitudeInAFace : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c : Fin 3 → ℝ) (u : ℝ³) (Δ : ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i, R i = ∑ l, q i l - 1) → (∀ i, c i = q i i / R i) → ∑ i, c i = 1 →
    let p : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6
    u = ∑ l, c l • p l →
    ∀ a b k : Fin 3, a ≠ b → b ≠ k → a ≠ k → c b ≤ c k → Δ = ‖p b - p a‖ ^ 2 * ‖p k - p a‖ ^ 2 - ⟪p b - p a, p k - p a⟫ ^ 2 →
    R a * ‖u‖ ^ 2 * ‖p a - p k‖ ^ 2 < (q a b - c b * R a) * c b * Δ →
    IsLocallyRupert (Finset.univ.image x)

/-- **A long altitude of the base, if the piercing numbers have the sum one.** Let `c b ≤ c k`, and let `u` and `Δ` be as in
`LocallyForPiercingSumOneAndAltitudeInAFace`. Suppose that `‖p a - p k‖ ^ 2 * ‖u‖ ^ 2 ≤ c b * c k * Δ`: the altitude of the base from `x b` has a
square of at least `‖u‖ ^ 2 / (c b * c k)`. Then the solid is locally Rupert. This condition does not contain `q`, except for `c`.

Why: This is a special case of `LocallyForPiercingSumOneAndAltitudeInAFace`, because `q a k < 1` says that `c k * R a < q a b - c b * R a`. -/
def LocallyForPiercingSumOneAndLongBaseAltitude : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (u : ℝ³) (Δ : ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i, c i = q i i / (∑ l, q i l - 1)) → ∑ i, c i = 1 →
    let p : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6
    u = ∑ l, c l • p l →
    ∀ a b k : Fin 3, a ≠ b → b ≠ k → a ≠ k → c b ≤ c k → Δ = ‖p b - p a‖ ^ 2 * ‖p k - p a‖ ^ 2 - ⟪p b - p a, p k - p a⟫ ^ 2 →
    ‖p a - p k‖ ^ 2 * ‖u‖ ^ 2 ≤ c b * c k * Δ →
    IsLocallyRupert (Finset.univ.image x)

end AltitudeConditions

section ThreeVerticesAtOneHeight

/-! ## A view in which three vertices have the same height -/

/-- **Three vertices at one height.** The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, and `q` are the coordinates of `x 3`, `x 4`, `x 5` from the tip. The lengths and the angles are arbitrary, and the face `x 3`, `x 4`, `x 5` is not needed.
Suppose that in the direction `u` the vertex `x i` is not lower than `x j`, `x j` is not lower than `x (3 + i)`, and `x (3 + i)` is higher than `x k`. Suppose that seven normals have products with `u` of the signs for which the outline is `x i`, `x j`, `x (3 + i)`, `x k`,
`x (3 + j)`. Then the solid is locally Rupert. The main case is that the first three heights are equal.

Why: The vertices `x i`, `x j`, `x (3 + i)` are not on a line, so there is a small turn after which they are in strict order. The signs do not change. Then the outline is unimodal, because only `x k` and `x (3 + j)` can be lower than their neighbors, and these two are next to each other. -/
def LocallyForThreeVerticesAtOneHeight : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ u : ℝ³,
      ⟪![x 0, x 1, x 2] j, u⟫ ≤ ⟪![x 0, x 1, x 2] i, u⟫ → ⟪![x 3, x 4, x 5] i, u⟫ ≤ ⟪![x 0, x 1, x 2] j, u⟫ → ⟪![x 0, x 1, x 2] k, u⟫ < ⟪![x 3, x 4, x 5] i, u⟫ →
      (∀ m, IsOuterNormal x (![{1, 2, 6}, {0, 2, 6}, {0, 1, 6}] k) m → ⟪m, u⟫ < 0) →
      (∀ m, IsOuterNormal x (![{1, 2, 3}, {0, 2, 4}, {0, 1, 5}] i) m → ⟪m, u⟫ < 0) → (∀ m, IsOuterNormal x (![{1, 2, 3}, {0, 2, 4}, {0, 1, 5}] j) m → ⟪m, u⟫ < 0) →
      (∀ m, IsOuterNormal x (![{1, 2, 3}, {0, 2, 4}, {0, 1, 5}] k) m → 0 < ⟪m, u⟫) →
      (∀ l m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) m → 0 < ⟪m, u⟫) → IsLocallyRupert (Finset.univ.image x)

/-- **Three vertices at one height, over the foot of the altitude.** The solid is as in `LocallyForThreeVerticesAtOneHeight`, with all ten faces, and `q i l < 1` for `i ≠ l`. Let `R i = ∑ l, q i l - 1` and `c i = q i i / R i`. Suppose that the sum of the piercing numbers
`c i` is `1`, and that the point `F` with the coordinates `c` in the triangle `x 0`, `x 1`, `x 2` is the foot of the altitude from the tip. Here `F` is the vector from the tip to this point, `W` is the square of its length, `D i` is the product of the two sides of the triangle at `x i`,
and `Δ` is four times the square of its area. Three inequalities for one order of the indices are sufficient for locally Rupert.

Why: Let `E = q i k - c k * R i`, and let `v` be perpendicular to the side from `x i` to `x j` in the plane of the triangle, away from `x k`. In the direction `(E * Δ) • F + (R i * W) • v` the vertices `x i`, `x j`, `x (3 + i)` have the same height and `x k` is lower. The first inequality says
that the face of the tip, `x i` and `x j` is not visible. The other two say that the faces at `x j` and at `x i` away from the tip are visible. The other signs follow, and `LocallyForThreeVerticesAtOneHeight` applies. The triangle is acute by `BaseIsAcuteForCoordinatesBelowOne`. -/
def LocallyForThreeVerticesAtOneHeightOverTheFoot : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c D : Fin 3 → ℝ) (F : ℝ³) (W Δ : ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) → (∀ i l, i ≠ l → q i l < 1) →
    ∑ l, c l = 1 → F = ∑ l, c l • (![x 0, x 1, x 2] l - x 6) → (∀ i j, ⟪F, ![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j⟫ = 0) → W = ‖F‖ ^ 2 →
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → D i = ⟪![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] i⟫) → Δ = D 0 * D 1 + D 1 * D 2 + D 2 * D 0 →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      R i * W * (D i + D j) < c k * (q i k - c k * R i) * Δ →
      R i * W * (D j * (R k / (q k i - c i * R k)) - (D i + D j) * (R i / (q i k - c k * R i))) < (q i k - c k * R i) * Δ →
      R i * W * (D i * (R k / (q k j - c j * R k)) - (D i + D j) * (R j / (q j k - c k * R j))) < (q i k - c k * R i) * Δ →
      IsLocallyRupert (Finset.univ.image x)

/-- **Two coordinates with a sum below one, and two products of piercing numbers.** The solid is as in `LocallyForThreeVerticesAtOneHeightOverTheFoot`: the sum of the piercing numbers is `1`, and their point is the foot of the altitude from the tip. Suppose that `q i i + q i j < 1` and that two
inequalities between `q` and `c` hold. Then the solid is locally Rupert, for all shapes of the triangle. In particular, this is so if `c i * c k ≤ c j`, `c j * c k ≤ c i`, and `R i < q i k - c k * R i`.

Why: If the solid is not locally Rupert, then the angles at the tip are not acute (`NoAcuteAngleAtTipOfNotLocally`). So `W * D l` is at most `Δ` times the product of the other two piercing numbers. This gives the three inequalities of `LocallyForThreeVerticesAtOneHeightOverTheFoot`. -/
def LocallyForTwoCoordinatesAndTwoProducts : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) → (∀ i l, i ≠ l → q i l < 1) →
    ∑ l, c l = 1 → (∀ i j, ⟪∑ l, c l • (![x 0, x 1, x 2] l - x 6), ![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j⟫ = 0) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → q i i + q i j < 1 → R i * (c i * c k) ≤ c j * (q i k - c k * R i) → R i * (c j * c k) ≤ c i * (q i k - c k * R i) → IsLocallyRupert (Finset.univ.image x)

end ThreeVerticesAtOneHeight

end MinimalityExtra
