module

public import MinimalityExtra.CappedOctahedron.Statements6

/-!
# Statements about octahedra with one capped face (type 34), part 7

Definitions of propositions (`def ... : Prop`) in the namespace and the style of `MinimalityExtra.lean`. The proofs are in
`MinimalityExtra/OneWrongSignSeparatedView.lean`. The letters are those of part 6: `P l = x l - x 6` are the edges from the tip,
`Q a = x (3 + a) - x 6 = ∑ b, q a b • P b` with `q a b < 1` for `a ≠ b`, and `G l` is the normal of the face with only `x l` next to the tip, scaled
such that `⟪G l, P l⟫ = 1`. In addition `W = Q k - P i` is the edge from `x i` to `x (3 + k)`. "Higher" means higher in the direction `W`.

The proofs of the last two statements are in `MinimalityExtra/NearSide`.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

section OneWrongSignSeparatedView

/-! ## One wrong sign: the view next to the edge from `x i` to `x (3 + k)` -/

/-- **Four heights along an edge.** The product of the normal at `x i` with `P j` is negative, and the one of the normal at `x k` with `P j` is not.
If `x j` is higher than `x (3 + k)`, and `x (3 + k)` is higher than `x k`, `x (3 + j)` and the tip, then the solid is locally Rupert. The other
four products of normals and the angles at the tip do not matter.

Why: Look along the edge from `x i` to `x (3 + k)`, moved a little against `P j`. The outline is the hexagon `x j`, `x (3 + k)`, `x i`, `x (3 + j)`,
`x k`, `x 6`. The short side from `x (3 + k)` to `x i` is almost parallel to the side from `x 6` to `x j`, and after one more small turn `x (3 + k)` is
the corner farthest from that side. Its height separates `x j` from the other four corners, so `FarthestCornerAtSeparatingHeightLocally` applies. -/
def FourHeightsAlongACapEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    let P : Fin 3 → ℝ³ := fun i => ![x 0, x 1, x 2] i - x 6
    let Q : Fin 3 → ℝ³ := fun i => ![x 3, x 4, x 5] i - x 6
    (∀ i, Q i = ∑ j, q i j • P j) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ G : Fin 3 → ℝ³, (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) → (∀ l, ⟪G l, P l⟫ = 1) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    let W : ℝ³ := Q k - P i
    ⟪G i, P j⟫ < 0 →
    0 ≤ ⟪G k, P j⟫ →
    ⟪W, Q k⟫ < ⟪W, P j⟫ →
    ⟪W, P k⟫ < ⟪W, Q k⟫ →
    ⟪W, Q j⟫ < ⟪W, Q k⟫ →
    0 < ⟪W, Q k⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **Three heights along an edge.** With the product row `0 ≤ ⟪P i - Q k, Q i - P j⟫` the height of `x j` is not needed: The three inequalities for
`x (3 + k)` suffice. They say that the angles at `x (3 + k)` in the triangles of `x i`, `x (3 + k)` and `x k`, `x (3 + j)` or `x 6` are acute.

Why: The product row says that `x (3 + i)` is not higher than `x j`. Together with `0 < ⟪W, Q k⟫` this puts `x j` above `x (3 + k)`. -/
def ThreeHeightsAlongACapEdgeLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    let P : Fin 3 → ℝ³ := fun i => ![x 0, x 1, x 2] i - x 6
    let Q : Fin 3 → ℝ³ := fun i => ![x 3, x 4, x 5] i - x 6
    (∀ i, Q i = ∑ j, q i j • P j) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ G : Fin 3 → ℝ³, (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) → (∀ l, ⟪G l, P l⟫ = 1) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    let W : ℝ³ := Q k - P i
    ⟪G i, P j⟫ < 0 →
    0 ≤ ⟪G j, P i⟫ →
    0 ≤ ⟪G k, P j⟫ →
    0 ≤ ⟪P i - Q k, Q i - P j⟫ →
    ⟪W, P k⟫ < ⟪W, Q k⟫ →
    ⟪W, Q j⟫ < ⟪W, Q k⟫ →
    0 < ⟪W, Q k⟫ →
    IsLocallyRupert (Finset.univ.image x)

/-- **The corner `x j` is the highest.** On the near side of the cap, with at most one wrong sign, a solid that is not locally Rupert has `x j` higher
than `x k`, `x (3 + j)`, `x (3 + k)` and the tip. The first inequality is stronger than `0 < ⟪W, P j⟫`; it is used for the others.

Why: A row through two piercing points and a row of an altitude, with fitting weights, give the first inequality. The shape enters through one
inequality between two piercing numbers (`BaseEdgePiercingForCoordinatesBelowOne`), which needs the near side. The other parts follow with the product
row. -/
def HighestCornerAlongCapEdgeOfNotLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    let P : Fin 3 → ℝ³ := fun i => ![x 0, x 1, x 2] i - x 6
    let Q : Fin 3 → ℝ³ := fun i => ![x 3, x 4, x 5] i - x 6
    (∀ i, Q i = ∑ j, q i j • P j) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ G : Fin 3 → ℝ³, (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) → (∀ l, ⟪G l, P l⟫ = 1) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    let W : ℝ³ := Q k - P i
    ∀ h : ℝ³,
    ⟪G i, P j⟫ ≤ 0 →
    0 < ⟪G i, P k⟫ →
    0 < ⟪G j, P i⟫ →
    0 < ⟪G j, P k⟫ →
    0 < ⟪G k, P i⟫ →
    0 < ⟪G k, P j⟫ →
    IsOuterNormal x {3, 4, 5} h →
    ⟪h, P j⟫ ≤ ⟪h, P k⟫ →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    q i i / (q i j + q i k - 1) * -⟪W, P i⟫ + q k k * ⟪P j, P j⟫ ≤ ⟪W, P j⟫ ∧
      0 < ⟪W, P j⟫ ∧ ⟪W, P k⟫ < ⟪W, P j⟫ ∧ ⟪W, Q j⟫ < ⟪W, P j⟫ ∧ ⟪W, Q k⟫ < ⟪W, P j⟫

/-- **Three acute angles at `x (3 + k)`.** One wrong sign, strictly, on the near side of the cap. This is equivalent to `OneWrongSignOnNearSideLocally`, see
`nearSideOfThreeAcuteAngles`.

Why: Each angle is an inequality between real numbers. It follows from a few heights that are known if the solid is not locally Rupert, multiplied by positive
numbers. What remains are signs of polynomials on cubes, which are checked with about 100 boxes. -/
def ThreeAcuteAnglesOfNotLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    let P : Fin 3 → ℝ³ := fun i => ![x 0, x 1, x 2] i - x 6
    let Q : Fin 3 → ℝ³ := fun i => ![x 3, x 4, x 5] i - x 6
    (∀ i, Q i = ∑ j, q i j • P j) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ G : Fin 3 → ℝ³, (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) → (∀ l, ⟪G l, P l⟫ = 1) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    let W : ℝ³ := Q k - P i
    ∀ h : ℝ³,
    ⟪G i, P j⟫ < 0 →
    0 < ⟪G i, P k⟫ →
    0 < ⟪G j, P i⟫ →
    0 < ⟪G j, P k⟫ →
    0 < ⟪G k, P i⟫ →
    0 < ⟪G k, P j⟫ →
    IsOuterNormal x {3, 4, 5} h →
    ⟪h, P j⟫ ≤ ⟪h, P k⟫ →
    ¬ IsLocallyRupert (Finset.univ.image x) →
    ⟪W, P k⟫ < ⟪W, Q k⟫ ∧ ⟪W, Q j⟫ < ⟪W, Q k⟫ ∧ 0 < ⟪W, Q k⟫

/-- **One wrong sign on the near side of the cap.** All such solids are locally Rupert, for all lengths and angles. The sign is strict: `⟪G i, P j⟫ < 0`. The case
`⟪G i, P j⟫ = 0` is not included.

Why: The three angles of `ThreeAcuteAnglesOfNotLocally` are acute, and then a view along an edge of the cap shows a local passage. -/
def OneWrongSignOnNearSideLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    let P : Fin 3 → ℝ³ := fun i => ![x 0, x 1, x 2] i - x 6
    let Q : Fin 3 → ℝ³ := fun i => ![x 3, x 4, x 5] i - x 6
    (∀ i, Q i = ∑ j, q i j • P j) → (∀ i l, i ≠ l → q i l < 1) →
    ∀ G : Fin 3 → ℝ³, (∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) → (∀ l, ⟪G l, P l⟫ = 1) →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ h : ℝ³,
    ⟪G i, P j⟫ < 0 →
    0 < ⟪G i, P k⟫ →
    0 < ⟪G j, P i⟫ →
    0 < ⟪G j, P k⟫ →
    0 < ⟪G k, P i⟫ →
    0 < ⟪G k, P j⟫ →
    IsOuterNormal x {3, 4, 5} h →
    ⟪h, P j⟫ ≤ ⟪h, P k⟫ →
    IsLocallyRupert (Finset.univ.image x)

end OneWrongSignSeparatedView

end MinimalityExtra
