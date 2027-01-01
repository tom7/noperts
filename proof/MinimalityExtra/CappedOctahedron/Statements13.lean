module

public import MinimalityExtra.CappedOctahedron.Statements11

/-!
# Statements about octahedra with one capped face (type 34), part 13: views in the planes of two faces

The solid is an octahedron with a cap `x 6` (the tip) on the face `x 0`, `x 1`, `x 2` (the base), with all ten faces. In the doc comments `P 0`, `P 1`, `P 2` are the
vertices of the base, `Q 0`, `Q 1`, `Q 2` are `x 3`, `x 4`, `x 5`, and `T` is the tip. A face with two vertices of the base and one vertex `Q i` is a side face.
The planes of the three side faces meet at a point `C`, and the numbers are coordinates from `C`:

- `Q i - C = ∑ j, q i j • (P j - C)`, where `q i i = 0`, the other two entries of a row are positive, and their sum is larger than `1`;
- `T - C = ∑ j, d j • (P j - C)`, where `∑ j, d j < 1`, which says that the tip is beyond the base.

The indices `i`, `j`, `k` are `0`, `1`, `2` in any order. The plane of the face `Q 0 Q 1 Q 2` consists of the points `C + ∑ l, y l • (P l - C)` with
`α y i + β y j + γ y k = 1`. This is said by the three equations for `α`, `β`, `γ`.

A view is a vector `u`, and the height of a vertex is its inner product with `u`. Every statement asks for inequalities between numbers, which say which faces are
seen, and for a few inequalities between heights. The conclusion is that the solid is locally Rupert. The proofs are in `FacePlaneViews`.

The examples use `C = 0` and the numbers `q 0 = (0, 9/8, 1/4)`, `q 1 = (7/8, 0, 3/4)`, `q 2 = (3/4, 3/4, 0)`, `d = (1/8, 3/8, 1/8)`, `i, j, k = 0, 1, 2`, and
`α = 10/17`, `β = 38/51`, `γ = 11/17`. The base is given as the three columns of a matrix.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace

/-- **A view along two faces.** The view is `u = α (P k - C) - γ (P i - C)`. It is parallel to the face `Q Q Q` and to the side face with the vertices
`P i`, `P k`, `Q j`, so both faces are seen edge-on. Suppose that `q k j < q i j`, that `0 < α < γ`, and that the tip satisfies `0 ≤ d i`, `0 < d j` and
`d k γ < (1 - d i - d j) α`. If `Q i` is higher than `P j`, which is higher than the tip, and `Q j` or the tip is higher than `P i`, then the solid is
locally Rupert.

Example: The solid with the unit vectors as base.

Why: The two faces give two sides of the outline of the shadow that can be turned, and the three rows between heights say that the rest of the solid stays
inside this outline. -/
def CappedOctahedronViewAlongTwoFacesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (C : ℝ³) (q : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - C = ∑ j, q i j • (![x 0, x 1, x 2] j - C)) → (∀ i, q i i = 0) → (∀ i j, i ≠ j → 0 < q i j) → (∀ i, 1 < ∑ j, q i j) →
    x 6 - C = ∑ j, d j • (![x 0, x 1, x 2] j - C) → ∑ j, d j < 1 →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ α β γ : ℝ,
    β * q i j + γ * q i k = 1 → α * q j i + γ * q j k = 1 → α * q k i + β * q k j = 1 →
    q k j < q i j → 0 ≤ d i → 0 < d j → 0 < α → α < γ → d k * γ < (1 - d i - d j) * α →
    let P := ![x 0, x 1, x 2]
    let Q := ![x 3, x 4, x 5]
    let u := α • (P k - C) - γ • (P i - C)
    0 < ⟪u, Q i - P j⟫ → 0 < ⟪u, P j - x 6⟫ → (0 < ⟪u, Q j - P i⟫ ∨ 0 < ⟪u, x 6 - P i⟫) → IsLocallyRupert (Finset.univ.image x)

/-- **The heights at the view along two faces, if the solid is not locally Rupert.** With the view and the numbers of
`CappedOctahedronViewAlongTwoFacesLocally`, one of three things holds: `Q i` is not higher than `P j`, or `P j` is not higher than the tip, or neither `Q j` nor the
tip is higher than `P i`.

Example: The solid with the unit vectors as base has all three rows of the theorem, and it is locally Rupert.

Why: This is `CappedOctahedronViewAlongTwoFacesLocally` read backwards. -/
def CappedOctahedronHeightsAtTheViewAlongTwoFaces : Prop :=
  ∀ (x : Fin 7 → ℝ³) (C : ℝ³) (q : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - C = ∑ j, q i j • (![x 0, x 1, x 2] j - C)) → (∀ i, q i i = 0) → (∀ i j, i ≠ j → 0 < q i j) → (∀ i, 1 < ∑ j, q i j) →
    x 6 - C = ∑ j, d j • (![x 0, x 1, x 2] j - C) → ∑ j, d j < 1 →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ α β γ : ℝ,
    β * q i j + γ * q i k = 1 → α * q j i + γ * q j k = 1 → α * q k i + β * q k j = 1 →
    q k j < q i j → 0 ≤ d i → 0 < d j → 0 < α → α < γ → d k * γ < (1 - d i - d j) * α →
    let P := ![x 0, x 1, x 2]
    let Q := ![x 3, x 4, x 5]
    let u := α • (P k - C) - γ • (P i - C)
    ¬ IsLocallyRupert (Finset.univ.image x) → ⟪u, Q i⟫ ≤ ⟪u, P j⟫ ∨ ⟪u, P j⟫ ≤ ⟪u, x 6⟫ ∨ (⟪u, Q j⟫ ≤ ⟪u, P i⟫ ∧ ⟪u, x 6⟫ ≤ ⟪u, P i⟫)

/-- **A view along the face `Q Q Q`, or from behind it.** The view is `u = s (P i - C) + t (P j - C) + (P k - C)` with `s < 0` and `α s + β t + γ ≤ 0`. The
other inequalities say which faces are seen. There are two cases.

- If `t ≤ 0`, the outline is the pentagon `P i, Q j, Q i, P j, T`. The heights are as in `CappedOctahedronViewAlongTwoFacesLocally`.
- If `0 < t`, the outline is the hexagon `P i, P k, Q j, Q i, P j, T`. The heights increase from the tip to `P j`, `Q i`, `Q j`, and `P i` is lower than `P k` or than
  the tip.

No entry `q i j` has to be large.

Examples: For the pentagon, the unit vectors as base, `s = -11/10`, `t = 0`. For the hexagon, the base with the matrix rows `(1, 0, 2)`, `(0, 5, -1)`, `(0, 1, 4)`,
`s = -2`, `t = 1/5`.

Why: A small turn that sees the face `Q Q Q` from behind keeps this outline, and the heights keep the other vertices inside. -/
def CappedOctahedronViewAlongTheOppositeFaceLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (C : ℝ³) (q : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - C = ∑ j, q i j • (![x 0, x 1, x 2] j - C)) → (∀ i, q i i = 0) → (∀ i j, i ≠ j → 0 < q i j) → (∀ i, 1 < ∑ j, q i j) →
    x 6 - C = ∑ j, d j • (![x 0, x 1, x 2] j - C) → ∑ j, d j < 1 →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ α β γ s t : ℝ,
    β * q i j + γ * q i k = 1 → α * q j i + γ * q j k = 1 → α * q k i + β * q k j = 1 →
    α * s + β * t + γ ≤ 0 → s < 0 → d j * s + (1 - d i - d k) * t + d j < 0 → (1 - d j - d k) * s + d i * t + d i < 0 →
    0 < d k * s + d k * t + (1 - d i - d j) → 0 < q i j * (1 - q j k) * s + q j i * (1 - q i k) * t + q i j * q j i →
    q i k * (1 - q k j) * s + q i k * q k i * t - q k i * (q i j - 1) < 0 →
    let P := ![x 0, x 1, x 2]
    let Q := ![x 3, x 4, x 5]
    let u := s • (P i - C) + t • (P j - C) + (P k - C)
    (t ≤ 0 → q j k * q k j * s + q j k * (1 - q k i) * t + q k j * (1 - q j i) < 0 →
      0 < ⟪u, Q i - P j⟫ → 0 < ⟪u, P j - x 6⟫ → (0 < ⟪u, Q j - P i⟫ ∨ 0 < ⟪u, x 6 - P i⟫) → IsLocallyRupert (Finset.univ.image x)) ∧
    (0 < t → 0 < ⟪u, Q j - Q i⟫ → 0 < ⟪u, Q i - P j⟫ → 0 < ⟪u, P j - x 6⟫ → (0 < ⟪u, P k - P i⟫ ∨ 0 < ⟪u, x 6 - P i⟫) →
      IsLocallyRupert (Finset.univ.image x))

/-- **A view with two parallel sides.** The view `u = B (P j - C) - A (P i - C)` is parallel to the side face through `P i`, `P j`, `Q k`. The numbers
`A = d k q j i + (1 - q j k) d i` and `B = (1 - q j k) (1 - d j)` are chosen such that the edge `Q j P k` is parallel to the edge `T P j` in the shadow. Suppose that
`q j k < 1`, `0 ≤ d i`, `0 < d j`, `0 < d k`, and that the four inequalities for `A` and `B` hold. If `P k` and the tip are lower than `Q j` and `Q k`, and `P k` is lower
than `P j`, then the solid is locally Rupert. No entry `q i j` has to be large.

Example: The base with the matrix rows `(10, 9, 0)`, `(0, 0, 1)`, `(1, 1, 0)`.

Why: The outline is a pentagon with two parallel sides, and the two arcs between these sides are at different heights. -/
def CappedOctahedronViewWithParallelSidesLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (C : ℝ³) (q : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - C = ∑ j, q i j • (![x 0, x 1, x 2] j - C)) → (∀ i, q i i = 0) → (∀ i j, i ≠ j → 0 < q i j) → (∀ i, 1 < ∑ j, q i j) →
    x 6 - C = ∑ j, d j • (![x 0, x 1, x 2] j - C) → ∑ j, d j < 1 →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ α β γ : ℝ,
    β * q i j + γ * q i k = 1 → α * q j i + γ * q j k = 1 → α * q k i + β * q k j = 1 →
    q j k < 1 → 0 ≤ d i → 0 < d j → 0 < d k →
    let A := d k * q j i + (1 - q j k) * d i
    let B := (1 - q j k) * (1 - d j)
    A < B → (1 - q k i) * B < q k j * A → q i j * (1 - q j k) * A < q j i * (1 - q i k) * B → α * A < β * B →
    let P := ![x 0, x 1, x 2]
    let Q := ![x 3, x 4, x 5]
    let u := B • (P j - C) - A • (P i - C)
    0 < ⟪u, Q j - P k⟫ → 0 < ⟪u, Q j - x 6⟫ → 0 < ⟪u, Q k - P k⟫ → 0 < ⟪u, Q k - x 6⟫ → 0 < ⟪u, P j - P k⟫ →
      IsLocallyRupert (Finset.univ.image x)

/-- **The heights at the view with parallel sides, if the solid is not locally Rupert.** With the view and the numbers of
`CappedOctahedronViewWithParallelSidesLocally`, suppose that `P j` is at least as high as `Q k`, and that `P k` is at least as high as the tip. Then `P k` is at least
as high as `Q k` or as high as `Q j`.

Example: The base with the matrix rows `(10, 9, 0)`, `(0, 0, 1)`, `(1, 1, 0)` is locally Rupert, and there both `Q j` and `Q k` are higher than `P k`.

Why: This is `CappedOctahedronViewWithParallelSidesLocally` read backwards. The other three inequalities between heights of that statement follow. -/
def CappedOctahedronHeightsAtTheViewWithParallelSides : Prop :=
  ∀ (x : Fin 7 → ℝ³) (C : ℝ³) (q : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - C = ∑ j, q i j • (![x 0, x 1, x 2] j - C)) → (∀ i, q i i = 0) → (∀ i j, i ≠ j → 0 < q i j) → (∀ i, 1 < ∑ j, q i j) →
    x 6 - C = ∑ j, d j • (![x 0, x 1, x 2] j - C) → ∑ j, d j < 1 →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ α β γ : ℝ,
    β * q i j + γ * q i k = 1 → α * q j i + γ * q j k = 1 → α * q k i + β * q k j = 1 →
    q j k < 1 → 0 ≤ d i → 0 < d j → 0 < d k →
    let A := d k * q j i + (1 - q j k) * d i
    let B := (1 - q j k) * (1 - d j)
    A < B → (1 - q k i) * B < q k j * A → q i j * (1 - q j k) * A < q j i * (1 - q i k) * B → α * A < β * B →
    let P := ![x 0, x 1, x 2]
    let Q := ![x 3, x 4, x 5]
    let u := B • (P j - C) - A • (P i - C)
    ⟪u, Q k⟫ ≤ ⟪u, P j⟫ → ⟪u, x 6⟫ ≤ ⟪u, P k⟫ → ¬ IsLocallyRupert (Finset.univ.image x) → ⟪u, Q k⟫ ≤ ⟪u, P k⟫ ∨ ⟪u, Q j⟫ ≤ ⟪u, P k⟫

/-- **A pentagon view along a side face, or from behind it.** The face is `P k Q j Q i`, and the view is `u = a (P i - C) + b (P j - C) + w (P k - C)` with
`a < 0`, `0 < b`, `w < 0`. The outline is the pentagon `P i, P k, Q i, P j, Q k`. If the heights increase from `P i` to `P k` and to `Q i`, and `Q k` is lower than `P i` or
than `P j`, then the solid is locally Rupert. No entry `q i j` has to be large.

Example: The base with the matrix rows `(1, 10, 0)`, `(0, 3, 2)`, `(-1, 1, 0)`, and `a = -2`, `b = 1/5`, `w = -3/10`.

Why: A small turn that sees the face from behind keeps this outline, and the heights keep the other vertices inside. -/
def CappedOctahedronPentagonViewAlongASideFaceLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (C : ℝ³) (q : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ),
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) →
    (∀ i, ![x 3, x 4, x 5] i - C = ∑ j, q i j • (![x 0, x 1, x 2] j - C)) → (∀ i, q i i = 0) → (∀ i j, i ≠ j → 0 < q i j) → (∀ i, 1 < ∑ j, q i j) →
    x 6 - C = ∑ j, d j • (![x 0, x 1, x 2] j - C) → ∑ j, d j < 1 →
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    ∀ a b w : ℝ,
    q i j * (1 - q j k) * a + q j i * (1 - q i k) * b + q i j * q j i * w ≤ 0 → a < 0 → 0 < b → w < 0 →
    d j * a + (1 - d i - d k) * b + d j * w < 0 → q j k * q k j * a + q j k * (1 - q k i) * b + q k j * (1 - q j i) * w < 0 →
    q i k * (1 - q k j) * a + q i k * q k i * b - q k i * (q i j - 1) * w < 0 →
    let P := ![x 0, x 1, x 2]
    let Q := ![x 3, x 4, x 5]
    let u := a • (P i - C) + b • (P j - C) + w • (P k - C)
    0 < ⟪u, P k - P i⟫ → 0 < ⟪u, Q i - P k⟫ → (0 < ⟪u, P i - Q k⟫ ∨ 0 < ⟪u, P j - Q k⟫) → IsLocallyRupert (Finset.univ.image x)

end MinimalityExtra
