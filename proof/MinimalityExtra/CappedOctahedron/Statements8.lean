module

public import MinimalityExtra.CappedOctahedron.Statements7

/-!
# Statements about octahedra with one capped face (type 34), part 8

Definitions of propositions (`def ... : Prop`) in the namespace and the style of `MinimalityExtra.lean`. The proofs are in
`LargeEntryTheorem.lean` and `FreePentagonQuadrilateral.lean`. For one large entry the origin is not the tip, but the common point `C` of the planes of the three faces with two vertices of the first
triangle and one of the second: `P l = x l - C` and `Q l = x (3 + l) - C`. So `Q l` has only two coordinates in the basis `P`.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

section OneLargeEntry

/-! ## One large entry: a separated view given by a formula -/

/-- **One large entry.** The solid has the combinatorial type of an octahedron with one capped face. The planes of the faces `P j P k Q i`, `P i P k Q j`
and `P i P j Q k` meet at `C`. In the coordinates from `C`, one number `e i j` is at least `1`, and the other five are less than `1`. The view is
`w = p P k - r P i`, which is `c j (Q k - Q j) + e k j (P k - T)` for the tip `T`. So the sides `T P k` and `Q j Q k` are parallel on the screen. Suppose:
* `w` is at the end of the cell with the outline `T, P k, Q j, Q k, Q i, P j`. These are the four inequalities with `r` and `p`.
* `e i j (1 - e k i) < e k j (1 - e i k)`. This gives the outline `P k, P i, Q k, Q i` next to the view `P k`.
* There is a number `α` such that the view `P i - α P j + β P k`, parallel to the face `P k Q i Q j`, belongs to the same outline or is a limit of such
  views, and such that two more inequalities hold for `α`.

Then the solid is locally Rupert. Nothing is assumed about the lengths and the angles, so this is a test for the shape up to linear maps.

Why: Suppose that the solid is not locally Rupert. Outlines at the views `P i`, `P j`, `P k`, `w` and `P i - α P j + β P k` give nine inequalities for
inner products. They imply that `P k` and `Q j` are higher than the other four corners at the view `w`. Then `ParallelSidesAndArcsApartLocally` applies
next to `w`. -/
def OneLargeEntrySeparatedViewLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (C : ℝ³) (e : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    let P : Fin 3 → ℝ³ := fun i => ![x 0, x 1, x 2] i - C
    let Q : Fin 3 → ℝ³ := fun i => ![x 3, x 4, x 5] i - C
    ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    Q i = e i j • P j + e i k • P k → Q j = e j i • P i + e j k • P k → Q k = e k i • P i + e k j • P j →
    x 6 - C = c i • P i + c j • P j + c k • P k →
    1 ≤ e i j → (0 < e i k ∧ e i k < 1) → (0 < e j i ∧ e j i < 1) → (0 < e j k ∧ e j k < 1) → (0 < e k i ∧ e k i < 1) → (0 < e k j ∧ e k j < 1) →
    1 < e j i + e j k → 1 < e k i + e k j → (∀ l, 0 < c l) → c i + c j + c k < 1 →
    let p := e k j * (1 - c k) - e j k * c j
    let r := c j * (e j i - e k i) + e k j * c i
    r < p → c i * p < (1 - c j - c k) * r → p * (1 - e j i) < r * e j k →
    (e j k * e i j + e i k * e k j - e j k * e k j) * r < (e j i * e k j + e i j * e k i - e j i * e i j) * p →
    e i j * (1 - e k i) < e k j * (1 - e i k) →
    ∀ α : ℝ,
    let β := α * ((1 - e i k) / e i j) - (1 - e j k) / e j i
    0 ≤ β → α * (1 - c i - c k) ≤ c j * (1 + β) → e i k * (1 - e k j) ≤ α * (e i k * e k i) + β * (e k i * (e i j - 1)) →
    α * e j i ≤ 1 → (e j i - c i) * α ≤ c j →
    IsLocallyRupert (Finset.univ.image x)

end OneLargeEntry

section FreePentagonView

/-! ## A view with a free pentagon -/

/-- **A free pentagon view of an octahedron with a capped face.** Take an order `i`, `j`, `k` of the base of the cap, and write `b l`, `a l` for the
numbers of `B l` and `A l`. In the direction `u` (toward the viewer) the faces `x 6 B i B k`, `B i B k A j`, `B k A i A j` are seen from the front, and five
other faces from the back. Then the shadow is the pentagon `x 6`, `B k`, `A i`, `A j`, `B i`. Suppose that
* `A i`, `A j`, `B i` have increasing distances on the screen from the line through `x 6` and `B k`,
* the tip is the lowest corner, and `B i` is the second lowest one,
* the angle of the solid at the tip between the edges to `B i` and `B k` is at least 90 degrees.
Then the solid is locally Rupert. The other three corners can have their heights in any order, so there can be two peaks. Only eight of the ten
faces are used, and no sense of the triangle of the base is assumed. -/
def CappedOctahedronFreePentagonLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (u : ℝ³) (i j k : Fin 3),
    i ≠ j → j ≠ k → i ≠ k →
    let b : Fin 3 → Fin 7 := ![0, 1, 2]
    let a : Fin 3 → Fin 7 := ![3, 4, 5]
    (∀ t ∈ ([{6, b i, b k}, {b i, b k, a j}, {b k, a i, a j}] : List (Finset (Fin 7))), ∃ m, IsOuterNormal x t m ∧ 0 < ⟪m, u⟫) →
    (∀ t ∈ ([{6, b j, b k}, {b j, b k, a i}, {a i, a j, a k}, {b i, a j, a k}, {6, b i, b j}] : List (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m ∧ ⟪m, u⟫ < 0) →
    |det3 (x (b k) - x 6) (x (a i) - x 6) u| < |det3 (x (b k) - x 6) (x (a j) - x 6) u| →
    |det3 (x (b k) - x 6) (x (a j) - x 6) u| < |det3 (x (b k) - x 6) (x (b i) - x 6) u| →
    ⟪x 6, u⟫ < ⟪x (b i), u⟫ → ⟪x (b i), u⟫ < ⟪x (b k), u⟫ → ⟪x (b i), u⟫ < ⟪x (a i), u⟫ → ⟪x (b i), u⟫ < ⟪x (a j), u⟫ →
    ⟪x (b k) - x 6, x (b i) - x 6⟫ ≤ 0 → IsLocallyRupert (univ.image x)

/-- **The free pentagon without a condition on the angle.** The hypotheses are those of `CappedOctahedronFreePentagonLocally`, except that the angle at
the tip is not restricted. In its place: along the edge from the tip to `B d`, where `d` and `p` are `i` and `k` in some order, all vertices except
the tip, `B d`, `B p`, `B j` and one vertex `A l` project into the inside of the shadow of `x 6`, `B p`, `A l`, `B j`. -/
def FreePentagonOrTipQuadrilateralLocally : Prop :=
  ∀ (x : Fin 7 → ℝ³) (u : ℝ³) (i j k d p l : Fin 3),
    i ≠ j → j ≠ k → i ≠ k → (d = i ∧ p = k ∨ d = k ∧ p = i) →
    let b : Fin 3 → Fin 7 := ![0, 1, 2]
    let a : Fin 3 → Fin 7 := ![3, 4, 5]
    (∀ t ∈ ([{6, b i, b k}, {b i, b k, a j}, {b k, a i, a j}] : List (Finset (Fin 7))), ∃ m, IsOuterNormal x t m ∧ 0 < ⟪m, u⟫) →
    (∀ t ∈ ([{6, b j, b k}, {b j, b k, a i}, {a i, a j, a k}, {b i, a j, a k}, {6, b i, b j}] : List (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m ∧ ⟪m, u⟫ < 0) →
    |det3 (x (b k) - x 6) (x (a i) - x 6) u| < |det3 (x (b k) - x 6) (x (a j) - x 6) u| →
    |det3 (x (b k) - x 6) (x (a j) - x 6) u| < |det3 (x (b k) - x 6) (x (b i) - x 6) u| →
    ⟪x 6, u⟫ < ⟪x (b i), u⟫ → ⟪x (b i), u⟫ < ⟪x (b k), u⟫ → ⟪x (b i), u⟫ < ⟪x (a i), u⟫ → ⟪x (b i), u⟫ < ⟪x (a j), u⟫ →
    (∀ v ∈ univ.image x, v ≠ x 6 → v ≠ x (b d) → v ≠ x (b p) → v ≠ x (a l) → v ≠ x (b j) →
      ∃ s : ℝ, v + s • (x (b d) - x 6) ∈ intrinsicInterior ℝ (convexHull ℝ {x 6, x (b p), x (a l), x (b j)})) →
    IsLocallyRupert (univ.image x)

end FreePentagonView

end MinimalityExtra
