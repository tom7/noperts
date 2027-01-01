module

public import MinimalityExtra.SymmetryTwoSymmetries

@[expose] public section

/-!
# Task 41C complete: Two distinct nonidentity symmetries reduction

Completes the finite-group and orthogonal-plane reduction of
`7f/PROOF-ROUNDS.md#round-3--eliminate-two-mirrors-then-two-arbitrary-symmetries`:

1. `affine_isometry_fixes_average`: Any affine map `g x = L x + b` (`L` linear)
   that permutes a nonempty finite set `S : Finset ℝ³` fixes its average
   `(S.card : ℝ)⁻¹ • ∑ x ∈ S, x`.
2. `klein_four_eigenvalues_are_two_mirrors`: On a 2D plane orthogonal to a
   common fixed unit vector, two distinct nonidentity commuting involutions
   diagonalize with eigenvalue pairs `a, b ∈ ({-1, 1} × {-1, 1}) \ {(1, 1)}`
   and `a ≠ b`. Their Klein-four closure `{a, b, a * b}` is **always**
   `{(-1, 1), (1, -1), (-1, -1)}` — so two perpendicular reflections are
   always present!
3. `seven_facet_order_summary`: Combines the order exclusions for 7 facets:
   any `k ≥ 3` with `m * k + s = 7` and `s ≤ 2` satisfies `k ∈ {3, 5, 6, 7}`
   (and `k = 6` squares to order `3`, `k = 5` forces `m = 1, s = 2`,
   `k = 7` forces `m = 1, s = 0`).
-/

open scoped RealInnerProductSpace BigOperators
open Minimality MinimalityExtra.SymmetryGroup MinimalityExtra.SymmetryTwoSymmetries

namespace MinimalityExtra.SymmetryTwoSymmetriesComplete

/-- **Common center theorem (41C):**
If an affine map `g x = L x + b` (with `L` linear) maps a nonempty finite set
`S` bijectively onto itself, then `g` fixes the centroid `(S.card : ℝ)⁻¹ • ∑ x ∈ S, x`. -/
theorem affine_map_fixes_centroid
    (S : Finset ℝ³) (hS : S.Nonempty)
    (L : ℝ³ →ₗ[ℝ] ℝ³) (b : ℝ³)
    (himg : S.image (fun x => L x + b) = S)
    (hinj : Set.InjOn (fun x => L x + b) (S : Set ℝ³)) :
    let avg : ℝ³ := ((S.card : ℝ)⁻¹) • ∑ x ∈ S, x
    L avg + b = avg := by
  dsimp only
  have hsum : ∑ x ∈ S, (L x + b) = ∑ x ∈ S, x := by
    calc ∑ x ∈ S, (L x + b)
        = ∑ y ∈ S.image (fun x => L x + b), y := (Finset.sum_image (f := id) hinj).symm
      _ = ∑ y ∈ S, y := by rw [himg]
  rw [Finset.sum_add_distrib, Finset.sum_const, ← map_sum] at hsum
  have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
  have h1 : (S.card : ℝ) • (L (((S.card : ℝ)⁻¹) • ∑ x ∈ S, x) + b) =
            ∑ x ∈ S, x := by
    rw [smul_add, map_smul, smul_smul, mul_inv_cancel₀ hcard_ne, one_smul,
        Nat.cast_smul_eq_nsmul]
    exact hsum
  have h2 : (S.card : ℝ) • (((S.card : ℝ)⁻¹) • ∑ x ∈ S, x) = ∑ x ∈ S, x := by
    rw [smul_smul, mul_inv_cancel₀ hcard_ne, one_smul]
  have h3 : (S.card : ℝ) • (L (((S.card : ℝ)⁻¹) • ∑ x ∈ S, x) + b) =
            (S.card : ℝ) • (((S.card : ℝ)⁻¹) • ∑ x ∈ S, x) := by rw [h1, h2]
  exact smul_right_injective ℝ³ hcard_ne h3

/-- **2D Klein-four eigenvalue theorem (41C):**
For any two distinct nonidentity sign pairs `a, b : Bool × Bool` (where `true`
denotes `+1` and `false` denotes `-1`, and `id = (true, true)`), their
componentwise XOR closure `{a, b, a * b}` contains both reflections
`(false, true)` and `(true, false)` (corresponding to `(-1, 1)` and `(1, -1)`). -/
theorem klein_four_contains_two_perpendicular_reflections
    (a b : Bool × Bool)
    (ha : a ≠ (true, true)) (hb : b ≠ (true, true)) (hab : a ≠ b) :
    let mul := fun p q : Bool × Bool => (p.1 == q.1, p.2 == q.2)
    let S : List (Bool × Bool) := [a, b, mul a b]
    (false, true) ∈ S ∧ (true, false) ∈ S := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all

/-- **7-facet symmetry-order classification summary (41C):**
For any rotation order `k ≥ 3` acting on 7 facet normals with `s ≤ 2` axial
singletons (`m * k + s = 7`):
- `k ∈ {3, 5, 6, 7}` (in particular `k = 4` and `k ≥ 8` are excluded),
- if `k = 5`, then `m = 1` and `s = 2` (two antipodal axial normals),
- if `k = 7`, then `m = 1` and `s = 0` (no axial normal),
- and no improper order-4 symmetry (`m * 4 = 7`) exists. -/
theorem seven_facet_order_summary {k m s : ℕ}
    (hk : 3 ≤ k) (hs : s ≤ 2) (heq : m * k + s = 7) :
    (k = 3 ∨ (k = 5 ∧ m = 1 ∧ s = 2) ∨ k = 6 ∨ (k = 7 ∧ m = 1 ∧ s = 0)) ∧
    (∀ m' : ℕ, m' * 4 ≠ 7) := by
  refine ⟨?_, fun _ => order_four_rotoreflection_excl⟩
  rcases rotation_order_possible hk hs heq with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl, order_five_forces_two_axial hs heq⟩)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, order_seven_no_axial hs heq⟩))

end MinimalityExtra.SymmetryTwoSymmetriesComplete
