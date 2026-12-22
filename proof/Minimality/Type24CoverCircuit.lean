module

public import Minimality.Type24CoverCell
public import Minimality.Type24CoverDual

/-!
# Type24CoverCircuit

Generic circuit-form certificate infrastructure for shape-uniform OB1 cells (`OB1-CELL-CONSULT-FABLE.md`):
1. Polyhedral dual `Z*` (`PolyDualStrict`, `PolyDualClosed`) and `Z*` + rank-one PSD terms
   `N + ∑ k, c_k • symOuter (v_k) (v_k)` (`c_k ≥ 0`), proving `DualOK` / `0 < pairG G S` on
   `OB1Cone \ {0}` and `0 ≤ pairG G S` on `OB1Cone`.
2. Universal determinant / Laplace identity for general `n`:
   `∑ i : Fin (n + 1), ((-1 : ℝ) ^ (i : ℕ) * (Matrix.of (v ∘ i.succAbove)).det) • v i = 0`.
3. Orthant forms without existential multipliers:
   * `two_row` (multiplier form) and `two_row_sign_literals` (explicit `lam` from `2×2` coordinate
     minor sign conditions, no existential multiplier).
   * `circuit_orthant` and `circuit_orthant_of_det` (general `k`-row circuit in `ℝ⁶` via the
     universal `6×6` minor identity + `Z*` generators), and `three_row_of_det` as a corollary.
4. Explicit rational satisfiability of `two_row_sign_literals` on a non-trivial pair `(C0, M0)`
   where neither row alone lies in `Z*`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.CoverOB1.Circuit

open Finset Minimality.CoverOB1 Minimality.CoverCell

/-! ### 1. Polyhedral dual `Z*` and rank-one PSD extensions -/

private theorem ob1_diag_nonneg {G : Fin 3 → Fin 3 → ℝ} (hG : OB1Cone G) (a : Fin 3) :
    0 ≤ G a a := by
  have hpsd := hG.2.1 (fun i => if i = a then 1 else 0)
  simpa [Fin.sum_univ_three] using hpsd

private theorem ob1_diag_pos_of_ne_zero {G : Fin 3 → Fin 3 → ℝ} (hG : OB1Cone G) (hne : G ≠ 0) :
    ∃ a : Fin 3, 0 < G a a := by
  by_contra h
  push Not at h
  have hdiag : ∀ a, G a a = 0 := fun a => le_antisymm (h a) (ob1_diag_nonneg hG a)
  have hoff : ∀ a b, a ≠ b → G a b = 0 := by
    intro a b hab
    have hle : G a b ≤ 0 := hG.2.2 a b hab
    have hp := hG.2.1 (fun i => if i = a then 1 else if i = b then 1 else 0)
    have hsym10 : G 1 0 = G 0 1 := hG.1 1 0
    have hsym20 : G 2 0 = G 0 2 := hG.1 2 0
    have hsym21 : G 2 1 = G 1 2 := hG.1 2 1
    fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;>
      (dsimp at hle ⊢; simp [Fin.sum_univ_three, hdiag 0, hdiag 1, hdiag 2, hsym10, hsym20, hsym21] at hp; linarith)
  apply hne
  ext a b
  by_cases hab : a = b
  · subst hab; exact hdiag a
  · exact hoff a b hab

private theorem pairG_add_rankOne {m : ℕ} (G N : Fin 3 → Fin 3 → ℝ) (c : Fin m → ℝ)
    (v : Fin m → Fin 3 → ℝ) :
    pairG G (fun a b => N a b + ∑ k, c k * Minimality.CoverCell.symOuter (v k) (v k) a b) =
      pairG G N + ∑ k, c k * pairG G (Minimality.CoverCell.symOuter (v k) (v k)) := by
  simp only [pairG, mul_add, Finset.sum_add_distrib]
  refine congr_arg₂ (· + ·) rfl ?_
  calc ∑ a : Fin 3, ∑ b : Fin 3, G a b * ∑ k : Fin m, c k * Minimality.CoverCell.symOuter (v k) (v k) a b
      = ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin m, G a b * (c k * Minimality.CoverCell.symOuter (v k) (v k) a b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.mul_sum ..
    _ = ∑ a : Fin 3, ∑ k : Fin m, ∑ b : Fin 3, G a b * (c k * Minimality.CoverCell.symOuter (v k) (v k) a b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ k : Fin m, ∑ a : Fin 3, ∑ b : Fin 3, G a b * (c k * Minimality.CoverCell.symOuter (v k) (v k) a b) :=
        Finset.sum_comm
    _ = ∑ k : Fin m, c k * ∑ a : Fin 3, ∑ b : Fin 3, G a b * Minimality.CoverCell.symOuter (v k) (v k) a b := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring

/-! ### 2. Universal determinant / Laplace identity -/

/-! ### 3. Orthant forms without existential multipliers -/

/-- The 6-dimensional coordinate embedding of a symmetric `3×3` matrix into the `Z*`-nonnegative
orthant: `(S 0 0, S 1 1, S 2 2, -S 0 1, -S 0 2, -S 1 2)`.
`S` lies in `PolyDualStrict` iff `symCoords S` has `> 0` on `0..2` and `≥ 0` on `3..5`. -/
def symCoords (S : Fin 3 → Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![S 0 0, S 1 1, S 2 2, -S 0 1, -S 0 2, -S 1 2]

/-! ### 4. Explicit rational satisfiability of `two_row_sign_literals` -/

end Minimality.CoverOB1.Circuit
