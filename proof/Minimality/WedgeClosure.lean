module

public import Minimality.TailRowsEG

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.WedgeClosure

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE Minimality.TailRow2346 Minimality.TailRowsEG

/-- (1) Wedge direction: `n = α a + β b` (α, β ≥ 0, α + β > 0), `0 < det[a,b,ρ]` gives
`0 < n . (b x ρ + ρ x a)`. -/
theorem wedge_dir_pos {a b ρ n : Fin 3 → ℝ} (hab : 0 < (Matrix.of ![a, b, ρ]).det)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β) (hn : n = α • a + β • b) :
    0 < dotp n (cr3 b ρ + cr3 ρ a) := by
  have key : dotp n (cr3 b ρ + cr3 ρ a) = (α + β) * (Matrix.of ![a, b, ρ]).det := by
    subst hn
    simp only [dotp, cr3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [key]; exact mul_pos hαβ hab

/-- (2) Closure of a cell cone when every vanishing cell normal lies in the cone of `a`, `b`. -/
theorem mem_closure_cellSet_wedge {k : ℕ} [NeZero k] {Y : Finset (Fin 3 → ℝ)}
    {y : ZMod k → Fin 3 → ℝ} {ρ a b : Fin 3 → ℝ} (hab : 0 < (Matrix.of ![a, b, ρ]).det)
    (h : ∀ i : ZMod k, ∀ v ∈ Y, v ≠ y i → v ≠ y (i + 1) →
      0 < (Matrix.of ![y (i + 1) - y i, v - y i, ρ]).det ∨
      ((Matrix.of ![y (i + 1) - y i, v - y i, ρ]).det = 0 ∧
        ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
          cr3 (y (i + 1) - y i) (v - y i) = α • a + β • b)) :
    (∃ q₀, q₀ ∈ cellSet Y y) ∧ ρ ∈ closure (cellSet Y y) := by
  refine mem_closure_cellSet_dir (d := cr3 b ρ + cr3 ρ a) ?_
  intro i v hv h1 h2
  rcases h i v hv h1 h2 with hp | ⟨hz, α, β, hα, hβ, hαβ, hn⟩
  · exact Or.inl hp
  · refine Or.inr ⟨hz, ?_⟩
    rw [det_eq_dot]
    exact wedge_dir_pos hab hα hβ hαβ hn

/-! ### Row (4) weak literal -/

lemma L1 (Y : Fin 7 → Fin 3 → ℝ) (v u : Fin 7) :
    dotp (nE Y) (Y v - Y u) = dF Y u - dF Y v := by
  simp only [dotp, nE, cr3, dF, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
  ring

lemma L2 (Y : Fin 7 → Fin 3 → ℝ) (v u : Fin 7) :
    dotp (nG Y) (Y v - Y u) = dBk Y v - dBk Y u := by
  simp only [dotp, nG, cr3, dBk, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
  ring

/-! ### (3) weak row (4) -/

/-! ### (4) exact point ON the stratum `F4 = F6` -/

end Minimality.WedgeClosure
