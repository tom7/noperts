module

public import Minimality.PStarPivot
public import Minimality.CornerEQCert

@[expose] public section

set_option autoImplicit false
-- generated per-cell lemmas (hygiene off) hide hypothesis uses from the linter
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace Minimality.TailRowsE

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows

private lemma det3_add_smul (a b u v : Fin 3 → ℝ) (ε : ℝ) :
    (Matrix.of ![a, b, u + ε • v]).det =
      (Matrix.of ![a, b, u]).det + ε * (Matrix.of ![a, b, v]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Closure of a cell cone by perturbing along a direction `d` that is strictly positive on every
vanishing cell determinant of `ρ`. -/
theorem mem_closure_cellSet_dir {k : ℕ} [NeZero k] {Y : Finset (Fin 3 → ℝ)}
    {y : ZMod k → Fin 3 → ℝ} {ρ d : Fin 3 → ℝ}
    (h : ∀ i : ZMod k, ∀ v ∈ Y, v ≠ y i → v ≠ y (i + 1) →
      0 < (Matrix.of ![y (i + 1) - y i, v - y i, ρ]).det ∨
      ((Matrix.of ![y (i + 1) - y i, v - y i, ρ]).det = 0 ∧
        0 < (Matrix.of ![y (i + 1) - y i, v - y i, d]).det)) :
    (∃ q₀, q₀ ∈ cellSet Y y) ∧ ρ ∈ closure (cellSet Y y) := by
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ρ + ε • d ∈ cellSet Y y := by
    have hfin : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i : ZMod k, ∀ v ∈ Y,
        v ≠ y i → v ≠ y (i + 1) → 0 < (Matrix.of ![y (i + 1) - y i, v - y i, ρ + ε • d]).det := by
      rw [Filter.eventually_all]; intro i
      rw [Filter.eventually_all_finset]; intro v hv
      by_cases h1 : v ≠ y i ∧ v ≠ y (i + 1)
      · rcases h i v hv h1.1 h1.2 with hp | ⟨hz, hd⟩
        · have hcont : Continuous fun ε : ℝ =>
              (Matrix.of ![y (i + 1) - y i, v - y i, ρ + ε • d]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            fun_prop
          have hlt : ∀ᶠ ε : ℝ in 𝓝 0, 0 < (Matrix.of ![y (i + 1) - y i, v - y i, ρ + ε • d]).det :=
            hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hp))
          have := Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))) hlt
          filter_upwards [this] with ε hε _ _ using hε
        · filter_upwards [self_mem_nhdsWithin] with ε hε _ _
          rw [det3_add_smul, hz, zero_add]; exact mul_pos hε hd
      · exact Filter.Eventually.of_forall fun ε a b => absurd ⟨a, b⟩ h1
    filter_upwards [hfin] with ε hε i v hv hvi hvi1 using hε i v hv hvi hvi1
  obtain ⟨ε, hq⟩ := hev.exists
  refine ⟨⟨_, hq⟩, Minimality.CornerEQ.mem_closure_cellSet hq fun i v hv h1 h2 => ?_⟩
  rcases h i v hv h1 h2 with hp | ⟨hz, _⟩
  · exact hp.le
  · exact hz.ge

set_option hygiene false in
macro "fprep" : tactic => `(tactic| (
  have h345 := H.h345
  have e3 := H.hx3
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  have e30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have := congrFun e3 0; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun e3 1; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have := congrFun e3 2; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 ⊢
  try simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at hx0
  try simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at hx1
  try simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at hx2
  rw [e30] at hw0
  rw [e31] at hw1
  rw [e32] at hw2
  rw [e30, e31, e32] at *))

set_option hygiene false in
macro "fclose" : tactic => `(tactic| first
  | linarith [a1, a2, a6, (neg_pos.mpr b1), (neg_pos.mpr b2), (neg_pos.mpr b3), (neg_pos.mpr b5), (neg_pos.mpr c1), (neg_pos.mpr c3), (neg_pos.mpr c4), (neg_pos.mpr c6), hs, ht, hst, (sub_pos.mpr hw0), (sub_pos.mpr hw1), (sub_pos.mpr hw2), d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6, p30, p31, p32, p40, p41, p42, p50, p51, p52]
  | linarith [a1, a2, a6, (neg_pos.mpr b1), (neg_pos.mpr b2), (neg_pos.mpr b3), (neg_pos.mpr b5), (neg_pos.mpr c1), (neg_pos.mpr c3), (neg_pos.mpr c4), (neg_pos.mpr c6), hs, ht, hst, (sub_pos.mpr hw0), (sub_pos.mpr hw1), (sub_pos.mpr hw2), d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6, p30, p31, p32, p40, p41, p42, p50, p51, p52, mul_pos a1 a1, mul_pos a1 a2, mul_pos a1 a6, mul_pos a1 (neg_pos.mpr b1), mul_pos a1 (neg_pos.mpr b2), mul_pos a1 (neg_pos.mpr b3), mul_pos a1 (neg_pos.mpr b5), mul_pos a1 (neg_pos.mpr c1), mul_pos a1 (neg_pos.mpr c3), mul_pos a1 (neg_pos.mpr c4), mul_pos a1 (neg_pos.mpr c6), mul_pos a1 hs, mul_pos a1 ht, mul_pos a1 hst, mul_pos a1 (sub_pos.mpr hw0), mul_pos a1 (sub_pos.mpr hw1), mul_pos a1 (sub_pos.mpr hw2), mul_pos a2 a2, mul_pos a2 a6, mul_pos a2 (neg_pos.mpr b1), mul_pos a2 (neg_pos.mpr b2), mul_pos a2 (neg_pos.mpr b3), mul_pos a2 (neg_pos.mpr b5), mul_pos a2 (neg_pos.mpr c1), mul_pos a2 (neg_pos.mpr c3), mul_pos a2 (neg_pos.mpr c4), mul_pos a2 (neg_pos.mpr c6), mul_pos a2 hs, mul_pos a2 ht, mul_pos a2 hst, mul_pos a2 (sub_pos.mpr hw0), mul_pos a2 (sub_pos.mpr hw1), mul_pos a2 (sub_pos.mpr hw2), mul_pos a6 a6, mul_pos a6 (neg_pos.mpr b1), mul_pos a6 (neg_pos.mpr b2), mul_pos a6 (neg_pos.mpr b3), mul_pos a6 (neg_pos.mpr b5), mul_pos a6 (neg_pos.mpr c1), mul_pos a6 (neg_pos.mpr c3), mul_pos a6 (neg_pos.mpr c4), mul_pos a6 (neg_pos.mpr c6), mul_pos a6 hs, mul_pos a6 ht, mul_pos a6 hst, mul_pos a6 (sub_pos.mpr hw0), mul_pos a6 (sub_pos.mpr hw1), mul_pos a6 (sub_pos.mpr hw2), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b1), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b2), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b1) hs, mul_pos (neg_pos.mpr b1) ht, mul_pos (neg_pos.mpr b1) hst, mul_pos (neg_pos.mpr b1) (sub_pos.mpr hw0), mul_pos (neg_pos.mpr b1) (sub_pos.mpr hw1), mul_pos (neg_pos.mpr b1) (sub_pos.mpr hw2), mul_pos (neg_pos.mpr b2) (neg_pos.mpr b2), mul_pos (neg_pos.mpr b2) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b2) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b2) hs, mul_pos (neg_pos.mpr b2) ht, mul_pos (neg_pos.mpr b2) hst, mul_pos (neg_pos.mpr b2) (sub_pos.mpr hw0), mul_pos (neg_pos.mpr b2) (sub_pos.mpr hw1), mul_pos (neg_pos.mpr b2) (sub_pos.mpr hw2), mul_pos (neg_pos.mpr b3) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b3) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b3) hs, mul_pos (neg_pos.mpr b3) ht, mul_pos (neg_pos.mpr b3) hst, mul_pos (neg_pos.mpr b3) (sub_pos.mpr hw0), mul_pos (neg_pos.mpr b3) (sub_pos.mpr hw1), mul_pos (neg_pos.mpr b3) (sub_pos.mpr hw2), mul_pos (neg_pos.mpr b5) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b5) hs, mul_pos (neg_pos.mpr b5) ht, mul_pos (neg_pos.mpr b5) hst, mul_pos (neg_pos.mpr b5) (sub_pos.mpr hw0), mul_pos (neg_pos.mpr b5) (sub_pos.mpr hw1), mul_pos (neg_pos.mpr b5) (sub_pos.mpr hw2), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c1), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c3), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c1) hs, mul_pos (neg_pos.mpr c1) ht, mul_pos (neg_pos.mpr c1) hst, mul_pos (neg_pos.mpr c1) (sub_pos.mpr hw0), mul_pos (neg_pos.mpr c1) (sub_pos.mpr hw1), mul_pos (neg_pos.mpr c1) (sub_pos.mpr hw2), mul_pos (neg_pos.mpr c3) (neg_pos.mpr c3), mul_pos (neg_pos.mpr c3) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c3) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c3) hs, mul_pos (neg_pos.mpr c3) ht, mul_pos (neg_pos.mpr c3) hst, mul_pos (neg_pos.mpr c3) (sub_pos.mpr hw0), mul_pos (neg_pos.mpr c3) (sub_pos.mpr hw1), mul_pos (neg_pos.mpr c3) (sub_pos.mpr hw2), mul_pos (neg_pos.mpr c4) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c4) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c4) hs, mul_pos (neg_pos.mpr c4) ht, mul_pos (neg_pos.mpr c4) hst, mul_pos (neg_pos.mpr c4) (sub_pos.mpr hw0), mul_pos (neg_pos.mpr c4) (sub_pos.mpr hw1), mul_pos (neg_pos.mpr c4) (sub_pos.mpr hw2), mul_pos (neg_pos.mpr c6) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c6) hs, mul_pos (neg_pos.mpr c6) ht, mul_pos (neg_pos.mpr c6) hst, mul_pos (neg_pos.mpr c6) (sub_pos.mpr hw0), mul_pos (neg_pos.mpr c6) (sub_pos.mpr hw1), mul_pos (neg_pos.mpr c6) (sub_pos.mpr hw2), mul_pos hs hs, mul_pos hs ht, mul_pos hs hst, mul_pos hs (sub_pos.mpr hw0), mul_pos hs (sub_pos.mpr hw1), mul_pos hs (sub_pos.mpr hw2), mul_pos ht ht, mul_pos ht hst, mul_pos ht (sub_pos.mpr hw0), mul_pos ht (sub_pos.mpr hw1), mul_pos ht (sub_pos.mpr hw2), mul_pos hst hst, mul_pos hst (sub_pos.mpr hw0), mul_pos hst (sub_pos.mpr hw1), mul_pos hst (sub_pos.mpr hw2), mul_pos (sub_pos.mpr hw0) (sub_pos.mpr hw0), mul_pos (sub_pos.mpr hw0) (sub_pos.mpr hw1), mul_pos (sub_pos.mpr hw0) (sub_pos.mpr hw2), mul_pos (sub_pos.mpr hw1) (sub_pos.mpr hw1), mul_pos (sub_pos.mpr hw1) (sub_pos.mpr hw2), mul_pos (sub_pos.mpr hw2) (sub_pos.mpr hw2), mul_pos a1 d0, mul_pos a1 d1, mul_pos a1 d4, mul_pos a1 d5, mul_pos a1 e0, mul_pos a1 e1, mul_pos a1 e2, mul_pos a1 e5, mul_pos a1 f0, mul_pos a1 f1, mul_pos a1 f4, mul_pos a1 f6, mul_pos a2 d0, mul_pos a2 d1, mul_pos a2 d4, mul_pos a2 d5, mul_pos a2 e0, mul_pos a2 e1, mul_pos a2 e2, mul_pos a2 e5, mul_pos a2 f0, mul_pos a2 f1, mul_pos a2 f4, mul_pos a2 f6, mul_pos a6 d0, mul_pos a6 d1, mul_pos a6 d4, mul_pos a6 d5, mul_pos a6 e0, mul_pos a6 e1, mul_pos a6 e2, mul_pos a6 e5, mul_pos a6 f0, mul_pos a6 f1, mul_pos a6 f4, mul_pos a6 f6, mul_pos (neg_pos.mpr b1) d0, mul_pos (neg_pos.mpr b1) d1, mul_pos (neg_pos.mpr b1) d4, mul_pos (neg_pos.mpr b1) d5, mul_pos (neg_pos.mpr b1) e0, mul_pos (neg_pos.mpr b1) e1, mul_pos (neg_pos.mpr b1) e2, mul_pos (neg_pos.mpr b1) e5, mul_pos (neg_pos.mpr b1) f0, mul_pos (neg_pos.mpr b1) f1, mul_pos (neg_pos.mpr b1) f4, mul_pos (neg_pos.mpr b1) f6, mul_pos (neg_pos.mpr b2) d0, mul_pos (neg_pos.mpr b2) d1, mul_pos (neg_pos.mpr b2) d4, mul_pos (neg_pos.mpr b2) d5, mul_pos (neg_pos.mpr b2) e0, mul_pos (neg_pos.mpr b2) e1, mul_pos (neg_pos.mpr b2) e2, mul_pos (neg_pos.mpr b2) e5, mul_pos (neg_pos.mpr b2) f0, mul_pos (neg_pos.mpr b2) f1, mul_pos (neg_pos.mpr b2) f4, mul_pos (neg_pos.mpr b2) f6, mul_pos (neg_pos.mpr b3) d0, mul_pos (neg_pos.mpr b3) d1, mul_pos (neg_pos.mpr b3) d4, mul_pos (neg_pos.mpr b3) d5, mul_pos (neg_pos.mpr b3) e0, mul_pos (neg_pos.mpr b3) e1, mul_pos (neg_pos.mpr b3) e2, mul_pos (neg_pos.mpr b3) e5, mul_pos (neg_pos.mpr b3) f0, mul_pos (neg_pos.mpr b3) f1, mul_pos (neg_pos.mpr b3) f4, mul_pos (neg_pos.mpr b3) f6, mul_pos (neg_pos.mpr b5) d0, mul_pos (neg_pos.mpr b5) d1, mul_pos (neg_pos.mpr b5) d4, mul_pos (neg_pos.mpr b5) d5, mul_pos (neg_pos.mpr b5) e0, mul_pos (neg_pos.mpr b5) e1, mul_pos (neg_pos.mpr b5) e2, mul_pos (neg_pos.mpr b5) e5, mul_pos (neg_pos.mpr b5) f0, mul_pos (neg_pos.mpr b5) f1, mul_pos (neg_pos.mpr b5) f4, mul_pos (neg_pos.mpr b5) f6, mul_pos (neg_pos.mpr c1) d0, mul_pos (neg_pos.mpr c1) d1, mul_pos (neg_pos.mpr c1) d4, mul_pos (neg_pos.mpr c1) d5, mul_pos (neg_pos.mpr c1) e0, mul_pos (neg_pos.mpr c1) e1, mul_pos (neg_pos.mpr c1) e2, mul_pos (neg_pos.mpr c1) e5, mul_pos (neg_pos.mpr c1) f0, mul_pos (neg_pos.mpr c1) f1, mul_pos (neg_pos.mpr c1) f4, mul_pos (neg_pos.mpr c1) f6, mul_pos (neg_pos.mpr c3) d0, mul_pos (neg_pos.mpr c3) d1, mul_pos (neg_pos.mpr c3) d4, mul_pos (neg_pos.mpr c3) d5, mul_pos (neg_pos.mpr c3) e0, mul_pos (neg_pos.mpr c3) e1, mul_pos (neg_pos.mpr c3) e2, mul_pos (neg_pos.mpr c3) e5, mul_pos (neg_pos.mpr c3) f0, mul_pos (neg_pos.mpr c3) f1, mul_pos (neg_pos.mpr c3) f4, mul_pos (neg_pos.mpr c3) f6, mul_pos (neg_pos.mpr c4) d0, mul_pos (neg_pos.mpr c4) d1, mul_pos (neg_pos.mpr c4) d4, mul_pos (neg_pos.mpr c4) d5, mul_pos (neg_pos.mpr c4) e0, mul_pos (neg_pos.mpr c4) e1, mul_pos (neg_pos.mpr c4) e2, mul_pos (neg_pos.mpr c4) e5, mul_pos (neg_pos.mpr c4) f0, mul_pos (neg_pos.mpr c4) f1, mul_pos (neg_pos.mpr c4) f4, mul_pos (neg_pos.mpr c4) f6, mul_pos (neg_pos.mpr c6) d0, mul_pos (neg_pos.mpr c6) d1, mul_pos (neg_pos.mpr c6) d4, mul_pos (neg_pos.mpr c6) d5, mul_pos (neg_pos.mpr c6) e0, mul_pos (neg_pos.mpr c6) e1, mul_pos (neg_pos.mpr c6) e2, mul_pos (neg_pos.mpr c6) e5, mul_pos (neg_pos.mpr c6) f0, mul_pos (neg_pos.mpr c6) f1, mul_pos (neg_pos.mpr c6) f4, mul_pos (neg_pos.mpr c6) f6, mul_pos hs d0, mul_pos hs d1, mul_pos hs d4, mul_pos hs d5, mul_pos hs e0, mul_pos hs e1, mul_pos hs e2, mul_pos hs e5, mul_pos hs f0, mul_pos hs f1, mul_pos hs f4, mul_pos hs f6, mul_pos ht d0, mul_pos ht d1, mul_pos ht d4, mul_pos ht d5, mul_pos ht e0, mul_pos ht e1, mul_pos ht e2, mul_pos ht e5, mul_pos ht f0, mul_pos ht f1, mul_pos ht f4, mul_pos ht f6, mul_pos hst d0, mul_pos hst d1, mul_pos hst d4, mul_pos hst d5, mul_pos hst e0, mul_pos hst e1, mul_pos hst e2, mul_pos hst e5, mul_pos hst f0, mul_pos hst f1, mul_pos hst f4, mul_pos hst f6, mul_pos (sub_pos.mpr hw0) d0, mul_pos (sub_pos.mpr hw0) d1, mul_pos (sub_pos.mpr hw0) d4, mul_pos (sub_pos.mpr hw0) d5, mul_pos (sub_pos.mpr hw0) e0, mul_pos (sub_pos.mpr hw0) e1, mul_pos (sub_pos.mpr hw0) e2, mul_pos (sub_pos.mpr hw0) e5, mul_pos (sub_pos.mpr hw0) f0, mul_pos (sub_pos.mpr hw0) f1, mul_pos (sub_pos.mpr hw0) f4, mul_pos (sub_pos.mpr hw0) f6, mul_pos (sub_pos.mpr hw1) d0, mul_pos (sub_pos.mpr hw1) d1, mul_pos (sub_pos.mpr hw1) d4, mul_pos (sub_pos.mpr hw1) d5, mul_pos (sub_pos.mpr hw1) e0, mul_pos (sub_pos.mpr hw1) e1, mul_pos (sub_pos.mpr hw1) e2, mul_pos (sub_pos.mpr hw1) e5, mul_pos (sub_pos.mpr hw1) f0, mul_pos (sub_pos.mpr hw1) f1, mul_pos (sub_pos.mpr hw1) f4, mul_pos (sub_pos.mpr hw1) f6, mul_pos (sub_pos.mpr hw2) d0, mul_pos (sub_pos.mpr hw2) d1, mul_pos (sub_pos.mpr hw2) d4, mul_pos (sub_pos.mpr hw2) d5, mul_pos (sub_pos.mpr hw2) e0, mul_pos (sub_pos.mpr hw2) e1, mul_pos (sub_pos.mpr hw2) e2, mul_pos (sub_pos.mpr hw2) e5, mul_pos (sub_pos.mpr hw2) f0, mul_pos (sub_pos.mpr hw2) f1, mul_pos (sub_pos.mpr hw2) f4, mul_pos (sub_pos.mpr hw2) f6]
  | linarith [a1, a2, a6, (neg_pos.mpr b1), (neg_pos.mpr b2), (neg_pos.mpr b3), (neg_pos.mpr b5), (neg_pos.mpr c1), (neg_pos.mpr c3), (neg_pos.mpr c4), (neg_pos.mpr c6), hs, ht, hst, (sub_pos.mpr hw0), (sub_pos.mpr hw1), (sub_pos.mpr hw2), d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6, p30, p31, p32, p40, p41, p42, p50, p51, p52, mul_pos a1 a1, mul_pos a1 a2, mul_pos a1 a6, mul_pos a1 (neg_pos.mpr b1), mul_pos a1 (neg_pos.mpr b2), mul_pos a1 (neg_pos.mpr b3), mul_pos a1 (neg_pos.mpr b5), mul_pos a1 (neg_pos.mpr c1), mul_pos a1 (neg_pos.mpr c3), mul_pos a1 (neg_pos.mpr c4), mul_pos a1 (neg_pos.mpr c6), mul_pos a1 hs, mul_pos a1 ht, mul_pos a1 hst, mul_pos a1 (sub_pos.mpr hw0), mul_pos a1 (sub_pos.mpr hw1), mul_pos a1 (sub_pos.mpr hw2), mul_pos a2 a2, mul_pos a2 a6, mul_pos a2 (neg_pos.mpr b1), mul_pos a2 (neg_pos.mpr b2), mul_pos a2 (neg_pos.mpr b3), mul_pos a2 (neg_pos.mpr b5), mul_pos a2 (neg_pos.mpr c1), mul_pos a2 (neg_pos.mpr c3), mul_pos a2 (neg_pos.mpr c4), mul_pos a2 (neg_pos.mpr c6), mul_pos a2 hs, mul_pos a2 ht, mul_pos a2 hst, mul_pos a2 (sub_pos.mpr hw0), mul_pos a2 (sub_pos.mpr hw1), mul_pos a2 (sub_pos.mpr hw2), mul_pos a6 a6, mul_pos a6 (neg_pos.mpr b1), mul_pos a6 (neg_pos.mpr b2), mul_pos a6 (neg_pos.mpr b3), mul_pos a6 (neg_pos.mpr b5), mul_pos a6 (neg_pos.mpr c1), mul_pos a6 (neg_pos.mpr c3), mul_pos a6 (neg_pos.mpr c4), mul_pos a6 (neg_pos.mpr c6), mul_pos a6 hs, mul_pos a6 ht, mul_pos a6 hst, mul_pos a6 (sub_pos.mpr hw0), mul_pos a6 (sub_pos.mpr hw1), mul_pos a6 (sub_pos.mpr hw2), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b1), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b2), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b1) hs, mul_pos (neg_pos.mpr b1) ht, mul_pos (neg_pos.mpr b1) hst, mul_pos (neg_pos.mpr b1) (sub_pos.mpr hw0), mul_pos (neg_pos.mpr b1) (sub_pos.mpr hw1), mul_pos (neg_pos.mpr b1) (sub_pos.mpr hw2), mul_pos (neg_pos.mpr b2) (neg_pos.mpr b2), mul_pos (neg_pos.mpr b2) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b2) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b2) hs, mul_pos (neg_pos.mpr b2) ht, mul_pos (neg_pos.mpr b2) hst, mul_pos (neg_pos.mpr b2) (sub_pos.mpr hw0), mul_pos (neg_pos.mpr b2) (sub_pos.mpr hw1), mul_pos (neg_pos.mpr b2) (sub_pos.mpr hw2), mul_pos (neg_pos.mpr b3) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b3) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b3) hs, mul_pos (neg_pos.mpr b3) ht, mul_pos (neg_pos.mpr b3) hst, mul_pos (neg_pos.mpr b3) (sub_pos.mpr hw0), mul_pos (neg_pos.mpr b3) (sub_pos.mpr hw1), mul_pos (neg_pos.mpr b3) (sub_pos.mpr hw2), mul_pos (neg_pos.mpr b5) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b5) hs, mul_pos (neg_pos.mpr b5) ht, mul_pos (neg_pos.mpr b5) hst, mul_pos (neg_pos.mpr b5) (sub_pos.mpr hw0), mul_pos (neg_pos.mpr b5) (sub_pos.mpr hw1), mul_pos (neg_pos.mpr b5) (sub_pos.mpr hw2), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c1), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c3), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c1) hs, mul_pos (neg_pos.mpr c1) ht, mul_pos (neg_pos.mpr c1) hst, mul_pos (neg_pos.mpr c1) (sub_pos.mpr hw0), mul_pos (neg_pos.mpr c1) (sub_pos.mpr hw1), mul_pos (neg_pos.mpr c1) (sub_pos.mpr hw2), mul_pos (neg_pos.mpr c3) (neg_pos.mpr c3), mul_pos (neg_pos.mpr c3) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c3) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c3) hs, mul_pos (neg_pos.mpr c3) ht, mul_pos (neg_pos.mpr c3) hst, mul_pos (neg_pos.mpr c3) (sub_pos.mpr hw0), mul_pos (neg_pos.mpr c3) (sub_pos.mpr hw1), mul_pos (neg_pos.mpr c3) (sub_pos.mpr hw2), mul_pos (neg_pos.mpr c4) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c4) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c4) hs, mul_pos (neg_pos.mpr c4) ht, mul_pos (neg_pos.mpr c4) hst, mul_pos (neg_pos.mpr c4) (sub_pos.mpr hw0), mul_pos (neg_pos.mpr c4) (sub_pos.mpr hw1), mul_pos (neg_pos.mpr c4) (sub_pos.mpr hw2), mul_pos (neg_pos.mpr c6) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c6) hs, mul_pos (neg_pos.mpr c6) ht, mul_pos (neg_pos.mpr c6) hst, mul_pos (neg_pos.mpr c6) (sub_pos.mpr hw0), mul_pos (neg_pos.mpr c6) (sub_pos.mpr hw1), mul_pos (neg_pos.mpr c6) (sub_pos.mpr hw2), mul_pos hs hs, mul_pos hs ht, mul_pos hs hst, mul_pos hs (sub_pos.mpr hw0), mul_pos hs (sub_pos.mpr hw1), mul_pos hs (sub_pos.mpr hw2), mul_pos ht ht, mul_pos ht hst, mul_pos ht (sub_pos.mpr hw0), mul_pos ht (sub_pos.mpr hw1), mul_pos ht (sub_pos.mpr hw2), mul_pos hst hst, mul_pos hst (sub_pos.mpr hw0), mul_pos hst (sub_pos.mpr hw1), mul_pos hst (sub_pos.mpr hw2), mul_pos (sub_pos.mpr hw0) (sub_pos.mpr hw0), mul_pos (sub_pos.mpr hw0) (sub_pos.mpr hw1), mul_pos (sub_pos.mpr hw0) (sub_pos.mpr hw2), mul_pos (sub_pos.mpr hw1) (sub_pos.mpr hw1), mul_pos (sub_pos.mpr hw1) (sub_pos.mpr hw2), mul_pos (sub_pos.mpr hw2) (sub_pos.mpr hw2), mul_pos a1 d0, mul_pos a1 d1, mul_pos a1 d4, mul_pos a1 d5, mul_pos a1 e0, mul_pos a1 e1, mul_pos a1 e2, mul_pos a1 e5, mul_pos a1 f0, mul_pos a1 f1, mul_pos a1 f4, mul_pos a1 f6, mul_pos a2 d0, mul_pos a2 d1, mul_pos a2 d4, mul_pos a2 d5, mul_pos a2 e0, mul_pos a2 e1, mul_pos a2 e2, mul_pos a2 e5, mul_pos a2 f0, mul_pos a2 f1, mul_pos a2 f4, mul_pos a2 f6, mul_pos a6 d0, mul_pos a6 d1, mul_pos a6 d4, mul_pos a6 d5, mul_pos a6 e0, mul_pos a6 e1, mul_pos a6 e2, mul_pos a6 e5, mul_pos a6 f0, mul_pos a6 f1, mul_pos a6 f4, mul_pos a6 f6, mul_pos (neg_pos.mpr b1) d0, mul_pos (neg_pos.mpr b1) d1, mul_pos (neg_pos.mpr b1) d4, mul_pos (neg_pos.mpr b1) d5, mul_pos (neg_pos.mpr b1) e0, mul_pos (neg_pos.mpr b1) e1, mul_pos (neg_pos.mpr b1) e2, mul_pos (neg_pos.mpr b1) e5, mul_pos (neg_pos.mpr b1) f0, mul_pos (neg_pos.mpr b1) f1, mul_pos (neg_pos.mpr b1) f4, mul_pos (neg_pos.mpr b1) f6, mul_pos (neg_pos.mpr b2) d0, mul_pos (neg_pos.mpr b2) d1, mul_pos (neg_pos.mpr b2) d4, mul_pos (neg_pos.mpr b2) d5, mul_pos (neg_pos.mpr b2) e0, mul_pos (neg_pos.mpr b2) e1, mul_pos (neg_pos.mpr b2) e2, mul_pos (neg_pos.mpr b2) e5, mul_pos (neg_pos.mpr b2) f0, mul_pos (neg_pos.mpr b2) f1, mul_pos (neg_pos.mpr b2) f4, mul_pos (neg_pos.mpr b2) f6, mul_pos (neg_pos.mpr b3) d0, mul_pos (neg_pos.mpr b3) d1, mul_pos (neg_pos.mpr b3) d4, mul_pos (neg_pos.mpr b3) d5, mul_pos (neg_pos.mpr b3) e0, mul_pos (neg_pos.mpr b3) e1, mul_pos (neg_pos.mpr b3) e2, mul_pos (neg_pos.mpr b3) e5, mul_pos (neg_pos.mpr b3) f0, mul_pos (neg_pos.mpr b3) f1, mul_pos (neg_pos.mpr b3) f4, mul_pos (neg_pos.mpr b3) f6, mul_pos (neg_pos.mpr b5) d0, mul_pos (neg_pos.mpr b5) d1, mul_pos (neg_pos.mpr b5) d4, mul_pos (neg_pos.mpr b5) d5, mul_pos (neg_pos.mpr b5) e0, mul_pos (neg_pos.mpr b5) e1, mul_pos (neg_pos.mpr b5) e2, mul_pos (neg_pos.mpr b5) e5, mul_pos (neg_pos.mpr b5) f0, mul_pos (neg_pos.mpr b5) f1, mul_pos (neg_pos.mpr b5) f4, mul_pos (neg_pos.mpr b5) f6, mul_pos (neg_pos.mpr c1) d0, mul_pos (neg_pos.mpr c1) d1, mul_pos (neg_pos.mpr c1) d4, mul_pos (neg_pos.mpr c1) d5, mul_pos (neg_pos.mpr c1) e0, mul_pos (neg_pos.mpr c1) e1, mul_pos (neg_pos.mpr c1) e2, mul_pos (neg_pos.mpr c1) e5, mul_pos (neg_pos.mpr c1) f0, mul_pos (neg_pos.mpr c1) f1, mul_pos (neg_pos.mpr c1) f4, mul_pos (neg_pos.mpr c1) f6, mul_pos (neg_pos.mpr c3) d0, mul_pos (neg_pos.mpr c3) d1, mul_pos (neg_pos.mpr c3) d4, mul_pos (neg_pos.mpr c3) d5, mul_pos (neg_pos.mpr c3) e0, mul_pos (neg_pos.mpr c3) e1, mul_pos (neg_pos.mpr c3) e2, mul_pos (neg_pos.mpr c3) e5, mul_pos (neg_pos.mpr c3) f0, mul_pos (neg_pos.mpr c3) f1, mul_pos (neg_pos.mpr c3) f4, mul_pos (neg_pos.mpr c3) f6, mul_pos (neg_pos.mpr c4) d0, mul_pos (neg_pos.mpr c4) d1, mul_pos (neg_pos.mpr c4) d4, mul_pos (neg_pos.mpr c4) d5, mul_pos (neg_pos.mpr c4) e0, mul_pos (neg_pos.mpr c4) e1, mul_pos (neg_pos.mpr c4) e2, mul_pos (neg_pos.mpr c4) e5, mul_pos (neg_pos.mpr c4) f0, mul_pos (neg_pos.mpr c4) f1, mul_pos (neg_pos.mpr c4) f4, mul_pos (neg_pos.mpr c4) f6, mul_pos (neg_pos.mpr c6) d0, mul_pos (neg_pos.mpr c6) d1, mul_pos (neg_pos.mpr c6) d4, mul_pos (neg_pos.mpr c6) d5, mul_pos (neg_pos.mpr c6) e0, mul_pos (neg_pos.mpr c6) e1, mul_pos (neg_pos.mpr c6) e2, mul_pos (neg_pos.mpr c6) e5, mul_pos (neg_pos.mpr c6) f0, mul_pos (neg_pos.mpr c6) f1, mul_pos (neg_pos.mpr c6) f4, mul_pos (neg_pos.mpr c6) f6, mul_pos hs d0, mul_pos hs d1, mul_pos hs d4, mul_pos hs d5, mul_pos hs e0, mul_pos hs e1, mul_pos hs e2, mul_pos hs e5, mul_pos hs f0, mul_pos hs f1, mul_pos hs f4, mul_pos hs f6, mul_pos ht d0, mul_pos ht d1, mul_pos ht d4, mul_pos ht d5, mul_pos ht e0, mul_pos ht e1, mul_pos ht e2, mul_pos ht e5, mul_pos ht f0, mul_pos ht f1, mul_pos ht f4, mul_pos ht f6, mul_pos hst d0, mul_pos hst d1, mul_pos hst d4, mul_pos hst d5, mul_pos hst e0, mul_pos hst e1, mul_pos hst e2, mul_pos hst e5, mul_pos hst f0, mul_pos hst f1, mul_pos hst f4, mul_pos hst f6, mul_pos (sub_pos.mpr hw0) d0, mul_pos (sub_pos.mpr hw0) d1, mul_pos (sub_pos.mpr hw0) d4, mul_pos (sub_pos.mpr hw0) d5, mul_pos (sub_pos.mpr hw0) e0, mul_pos (sub_pos.mpr hw0) e1, mul_pos (sub_pos.mpr hw0) e2, mul_pos (sub_pos.mpr hw0) e5, mul_pos (sub_pos.mpr hw0) f0, mul_pos (sub_pos.mpr hw0) f1, mul_pos (sub_pos.mpr hw0) f4, mul_pos (sub_pos.mpr hw0) f6, mul_pos (sub_pos.mpr hw1) d0, mul_pos (sub_pos.mpr hw1) d1, mul_pos (sub_pos.mpr hw1) d4, mul_pos (sub_pos.mpr hw1) d5, mul_pos (sub_pos.mpr hw1) e0, mul_pos (sub_pos.mpr hw1) e1, mul_pos (sub_pos.mpr hw1) e2, mul_pos (sub_pos.mpr hw1) e5, mul_pos (sub_pos.mpr hw1) f0, mul_pos (sub_pos.mpr hw1) f1, mul_pos (sub_pos.mpr hw1) f4, mul_pos (sub_pos.mpr hw1) f6, mul_pos (sub_pos.mpr hw2) d0, mul_pos (sub_pos.mpr hw2) d1, mul_pos (sub_pos.mpr hw2) d4, mul_pos (sub_pos.mpr hw2) d5, mul_pos (sub_pos.mpr hw2) e0, mul_pos (sub_pos.mpr hw2) e1, mul_pos (sub_pos.mpr hw2) e2, mul_pos (sub_pos.mpr hw2) e5, mul_pos (sub_pos.mpr hw2) f0, mul_pos (sub_pos.mpr hw2) f1, mul_pos (sub_pos.mpr hw2) f4, mul_pos (sub_pos.mpr hw2) f6, mul_pos p30 a1, mul_pos p30 a2, mul_pos p30 a6, mul_pos p30 (neg_pos.mpr b1), mul_pos p30 (neg_pos.mpr b2), mul_pos p30 (neg_pos.mpr b3), mul_pos p30 (neg_pos.mpr b5), mul_pos p30 (neg_pos.mpr c1), mul_pos p30 (neg_pos.mpr c3), mul_pos p30 (neg_pos.mpr c4), mul_pos p30 (neg_pos.mpr c6), mul_pos p30 hs, mul_pos p30 ht, mul_pos p30 hst, mul_pos p30 (sub_pos.mpr hw0), mul_pos p30 (sub_pos.mpr hw1), mul_pos p30 (sub_pos.mpr hw2), mul_pos p30 d0, mul_pos p30 d1, mul_pos p30 d4, mul_pos p30 d5, mul_pos p30 e0, mul_pos p30 e1, mul_pos p30 e2, mul_pos p30 e5, mul_pos p30 f0, mul_pos p30 f1, mul_pos p30 f4, mul_pos p30 f6, mul_pos p31 a1, mul_pos p31 a2, mul_pos p31 a6, mul_pos p31 (neg_pos.mpr b1), mul_pos p31 (neg_pos.mpr b2), mul_pos p31 (neg_pos.mpr b3), mul_pos p31 (neg_pos.mpr b5), mul_pos p31 (neg_pos.mpr c1), mul_pos p31 (neg_pos.mpr c3), mul_pos p31 (neg_pos.mpr c4), mul_pos p31 (neg_pos.mpr c6), mul_pos p31 hs, mul_pos p31 ht, mul_pos p31 hst, mul_pos p31 (sub_pos.mpr hw0), mul_pos p31 (sub_pos.mpr hw1), mul_pos p31 (sub_pos.mpr hw2), mul_pos p31 d0, mul_pos p31 d1, mul_pos p31 d4, mul_pos p31 d5, mul_pos p31 e0, mul_pos p31 e1, mul_pos p31 e2, mul_pos p31 e5, mul_pos p31 f0, mul_pos p31 f1, mul_pos p31 f4, mul_pos p31 f6, mul_pos p32 a1, mul_pos p32 a2, mul_pos p32 a6, mul_pos p32 (neg_pos.mpr b1), mul_pos p32 (neg_pos.mpr b2), mul_pos p32 (neg_pos.mpr b3), mul_pos p32 (neg_pos.mpr b5), mul_pos p32 (neg_pos.mpr c1), mul_pos p32 (neg_pos.mpr c3), mul_pos p32 (neg_pos.mpr c4), mul_pos p32 (neg_pos.mpr c6), mul_pos p32 hs, mul_pos p32 ht, mul_pos p32 hst, mul_pos p32 (sub_pos.mpr hw0), mul_pos p32 (sub_pos.mpr hw1), mul_pos p32 (sub_pos.mpr hw2), mul_pos p32 d0, mul_pos p32 d1, mul_pos p32 d4, mul_pos p32 d5, mul_pos p32 e0, mul_pos p32 e1, mul_pos p32 e2, mul_pos p32 e5, mul_pos p32 f0, mul_pos p32 f1, mul_pos p32 f4, mul_pos p32 f6, mul_pos p40 a1, mul_pos p40 a2, mul_pos p40 a6, mul_pos p40 (neg_pos.mpr b1), mul_pos p40 (neg_pos.mpr b2), mul_pos p40 (neg_pos.mpr b3), mul_pos p40 (neg_pos.mpr b5), mul_pos p40 (neg_pos.mpr c1), mul_pos p40 (neg_pos.mpr c3), mul_pos p40 (neg_pos.mpr c4), mul_pos p40 (neg_pos.mpr c6), mul_pos p40 hs, mul_pos p40 ht, mul_pos p40 hst, mul_pos p40 (sub_pos.mpr hw0), mul_pos p40 (sub_pos.mpr hw1), mul_pos p40 (sub_pos.mpr hw2), mul_pos p40 d0, mul_pos p40 d1, mul_pos p40 d4, mul_pos p40 d5, mul_pos p40 e0, mul_pos p40 e1, mul_pos p40 e2, mul_pos p40 e5, mul_pos p40 f0, mul_pos p40 f1, mul_pos p40 f4, mul_pos p40 f6, mul_pos p41 a1, mul_pos p41 a2, mul_pos p41 a6, mul_pos p41 (neg_pos.mpr b1), mul_pos p41 (neg_pos.mpr b2), mul_pos p41 (neg_pos.mpr b3), mul_pos p41 (neg_pos.mpr b5), mul_pos p41 (neg_pos.mpr c1), mul_pos p41 (neg_pos.mpr c3), mul_pos p41 (neg_pos.mpr c4), mul_pos p41 (neg_pos.mpr c6), mul_pos p41 hs, mul_pos p41 ht, mul_pos p41 hst, mul_pos p41 (sub_pos.mpr hw0), mul_pos p41 (sub_pos.mpr hw1), mul_pos p41 (sub_pos.mpr hw2), mul_pos p41 d0, mul_pos p41 d1, mul_pos p41 d4, mul_pos p41 d5, mul_pos p41 e0, mul_pos p41 e1, mul_pos p41 e2, mul_pos p41 e5, mul_pos p41 f0, mul_pos p41 f1, mul_pos p41 f4, mul_pos p41 f6, mul_pos p42 a1, mul_pos p42 a2, mul_pos p42 a6, mul_pos p42 (neg_pos.mpr b1), mul_pos p42 (neg_pos.mpr b2), mul_pos p42 (neg_pos.mpr b3), mul_pos p42 (neg_pos.mpr b5), mul_pos p42 (neg_pos.mpr c1), mul_pos p42 (neg_pos.mpr c3), mul_pos p42 (neg_pos.mpr c4), mul_pos p42 (neg_pos.mpr c6), mul_pos p42 hs, mul_pos p42 ht, mul_pos p42 hst, mul_pos p42 (sub_pos.mpr hw0), mul_pos p42 (sub_pos.mpr hw1), mul_pos p42 (sub_pos.mpr hw2), mul_pos p42 d0, mul_pos p42 d1, mul_pos p42 d4, mul_pos p42 d5, mul_pos p42 e0, mul_pos p42 e1, mul_pos p42 e2, mul_pos p42 e5, mul_pos p42 f0, mul_pos p42 f1, mul_pos p42 f4, mul_pos p42 f6, mul_pos p50 a1, mul_pos p50 a2, mul_pos p50 a6, mul_pos p50 (neg_pos.mpr b1), mul_pos p50 (neg_pos.mpr b2), mul_pos p50 (neg_pos.mpr b3), mul_pos p50 (neg_pos.mpr b5), mul_pos p50 (neg_pos.mpr c1), mul_pos p50 (neg_pos.mpr c3), mul_pos p50 (neg_pos.mpr c4), mul_pos p50 (neg_pos.mpr c6), mul_pos p50 hs, mul_pos p50 ht, mul_pos p50 hst, mul_pos p50 (sub_pos.mpr hw0), mul_pos p50 (sub_pos.mpr hw1), mul_pos p50 (sub_pos.mpr hw2), mul_pos p50 d0, mul_pos p50 d1, mul_pos p50 d4, mul_pos p50 d5, mul_pos p50 e0, mul_pos p50 e1, mul_pos p50 e2, mul_pos p50 e5, mul_pos p50 f0, mul_pos p50 f1, mul_pos p50 f4, mul_pos p50 f6, mul_pos p51 a1, mul_pos p51 a2, mul_pos p51 a6, mul_pos p51 (neg_pos.mpr b1), mul_pos p51 (neg_pos.mpr b2), mul_pos p51 (neg_pos.mpr b3), mul_pos p51 (neg_pos.mpr b5), mul_pos p51 (neg_pos.mpr c1), mul_pos p51 (neg_pos.mpr c3), mul_pos p51 (neg_pos.mpr c4), mul_pos p51 (neg_pos.mpr c6), mul_pos p51 hs, mul_pos p51 ht, mul_pos p51 hst, mul_pos p51 (sub_pos.mpr hw0), mul_pos p51 (sub_pos.mpr hw1), mul_pos p51 (sub_pos.mpr hw2), mul_pos p51 d0, mul_pos p51 d1, mul_pos p51 d4, mul_pos p51 d5, mul_pos p51 e0, mul_pos p51 e1, mul_pos p51 e2, mul_pos p51 e5, mul_pos p51 f0, mul_pos p51 f1, mul_pos p51 f4, mul_pos p51 f6, mul_pos p52 a1, mul_pos p52 a2, mul_pos p52 a6, mul_pos p52 (neg_pos.mpr b1), mul_pos p52 (neg_pos.mpr b2), mul_pos p52 (neg_pos.mpr b3), mul_pos p52 (neg_pos.mpr b5), mul_pos p52 (neg_pos.mpr c1), mul_pos p52 (neg_pos.mpr c3), mul_pos p52 (neg_pos.mpr c4), mul_pos p52 (neg_pos.mpr c6), mul_pos p52 hs, mul_pos p52 ht, mul_pos p52 hst, mul_pos p52 (sub_pos.mpr hw0), mul_pos p52 (sub_pos.mpr hw1), mul_pos p52 (sub_pos.mpr hw2), mul_pos p52 d0, mul_pos p52 d1, mul_pos p52 d4, mul_pos p52 d5, mul_pos p52 e0, mul_pos p52 e1, mul_pos p52 e2, mul_pos p52 e5, mul_pos p52 f0, mul_pos p52 f1, mul_pos p52 f4, mul_pos p52 f6]
  | linarith [mul_pos p30 (sub_pos.mpr hw0),mul_pos p30 (sub_pos.mpr hw1),mul_pos p30 (sub_pos.mpr hw2),mul_pos p31 (sub_pos.mpr hw0),mul_pos p31 (sub_pos.mpr hw1),mul_pos p31 (sub_pos.mpr hw2),mul_pos p32 (sub_pos.mpr hw0),mul_pos p32 (sub_pos.mpr hw1),mul_pos p32 (sub_pos.mpr hw2),mul_pos p40 (sub_pos.mpr hw0),mul_pos p40 (sub_pos.mpr hw1),mul_pos p40 (sub_pos.mpr hw2),mul_pos p41 (sub_pos.mpr hw0),mul_pos p41 (sub_pos.mpr hw1),mul_pos p41 (sub_pos.mpr hw2),mul_pos p42 (sub_pos.mpr hw0),mul_pos p42 (sub_pos.mpr hw1),mul_pos p42 (sub_pos.mpr hw2),mul_pos p50 (sub_pos.mpr hw0),mul_pos p50 (sub_pos.mpr hw1),mul_pos p50 (sub_pos.mpr hw2),mul_pos p51 (sub_pos.mpr hw0),mul_pos p51 (sub_pos.mpr hw1),mul_pos p51 (sub_pos.mpr hw2),mul_pos p52 (sub_pos.mpr hw0),mul_pos p52 (sub_pos.mpr hw1),mul_pos p52 (sub_pos.mpr hw2)])

theorem zc4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
theorem zc5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
theorem fc7 : ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide

/-- all `Y i` distinct -/
theorem ne_all {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    ∀ i j : Fin 7, i ≠ j → Y i ≠ Y j := by
  intro i j hij h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have := H.p30; have := H.p31; have := H.p32; have := H.p40; have := H.p41; have := H.p42
  have := H.p50; have := H.p51; have := H.p52
  have hi := fc7 i
  have hj := fc7 j
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try exact hij rfl) <;>
    first
    | (simp [H.hY0, H.hY1, H.hY2, H.hY6] at h0 h1 h2; done)
    | (simp [H.hY0, H.hY1, H.hY2, H.hY6] at h0 h1 h2; linarith)
    | (have hh := H.d4; (first | rw [h] at hh | rw [← h] at hh); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hh; linarith)
    | (have hh := H.d5; (first | rw [h] at hh | rw [← h] at hh); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hh; linarith)
    | (have hh := H.a1; (first | rw [h] at hh | rw [← h] at hh); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hh; linarith)

theorem e1c_012 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 1 - Y 0, Y 2 - Y 0, Y 3 - Y 4]).det := by
  fprep; fclose

theorem e1c_013 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 1 - Y 0, Y 3 - Y 0, Y 3 - Y 4]).det := by
  fprep; fclose

theorem e1c_014 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 1 - Y 0, Y 4 - Y 0, Y 3 - Y 4]).det := by
  fprep; fclose

theorem e1c_015 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 1 - Y 0, Y 5 - Y 0, Y 3 - Y 4]).det := by
  fprep; fclose

theorem e1c_016 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, Y 3 - Y 4]).det := by
  fprep; fclose

theorem e1c_160 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 6 - Y 1, Y 0 - Y 1, Y 3 - Y 4]).det := by
  fprep; fclose

theorem e1c_162 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 6 - Y 1, Y 2 - Y 1, Y 3 - Y 4]).det := by
  fprep; fclose

theorem e1c_163 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 6 - Y 1, Y 3 - Y 1, Y 3 - Y 4]).det := by
  fprep; fclose

theorem e1c_164 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 6 - Y 1, Y 4 - Y 1, Y 3 - Y 4]).det := by
  fprep; fclose

theorem e1c_165 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 6 - Y 1, Y 5 - Y 1, Y 3 - Y 4]).det := by
  fprep; fclose

theorem e1c_640 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, Y 3 - Y 4]).det := by
  fprep; fclose

theorem e1c_641 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 4 - Y 6, Y 1 - Y 6, Y 3 - Y 4]).det := by
  fprep; fclose

theorem e1c_642 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 4 - Y 6, Y 2 - Y 6, Y 3 - Y 4]).det := by
  fprep; fclose

theorem e1c_643 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    (Matrix.of ![Y 4 - Y 6, Y 3 - Y 6, Y 3 - Y 4]).det = 0 ∧ 0 < (Matrix.of ![Y 4 - Y 6, Y 3 - Y 6, Y 4 - Y 1]).det := by
  constructor <;> (fprep; fclose)

theorem e1c_645 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 4 - Y 6, Y 5 - Y 6, Y 3 - Y 4]).det := by
  fprep; fclose

theorem e1c_401 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, Y 3 - Y 4]).det := by
  fprep; fclose

theorem e1c_402 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 3 - Y 4]).det := by
  fprep; fclose

theorem e1c_403 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, Y 3 - Y 4]).det = 0 ∧ 0 < (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, Y 4 - Y 1]).det := by
  constructor <;> (fprep; fclose)

theorem e1c_405 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, Y 3 - Y 4]).det = 0 ∧ 0 < (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, Y 4 - Y 1]).det := by
  constructor <;> (fprep; fclose)

theorem e1c_406 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, Y 3 - Y 4]).det := by
  fprep; fclose

theorem e1v_016 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 ≤ (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, Y 4 - Y 6]).det := by
  fprep; fclose

theorem e1v_164 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 ≤ (Matrix.of ![Y 6 - Y 1, Y 4 - Y 1, Y 4 - Y 6]).det := by
  fprep; fclose

theorem e1v_640 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 ≤ (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, Y 4 - Y 6]).det := by
  fprep; fclose

theorem e1v_401 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 ≤ (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, Y 4 - Y 6]).det := by
  fprep; fclose
def yE1 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 1, Y 6, Y 4]
theorem yE1_0 (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y 0 = Y 0 := rfl
theorem yE1_0p (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y (0 + 1) = Y 1 := rfl
theorem yE1_0q (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y (0 + 2) = Y 6 := rfl
theorem yE1_1 (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y 1 = Y 1 := rfl
theorem yE1_1p (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y (1 + 1) = Y 6 := rfl
theorem yE1_1q (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y (1 + 2) = Y 4 := rfl
theorem yE1_2 (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y 2 = Y 6 := rfl
theorem yE1_2p (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y (2 + 1) = Y 4 := rfl
theorem yE1_2q (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y (2 + 2) = Y 0 := rfl
theorem yE1_3 (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y 3 = Y 4 := rfl
theorem yE1_3p (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y (3 + 1) = Y 0 := rfl
theorem yE1_3q (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y (3 + 2) = Y 1 := rfl

theorem e1_closure {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0)
    (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yE1 Y)) ∧
    (Y 3 - Y 4) ∈ closure (cellSet (Finset.univ.image Y) (yE1 Y)) := by
  refine mem_closure_cellSet_dir (d := Y 4 - Y 1) ?_
  intro i v hv hvi hvi1
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  have hi := zc4 i
  have hj := fc7 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hvi; exact absurd rfl hvi
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hvi1; exact absurd rfl hvi1
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_012 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_013 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_014 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_015 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_016 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_160 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hvi; exact absurd rfl hvi
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_162 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_163 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_164 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_165 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hvi1; exact absurd rfl hvi1
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_640 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_641 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_642 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inr (e1c_643 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hvi1; exact absurd rfl hvi1
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_645 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hvi; exact absurd rfl hvi
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hvi1; exact absurd rfl hvi1
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_401 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_402 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inr (e1c_403 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hvi; exact absurd rfl hvi
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inr (e1c_405 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_406 H hw0 hw1 hw2)

theorem e1_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (yE1 Y) := by
  have hne := ne_all H
  intro a b hab
  have ha := zc4 a
  have hb := zc4 b
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first | rfl | (simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hab; exact absurd hab (hne _ _ (by decide)))

theorem e1_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, (yE1 Y) i ∈ Finset.univ.image Y := by
  intro i
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

theorem e1_sigma {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0)
    (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    (Y 4 - Y 6) ∈ closure (convSet (yE1 Y)) := by
  obtain ⟨⟨q₀, hq₀⟩, _⟩ := e1_closure H hw0 hw1 hw2
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (e1_inj H) e1_mem hq₀) fun i => ?_
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl
  · simp only [omega, yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact e1v_016 H hw0 hw1 hw2
  · simp only [omega, yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact e1v_164 H hw0 hw1 hw2
  · simp only [omega, yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact e1v_640 H hw0 hw1 hw2
  · simp only [omega, yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact e1v_401 H hw0 hw1 hw2


/-- `E1`: `0 ≤ <(Eᵀ E)(Y 4 - Y 6), Y 3 - Y 4>` under `¬ IsRupert`. -/
theorem e1_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0)
    (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 4 - Y 6)) ⬝ᵥ (Y 3 - Y 4) := by
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE _
    (e1_inj H) (Finset.univ.image Y) e1_mem ((e1_closure H hw0 hw1 hw2).2) (e1_sigma H hw0 hw1 hw2) hlt)

theorem e2c_120 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 2 - Y 1, Y 0 - Y 1, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_123 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_124 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 2 - Y 1, Y 4 - Y 1, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_125 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 2 - Y 1, Y 5 - Y 1, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_126 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 2 - Y 1, Y 6 - Y 1, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_250 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_251 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 5 - Y 2, Y 1 - Y 2, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_253 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_254 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 5 - Y 2, Y 4 - Y 2, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_256 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_530 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, Y 4 - Y 3]).det = 0 ∧ 0 < (Matrix.of ![Y 3 - Y 5, Y 0 - Y 5, Y 4 - Y 1]).det := by
  constructor <;> (fprep; fclose)

theorem e2c_531 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_532 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 3 - Y 5, Y 2 - Y 5, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_534 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, Y 4 - Y 3]).det = 0 ∧ 0 < (Matrix.of ![Y 3 - Y 5, Y 4 - Y 5, Y 4 - Y 1]).det := by
  constructor <;> (fprep; fclose)

theorem e2c_536 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_360 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 6 - Y 3, Y 0 - Y 3, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_361 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_362 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 6 - Y 3, Y 2 - Y 3, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_364 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, Y 4 - Y 3]).det = 0 ∧ 0 < (Matrix.of ![Y 6 - Y 3, Y 4 - Y 3, Y 4 - Y 1]).det := by
  constructor <;> (fprep; fclose)

theorem e2c_365 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 6 - Y 3, Y 5 - Y 3, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_610 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 1 - Y 6, Y 0 - Y 6, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_612 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 1 - Y 6, Y 2 - Y 6, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_613 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 1 - Y 6, Y 3 - Y 6, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_614 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 1 - Y 6, Y 4 - Y 6, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2c_615 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 < (Matrix.of ![Y 1 - Y 6, Y 5 - Y 6, Y 4 - Y 3]).det := by
  fprep; fclose

theorem e2v_125 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 ≤ (Matrix.of ![Y 2 - Y 1, Y 5 - Y 1, Y 5 - Y 2]).det := by
  fprep; fclose

theorem e2v_253 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 ≤ (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, Y 5 - Y 2]).det := by
  fprep; fclose

theorem e2v_536 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 ≤ (Matrix.of ![Y 3 - Y 5, Y 6 - Y 5, Y 5 - Y 2]).det := by
  fprep; fclose

theorem e2v_361 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det := by
  fprep; fclose

theorem e2v_612 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    0 ≤ (Matrix.of ![Y 1 - Y 6, Y 2 - Y 6, Y 5 - Y 2]).det := by
  fprep; fclose
def yE2 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 5 → Fin 3 → ℝ := ![Y 1, Y 2, Y 5, Y 3, Y 6]
theorem yE2_0 (Y : Fin 7 → Fin 3 → ℝ) : yE2 Y 0 = Y 1 := rfl
theorem yE2_0p (Y : Fin 7 → Fin 3 → ℝ) : yE2 Y (0 + 1) = Y 2 := rfl
theorem yE2_0q (Y : Fin 7 → Fin 3 → ℝ) : yE2 Y (0 + 2) = Y 5 := rfl
theorem yE2_1 (Y : Fin 7 → Fin 3 → ℝ) : yE2 Y 1 = Y 2 := rfl
theorem yE2_1p (Y : Fin 7 → Fin 3 → ℝ) : yE2 Y (1 + 1) = Y 5 := rfl
theorem yE2_1q (Y : Fin 7 → Fin 3 → ℝ) : yE2 Y (1 + 2) = Y 3 := rfl
theorem yE2_2 (Y : Fin 7 → Fin 3 → ℝ) : yE2 Y 2 = Y 5 := rfl
theorem yE2_2p (Y : Fin 7 → Fin 3 → ℝ) : yE2 Y (2 + 1) = Y 3 := rfl
theorem yE2_2q (Y : Fin 7 → Fin 3 → ℝ) : yE2 Y (2 + 2) = Y 6 := rfl
theorem yE2_3 (Y : Fin 7 → Fin 3 → ℝ) : yE2 Y 3 = Y 3 := rfl
theorem yE2_3p (Y : Fin 7 → Fin 3 → ℝ) : yE2 Y (3 + 1) = Y 6 := rfl
theorem yE2_3q (Y : Fin 7 → Fin 3 → ℝ) : yE2 Y (3 + 2) = Y 1 := rfl
theorem yE2_4 (Y : Fin 7 → Fin 3 → ℝ) : yE2 Y 4 = Y 6 := rfl
theorem yE2_4p (Y : Fin 7 → Fin 3 → ℝ) : yE2 Y (4 + 1) = Y 1 := rfl
theorem yE2_4q (Y : Fin 7 → Fin 3 → ℝ) : yE2 Y (4 + 2) = Y 2 := rfl

theorem e2_closure {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0)
    (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yE2 Y)) ∧
    (Y 4 - Y 3) ∈ closure (cellSet (Finset.univ.image Y) (yE2 Y)) := by
  refine mem_closure_cellSet_dir (d := Y 4 - Y 1) ?_
  intro i v hv hvi hvi1
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  have hi := zc5 i
  have hj := fc7 j
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_120 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q] at hvi; exact absurd rfl hvi
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q] at hvi1; exact absurd rfl hvi1
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_123 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_124 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_125 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_126 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_250 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_251 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q] at hvi; exact absurd rfl hvi
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_253 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_254 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q] at hvi1; exact absurd rfl hvi1
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_256 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inr (e2c_530 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_531 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_532 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q] at hvi1; exact absurd rfl hvi1
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inr (e2c_534 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q] at hvi; exact absurd rfl hvi
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_536 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_360 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_361 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_362 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q] at hvi; exact absurd rfl hvi
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inr (e2c_364 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_365 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q] at hvi1; exact absurd rfl hvi1
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_610 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q] at hvi1; exact absurd rfl hvi1
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_612 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_613 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_614 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact Or.inl (e2c_615 H hw0 hw1 hw2 hx0 hx1 hx2)
  · simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q] at hvi; exact absurd rfl hvi

theorem e2_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (yE2 Y) := by
  have hne := ne_all H
  intro a b hab
  have ha := zc5 a
  have hb := zc5 b
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (simp only [yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q] at hab; exact absurd hab (hne _ _ (by decide)))

theorem e2_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 5, (yE2 Y) i ∈ Finset.univ.image Y := by
  intro i
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

theorem e2_sigma {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0)
    (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det) :
    (Y 5 - Y 2) ∈ closure (convSet (yE2 Y)) := by
  obtain ⟨⟨q₀, hq₀⟩, _⟩ := e2_closure H hw0 hw1 hw2 hx0 hx1 hx2
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (e2_inj H) e2_mem hq₀) fun i => ?_
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · simp only [omega, yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact e2v_125 H hw0 hw1 hw2 hx0 hx1 hx2
  · simp only [omega, yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact e2v_253 H hw0 hw1 hw2 hx0 hx1 hx2
  · simp only [omega, yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact e2v_536 H hw0 hw1 hw2 hx0 hx1 hx2
  · simp only [omega, yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact e2v_361 H hw0 hw1 hw2 hx0 hx1 hx2
  · simp only [omega, yE2_0, yE2_0p, yE2_0q, yE2_1, yE2_1p, yE2_1q, yE2_2, yE2_2p, yE2_2q, yE2_3, yE2_3p, yE2_3q, yE2_4, yE2_4p, yE2_4q]; exact e2v_612 H hw0 hw1 hw2 hx0 hx1 hx2


/-- `E2`: `0 ≤ <(Eᵀ E)(Y 5 - Y 2), Y 4 - Y 3>` under `¬ IsRupert`. -/
theorem e2_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0)
    (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 4 2 < Y 3 2) (hx0 : 0 < (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 4 - Y 3]).det) (hx1 : 0 < (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, Y 4 - Y 3]).det) (hx2 : 0 ≤ (Matrix.of ![Y 6 - Y 3, Y 1 - Y 3, Y 5 - Y 2]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 5 - Y 2)) ⬝ᵥ (Y 4 - Y 3) := by
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE _
    (e2_inj H) (Finset.univ.image Y) e2_mem ((e2_closure H hw0 hw1 hw2 hx0 hx1 hx2).2) (e2_sigma H hw0 hw1 hw2 hx0 hx1 hx2) hlt)

end Minimality.TailRowsE
