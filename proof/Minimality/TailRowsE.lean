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
    | (have hh := H.a1; (first | rw [h] at hh); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hh; linarith)

end Minimality.TailRowsE
