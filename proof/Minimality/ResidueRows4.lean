module

public import Minimality.ResidueRows3

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# HT132: Sibling Depth Facts (`z₄ - z₆` and `m₄₀`)

Proves `depthZ46B`, `depthZ46A`, and `depthM40` via `Type24CollarWire.rowOr` on the
respective 5-cycles, reducing strictness witnesses to `Facts` and explicit strict
shape inequalities.
-/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.T24 Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarWire
  Minimality.T24.CollarI1T Minimality.T24.CollarI1 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.Split Minimality.H21 Minimality.CoverOB1.K836Cell

namespace Minimality.T24.ResidueRows

/-! ### 0. 5-Cycle Definitions and Volume Signs -/

def cB : ZMod 5 → Fin 7 := ![0, 4, 6, 3, 5]
def cA : ZMod 5 → Fin 7 := ![0, 4, 3, 2, 5]
def cM : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

theorem cB_inj : Function.Injective cB := by
  intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

theorem cA_inj : Function.Injective cA := by
  intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

theorem cM_inj : Function.Injective cM := by
  intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)

theorem zmod5_cases : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

private lemma det_add_right4 (u v a b : Fin 3 → ℝ) :
    (Matrix.of ![u, v, a + b]).det =
      (Matrix.of ![u, v, a]).det + (Matrix.of ![u, v, b]).det := by
  simp [Matrix.det_fin_three]; ring

private lemma det_neg_right4 (u v a : Fin 3 → ℝ) :
    (Matrix.of ![u, v, -a]).det = -(Matrix.of ![u, v, a]).det := by
  simp [Matrix.det_fin_three]; ring

private lemma exists_pos_pert4 {n : ℕ} (A B : Fin n → ℝ)
    (h0 : ∀ k, 0 ≤ A k) (h1 : ∀ k, 0 < A k ∨ 0 < B k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k, 0 < A k + ε * B k := by
  induction n with
  | zero => exact ⟨1, one_pos, fun k => Fin.elim0 k⟩
  | succ m ih =>
    obtain ⟨ε₁, hε₁, htail⟩ := ih (fun k => A k.succ) (fun k => B k.succ)
      (fun k => h0 k.succ) (fun k => h1 k.succ)
    have hε0 : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε₁ ∧ 0 < A 0 + ε₀ * B 0 := by
      rcases h1 0 with hA | hB
      · by_cases hBneg : B 0 < 0
        · refine ⟨min ε₁ (A 0 / (2 * (-B 0))), ?_, min_le_left _ _, ?_⟩
          · exact lt_min hε₁ (div_pos hA (mul_pos two_pos (neg_pos.mpr hBneg)))
          · have hle : min ε₁ (A 0 / (2 * (-B 0))) ≤ A 0 / (2 * (-B 0)) := min_le_right _ _
            have hmul : min ε₁ (A 0 / (2 * (-B 0))) * (-B 0) ≤ A 0 / 2 := by
              calc min ε₁ (A 0 / (2 * (-B 0))) * (-B 0)
                  ≤ (A 0 / (2 * (-B 0))) * (-B 0) :=
                    mul_le_mul_of_nonneg_right hle (neg_pos.mpr hBneg).le
                _ = A 0 / 2 := by field_simp [hBneg.ne]
            linarith
        · push Not at hBneg
          exact ⟨ε₁, hε₁, le_rfl, add_pos_of_pos_of_nonneg hA (mul_nonneg hε₁.le hBneg)⟩
      · exact ⟨ε₁, hε₁, le_rfl, add_pos_of_nonneg_of_pos (h0 0) (mul_pos hε₁ hB)⟩
    obtain ⟨ε, hεpos, hεle, hhead⟩ := hε0
    refine ⟨ε, hεpos, fun k => ?_⟩
    refine Fin.cases hhead (fun j => ?_) k
    have hcomb : A j.succ + ε * B j.succ =
        (1 - ε / ε₁) * A j.succ + (ε / ε₁) * (A j.succ + ε₁ * B j.succ) := by
      field_simp [hε₁.ne']; ring
    rw [hcomb]
    have hqpos : 0 < ε / ε₁ := div_pos hεpos hε₁
    have hqle : ε / ε₁ ≤ 1 := (div_le_one hε₁).mpr hεle
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hqle) (h0 j.succ))
      (mul_pos hqpos (htail j))

/-! ### 1. `depthZ46B` (Cycle `0, 4, 6, 3, 5`) -/

private lemma cB_rho_edge_6_3_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (w : Fin 7) (hw1 : w ≠ 6) (hw2 : w ≠ 3) (hw3 : w ≠ 2) :
    (Matrix.of ![Y 3 - Y 6, Y w - Y 6, Y 3 - Y 2]).det < 0 := by
  have hswap (v : Fin 3 → ℝ) :
      (Matrix.of ![Y 3 - Y 6, v - Y 6, Y 3 - Y 2]).det =
        -(Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, v - Y 2]).det := by
    simp [Matrix.det_fin_three]; ring
  rw [hswap]
  fin_cases w
  · exact neg_lt_zero.mpr H.d0
  · exact neg_lt_zero.mpr H.d1
  · exact absurd rfl hw3
  · exact absurd rfl hw2
  · exact neg_lt_zero.mpr H.d4
  · exact neg_lt_zero.mpr H.d5
  · exact absurd rfl hw1

private lemma cB_sig_2_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, Y 4 - Y 6]).det < 0 := by
  have h1 : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, Y 4 - Y 6]).det =
      -((s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by
    have hx := H.hx3
    have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
      have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
      have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
      have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    simp [Matrix.det_fin_three, h30, h31, h32]; ring
  rw [h1]; exact neg_lt_zero.mpr (mul_pos H.hst H.a6)

private lemma cB_sig_3_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 4 - Y 6]).det < 0 := by
  have h1 : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 4 - Y 6]).det =
      -(s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by
    have hx := H.hx3
    have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
      have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
      have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
      have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    simp [Matrix.det_fin_three, h30, h31, h32]; ring
  rw [h1]; exact neg_lt_zero.mpr (mul_pos H.hs H.a6)

private lemma cB_sig_4_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 4 - Y 6]).det < 0 := by
  have h1 : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 4 - Y 6]).det =
      -(Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
    simp [Matrix.det_fin_three]; ring
  rw [h1]; exact neg_lt_zero.mpr H.a6

/-! ### 2. `depthZ46A` (Cycle `0, 4, 3, 2, 5`) -/

private lemma cA_rho_0_w_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (w : Fin 7) (hw1 : w ≠ 0) (hw2 : w ≠ 4) (hw3 : w ≠ 6) :
    (Matrix.of ![Y 4 - Y 0, Y w - Y 0, Y 4 - Y 6]).det < 0 := by
  have hswap (v : Fin 3 → ℝ) :
      (Matrix.of ![Y 4 - Y 0, v - Y 0, Y 4 - Y 6]).det =
        (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, v - Y 0]).det := by
    simp [Matrix.det_fin_three]; ring
  rw [hswap]
  fin_cases w
  · exact absurd rfl hw1
  · exact H.b1
  · exact H.b2
  · exact H.b3
  · exact absurd rfl hw2
  · exact H.b5
  · exact absurd rfl hw3

private lemma cA_rho_1_0_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 4, Y 0 - Y 4, Y 4 - Y 6]).det < 0 := by
  have h1 : (Matrix.of ![Y 3 - Y 4, Y 0 - Y 4, Y 4 - Y 6]).det =
      -(t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by
    have hx := H.hx3
    have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
      have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
      have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
      have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    simp [Matrix.det_fin_three, h30, h31, h32]; ring
  rw [h1]; exact neg_lt_zero.mpr (mul_pos H.ht H.a6)

private lemma cA_rho_1_5_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, Y 4 - Y 6]).det < 0 := by
  have h1 : (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, Y 4 - Y 6]).det =
      -((s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by
    have hx := H.hx3
    have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
      have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
      have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
      have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    simp [Matrix.det_fin_three, h30, h31, h32]; ring
  rw [h1]; exact neg_lt_zero.mpr (mul_pos H.hst H.a6)

private lemma cA_rho_4_3_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, Y 4 - Y 6]).det < 0 := by
  have h1 : (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, Y 4 - Y 6]).det =
      -(s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by
    have hx := H.hx3
    have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
      have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
      have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
      have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    simp [Matrix.det_fin_three, h30, h31, h32]; ring
  rw [h1]; exact neg_lt_zero.mpr (mul_pos H.hs H.a6)

private lemma cA_rho_4_6_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 4 - Y 6]).det < 0 := by
  have h1 : (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 4 - Y 6]).det =
      (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det := by
    simp [Matrix.det_fin_three]; ring
  rw [h1]; exact H.b5

private lemma cA_sig_0_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 3 - Y 2]).det < 0 := rho_0_4_3_lt H

private lemma cA_sig_3_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 3 - Y 2]).det < 0 := by
  have h1 : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 3 - Y 2]).det =
      -(s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) := by
    have hx := H.hx3
    have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
      have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
      have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
      have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
    simp [Matrix.det_fin_three, h30, h31, h32]; ring
  rw [h1]; exact neg_lt_zero.mpr (mul_pos H.hs H.a2)

/-! ### 3. `depthM40` (Cycle `0, 1, 2, 3, 4`) -/

private lemma cM_sig_0_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    0 < (Matrix.of ![Y 1 - Y 0, Y 2 - Y 0, Y 0 - Y 4]).det := by
  have h1 : (Matrix.of ![Y 1 - Y 0, Y 2 - Y 0, Y 0 - Y 4]).det = Y 4 2 := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2]
    simp
  rw [h1]; exact H.p42

end Minimality.T24.ResidueRows
