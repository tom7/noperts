module

public import Minimality.ResidueRows2
public import Minimality.ResidueLiterals

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# HT131: `depthZ40''` with Only Shape Inequalities Left

Proves:
1. Strict (`< 0`) chamber row lemmas from `Facts` (plus strict `g < 0` for `rho_0_4_1_lt`, `rho_4_6_1_lt`, `rho_4_6_5_lt`).
2. `strictQ_of` and `strictS_of`: constructing `StrictQ Y` and `StrictS Y` by two-step ε-perturbation
   from `Facts Y s t`, `g < 0`, `hc2 < 0`, `hc3 < 0`.
3. `depthZ40''`: `depthZ40'` with `hQ, hS` removed and `hc3` replaced by `1 < t` (via `ResidueLiterals.hc3_t`
   and `Facts.a2`), leaving only `F, hs, ht, hx3, g < 0, hc2 < 0, 1 < t`.
-/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.T24 Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarWire
  Minimality.T24.CollarI1T Minimality.T24.CollarI1 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.Split Minimality.H21 Minimality.CoverOB1.K836Cell

namespace Minimality.T24.ResidueRows

/-! ### 0. Helpers: `det` ↔ `det3` Bridge and Finite ε-Perturbation -/

private lemma det_eq_det3 (u v w : Fin 3 → ℝ) :
    (Matrix.of ![u, v, w]).det = Minimality.Farkas3D.det3 u v w := by
  simp [Matrix.det_fin_three, Minimality.Farkas3D.det3_eq]
  ring

private lemma det_add_right (u v a b : Fin 3 → ℝ) :
    (Matrix.of ![u, v, a + b]).det =
      (Matrix.of ![u, v, a]).det + (Matrix.of ![u, v, b]).det := by
  simp [Matrix.det_fin_three]
  ring

private lemma det_neg_right (u v a : Fin 3 → ℝ) :
    (Matrix.of ![u, v, -a]).det = -(Matrix.of ![u, v, a]).det := by
  simp [Matrix.det_fin_three]
  ring

private lemma det_smul_right (u v a : Fin 3 → ℝ) (c : ℝ) :
    (Matrix.of ![u, v, c • a]).det = c * (Matrix.of ![u, v, a]).det :=
  det_smul3 u v a c

private lemma exists_pos_pert {n : ℕ} (A B : Fin n → ℝ)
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

/-! ### 1. Strict Chamber Row Lemmas from `Facts` -/

local macro "facts_unpack_linarith" H:ident : tactic => `(tactic| (
  have h345 := ($H).h345
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := $H
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 ⊢
  linarith))

theorem rho_0_4_1_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0) :
    (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, Y 3 - Y 2]).det < 0 := by
  have hg1 : 0 < -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := neg_pos.mpr hg
  have h345 := H.h345
  have e3 := H.hx3
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  have e30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have := congrFun e3 0; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun e3 1; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have := congrFun e3 2; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  rw [e30, e31, e32] at *
  by_contra hT
  push Not at hT
  linarith [mul_nonneg a6.le hT,
    mul_pos a1 a1, mul_pos a1 a2, mul_pos a1 a6, mul_pos a1 (neg_pos.mpr b1), mul_pos a1 (neg_pos.mpr b2), mul_pos a1 (neg_pos.mpr b3), mul_pos a1 (neg_pos.mpr b5), mul_pos a1 (neg_pos.mpr c1), mul_pos a1 (neg_pos.mpr c3), mul_pos a1 (neg_pos.mpr c4), mul_pos a1 (neg_pos.mpr c6), mul_pos a1 hs, mul_pos a1 ht,
    mul_pos a2 a2, mul_pos a2 a6, mul_pos a2 (neg_pos.mpr b1), mul_pos a2 (neg_pos.mpr b2), mul_pos a2 (neg_pos.mpr b3), mul_pos a2 (neg_pos.mpr b5), mul_pos a2 (neg_pos.mpr c1), mul_pos a2 (neg_pos.mpr c3), mul_pos a2 (neg_pos.mpr c4), mul_pos a2 (neg_pos.mpr c6), mul_pos a2 hs, mul_pos a2 ht,
    mul_pos a6 a6, mul_pos a6 (neg_pos.mpr b1), mul_pos a6 (neg_pos.mpr b2), mul_pos a6 (neg_pos.mpr b3), mul_pos a6 (neg_pos.mpr b5), mul_pos a6 (neg_pos.mpr c1), mul_pos a6 (neg_pos.mpr c3), mul_pos a6 (neg_pos.mpr c4), mul_pos a6 (neg_pos.mpr c6), mul_pos a6 hs, mul_pos a6 ht,
    mul_pos (neg_pos.mpr b1) (neg_pos.mpr b1), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b2), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b1) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b1) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b1) hs, mul_pos (neg_pos.mpr b1) ht,
    mul_pos (neg_pos.mpr b2) (neg_pos.mpr b2), mul_pos (neg_pos.mpr b2) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b2) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b2) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b2) hs, mul_pos (neg_pos.mpr b2) ht,
    mul_pos (neg_pos.mpr b3) (neg_pos.mpr b3), mul_pos (neg_pos.mpr b3) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b3) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b3) hs, mul_pos (neg_pos.mpr b3) ht,
    mul_pos (neg_pos.mpr b5) (neg_pos.mpr b5), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c1), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c3), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c4), mul_pos (neg_pos.mpr b5) (neg_pos.mpr c6), mul_pos (neg_pos.mpr b5) hs, mul_pos (neg_pos.mpr b5) ht,
    mul_pos (neg_pos.mpr c1) (neg_pos.mpr c1), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c3), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c1) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c1) hs, mul_pos (neg_pos.mpr c1) ht,
    mul_pos (neg_pos.mpr c3) (neg_pos.mpr c3), mul_pos (neg_pos.mpr c3) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c3) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c3) hs, mul_pos (neg_pos.mpr c3) ht,
    mul_pos (neg_pos.mpr c4) (neg_pos.mpr c4), mul_pos (neg_pos.mpr c4) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c4) hs, mul_pos (neg_pos.mpr c4) ht,
    mul_pos (neg_pos.mpr c6) (neg_pos.mpr c6), mul_pos (neg_pos.mpr c6) hs, mul_pos (neg_pos.mpr c6) ht,
    mul_pos hs hs, mul_pos hs ht, mul_pos ht ht,
    mul_pos a1 hg1, mul_pos a2 hg1, mul_pos a6 hg1, mul_pos (neg_pos.mpr b1) hg1, mul_pos (neg_pos.mpr b2) hg1, mul_pos (neg_pos.mpr b3) hg1, mul_pos (neg_pos.mpr b5) hg1, mul_pos (neg_pos.mpr c1) hg1, mul_pos (neg_pos.mpr c3) hg1, mul_pos (neg_pos.mpr c4) hg1, mul_pos (neg_pos.mpr c6) hg1, mul_pos hs hg1, mul_pos ht hg1, mul_pos hg1 hg1,
    mul_pos d0 a1, mul_pos d0 a2, mul_pos d0 a6, mul_pos d0 (neg_pos.mpr b1), mul_pos d0 (neg_pos.mpr b2), mul_pos d0 (neg_pos.mpr b3), mul_pos d0 (neg_pos.mpr b5), mul_pos d0 (neg_pos.mpr c1), mul_pos d0 (neg_pos.mpr c3), mul_pos d0 (neg_pos.mpr c4), mul_pos d0 (neg_pos.mpr c6), mul_pos d0 hs, mul_pos d0 ht,
    mul_pos d1 a1, mul_pos d1 a2, mul_pos d1 a6, mul_pos d1 (neg_pos.mpr b1), mul_pos d1 (neg_pos.mpr b2), mul_pos d1 (neg_pos.mpr b3), mul_pos d1 (neg_pos.mpr b5), mul_pos d1 (neg_pos.mpr c1), mul_pos d1 (neg_pos.mpr c3), mul_pos d1 (neg_pos.mpr c4), mul_pos d1 (neg_pos.mpr c6), mul_pos d1 hs, mul_pos d1 ht,
    mul_pos d4 a1, mul_pos d4 a2, mul_pos d4 a6, mul_pos d4 (neg_pos.mpr b1), mul_pos d4 (neg_pos.mpr b2), mul_pos d4 (neg_pos.mpr b3), mul_pos d4 (neg_pos.mpr b5), mul_pos d4 (neg_pos.mpr c1), mul_pos d4 (neg_pos.mpr c3), mul_pos d4 (neg_pos.mpr c4), mul_pos d4 (neg_pos.mpr c6), mul_pos d4 hs, mul_pos d4 ht,
    mul_pos d5 a1, mul_pos d5 a2, mul_pos d5 a6, mul_pos d5 (neg_pos.mpr b1), mul_pos d5 (neg_pos.mpr b2), mul_pos d5 (neg_pos.mpr b3), mul_pos d5 (neg_pos.mpr b5), mul_pos d5 (neg_pos.mpr c1), mul_pos d5 (neg_pos.mpr c3), mul_pos d5 (neg_pos.mpr c4), mul_pos d5 (neg_pos.mpr c6), mul_pos d5 hs, mul_pos d5 ht,
    mul_pos e0 a1, mul_pos e0 a2, mul_pos e0 a6, mul_pos e0 (neg_pos.mpr b1), mul_pos e0 (neg_pos.mpr b2), mul_pos e0 (neg_pos.mpr b3), mul_pos e0 (neg_pos.mpr b5), mul_pos e0 (neg_pos.mpr c1), mul_pos e0 (neg_pos.mpr c3), mul_pos e0 (neg_pos.mpr c4), mul_pos e0 (neg_pos.mpr c6), mul_pos e0 hs, mul_pos e0 ht,
    mul_pos e1 a1, mul_pos e1 a2, mul_pos e1 a6, mul_pos e1 (neg_pos.mpr b1), mul_pos e1 (neg_pos.mpr b2), mul_pos e1 (neg_pos.mpr b3), mul_pos e1 (neg_pos.mpr b5), mul_pos e1 (neg_pos.mpr c1), mul_pos e1 (neg_pos.mpr c3), mul_pos e1 (neg_pos.mpr c4), mul_pos e1 (neg_pos.mpr c6), mul_pos e1 hs, mul_pos e1 ht,
    mul_pos e2 a1, mul_pos e2 a2, mul_pos e2 a6, mul_pos e2 (neg_pos.mpr b1), mul_pos e2 (neg_pos.mpr b2), mul_pos e2 (neg_pos.mpr b3), mul_pos e2 (neg_pos.mpr b5), mul_pos e2 (neg_pos.mpr c1), mul_pos e2 (neg_pos.mpr c3), mul_pos e2 (neg_pos.mpr c4), mul_pos e2 (neg_pos.mpr c6), mul_pos e2 hs, mul_pos e2 ht,
    mul_pos e5 a1, mul_pos e5 a2, mul_pos e5 a6, mul_pos e5 (neg_pos.mpr b1), mul_pos e5 (neg_pos.mpr b2), mul_pos e5 (neg_pos.mpr b3), mul_pos e5 (neg_pos.mpr b5), mul_pos e5 (neg_pos.mpr c1), mul_pos e5 (neg_pos.mpr c3), mul_pos e5 (neg_pos.mpr c4), mul_pos e5 (neg_pos.mpr c6), mul_pos e5 hs, mul_pos e5 ht,
    mul_pos f0 a1, mul_pos f0 a2, mul_pos f0 a6, mul_pos f0 (neg_pos.mpr b1), mul_pos f0 (neg_pos.mpr b2), mul_pos f0 (neg_pos.mpr b3), mul_pos f0 (neg_pos.mpr b5), mul_pos f0 (neg_pos.mpr c1), mul_pos f0 (neg_pos.mpr c3), mul_pos f0 (neg_pos.mpr c4), mul_pos f0 (neg_pos.mpr c6), mul_pos f0 hs, mul_pos f0 ht,
    mul_pos f1 a1, mul_pos f1 a2, mul_pos f1 a6, mul_pos f1 (neg_pos.mpr b1), mul_pos f1 (neg_pos.mpr b2), mul_pos f1 (neg_pos.mpr b3), mul_pos f1 (neg_pos.mpr b5), mul_pos f1 (neg_pos.mpr c1), mul_pos f1 (neg_pos.mpr c3), mul_pos f1 (neg_pos.mpr c4), mul_pos f1 (neg_pos.mpr c6), mul_pos f1 hs, mul_pos f1 ht,
    mul_pos f4 a1, mul_pos f4 a2, mul_pos f4 a6, mul_pos f4 (neg_pos.mpr b1), mul_pos f4 (neg_pos.mpr b2), mul_pos f4 (neg_pos.mpr b3), mul_pos f4 (neg_pos.mpr b5), mul_pos f4 (neg_pos.mpr c1), mul_pos f4 (neg_pos.mpr c3), mul_pos f4 (neg_pos.mpr c4), mul_pos f4 (neg_pos.mpr c6), mul_pos f4 hs, mul_pos f4 ht,
    mul_pos f6 a1, mul_pos f6 a2, mul_pos f6 a6, mul_pos f6 (neg_pos.mpr b1), mul_pos f6 (neg_pos.mpr b2), mul_pos f6 (neg_pos.mpr b3), mul_pos f6 (neg_pos.mpr b5), mul_pos f6 (neg_pos.mpr c1), mul_pos f6 (neg_pos.mpr c3), mul_pos f6 (neg_pos.mpr c4), mul_pos f6 (neg_pos.mpr c6), mul_pos f6 hs, mul_pos f6 ht]

theorem rho_0_4_2_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, Y 3 - Y 2]).det < 0 := by
  have h1 : (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, Y 3 - Y 2]).det =
      -(t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) := by
    rw [show Y 3 - Y 2 = (Y 3 - Y 0) - (Y 2 - Y 0) by abel, H.hx3]
    simp [Matrix.det_fin_three]; ring
  rw [h1]; exact neg_lt_zero.mpr (mul_pos H.ht H.a2)

theorem rho_0_4_3_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 3 - Y 2]).det < 0 := by
  have h1 : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 3 - Y 2]).det =
      -(t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) := by
    rw [show Y 3 - Y 2 = (Y 3 - Y 0) - (Y 2 - Y 0) by abel, H.hx3]
    simp [Matrix.det_fin_three]; ring
  rw [h1]; exact neg_lt_zero.mpr (mul_pos H.ht H.a2)

theorem rho_0_4_5_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 3 - Y 2]).det < 0 := by
  facts_unpack_linarith H

theorem rho_4_6_0_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (_H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0) :
    (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 3 - Y 2]).det < 0 := by
  have h1 : (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 3 - Y 2]).det =
      (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := by
    simp [Matrix.det_fin_three]; ring
  rw [h1]; exact hg

theorem rho_4_6_1_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0) :
    (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 3 - Y 2]).det < 0 := by
  have hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := neg_nonneg.mpr hg.le
  have h345 := H.h345
  have e3 := H.hx3
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  have e30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have := congrFun e3 0; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun e3 1; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have := congrFun e3 2; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  rw [e30, e31, e32] at *
  by_contra hT
  push Not at hT
  linarith [mul_nonneg (neg_pos.mpr b2).le hT, mul_nonneg p40.le hg1, mul_pos (neg_pos.mpr b1) d4]

theorem rho_4_6_2_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 3 - Y 2]).det < 0 := by
  facts_unpack_linarith H

theorem rho_4_6_3_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 3 - Y 2]).det < 0 := by
  facts_unpack_linarith H

theorem rho_4_6_5_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0) :
    (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 3 - Y 2]).det < 0 := by
  have hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := neg_nonneg.mpr hg.le
  have h345 := H.h345
  have e3 := H.hx3
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  have e30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have := congrFun e3 0; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun e3 1; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have := congrFun e3 2; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 hg1 ⊢
  rw [e30, e31, e32] at *
  by_contra hT
  push Not at hT
  linarith [mul_nonneg ht.le hT, e2, mul_nonneg hst.le hg1]

theorem rho_6_2_0_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 6, Y 0 - Y 6, Y 3 - Y 2]).det < 0 := by
  facts_unpack_linarith H

theorem rho_6_2_1_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 6, Y 1 - Y 6, Y 3 - Y 2]).det < 0 := by
  facts_unpack_linarith H

theorem rho_6_2_4_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 6, Y 4 - Y 6, Y 3 - Y 2]).det < 0 := by
  facts_unpack_linarith H

theorem rho_6_2_5_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 6, Y 5 - Y 6, Y 3 - Y 2]).det < 0 := by
  facts_unpack_linarith H

theorem rho_3_5_0_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 3 - Y 2]).det < 0 := by
  facts_unpack_linarith H

theorem rho_3_5_1_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, Y 3 - Y 2]).det < 0 := by
  facts_unpack_linarith H

theorem rho_3_5_4_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, Y 3 - Y 2]).det < 0 := by
  facts_unpack_linarith H

theorem rho_3_5_6_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, Y 3 - Y 2]).det < 0 := by
  facts_unpack_linarith H

theorem rho_5_0_1_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, Y 3 - Y 2]).det < 0 := by
  have h1 : (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, Y 3 - Y 2]).det =
      -(s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) +
        (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
    rw [show Y 3 - Y 2 = (Y 3 - Y 0) - (Y 2 - Y 0) by abel, H.hx3]
    simp [Matrix.det_fin_three]; ring
  rw [h1]
  linarith [mul_pos H.hs H.a1, H.c1]

theorem rho_5_0_2_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, Y 3 - Y 2]).det < 0 := by
  facts_unpack_linarith H

theorem rho_5_0_3_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, Y 3 - Y 2]).det < 0 := by
  facts_unpack_linarith H

theorem rho_5_0_4_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 3 - Y 2]).det < 0 := by
  facts_unpack_linarith H

theorem rho_5_0_6_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 3 - Y 2]).det < 0 := by
  have h1 : (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 3 - Y 2]).det =
      -(s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) +
        (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
    rw [show Y 3 - Y 2 = (Y 3 - Y 0) - (Y 2 - Y 0) by abel, H.hx3]
    simp [Matrix.det_fin_three]; ring
  rw [h1]
  linarith [mul_pos H.hs H.a6, H.c6]

theorem sigE_1_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 4 - Y 0]).det < 0 := by
  facts_unpack_linarith H

/-! ### 2. `strictQ_of` and `strictS_of` -/

/-- Construct `StrictQ Y` from `Facts Y s t` and `g < 0` using the two-step perturbation
`q0 = -(Y 3 - Y 2) - ε₁ • (Y 6 - Y 2) + ε₂ • (Y 0 - Y 2)`. -/
theorem strictQ_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0) :
    StrictQ Y := by
  let qBase : Fin 3 → ℝ := -(Y 3 - Y 2)
  let q1 : Fin 3 → ℝ := -(Y 6 - Y 2)
  let q2 : Fin 3 → ℝ := Y 0 - Y 2
  let iOf (k : Fin 42) : ZMod 6 := (k.val / 7 : ℕ)
  let wOf (k : Fin 42) : Fin 7 := ⟨k.val % 7, Nat.mod_lt _ (by decide)⟩
  let A1 (k : Fin 42) : ℝ :=
    if wOf k ≠ c6 (iOf k) ∧ wOf k ≠ c6 (iOf k + 1) then
      (Matrix.of ![Y (c6 (iOf k + 1)) - Y (c6 (iOf k)), Y (wOf k) - Y (c6 (iOf k)), qBase]).det
    else 1
  let B1 (k : Fin 42) : ℝ :=
    if wOf k ≠ c6 (iOf k) ∧ wOf k ≠ c6 (iOf k + 1) then
      (Matrix.of ![Y (c6 (iOf k + 1)) - Y (c6 (iOf k)), Y (wOf k) - Y (c6 (iOf k)), q1]).det
    else 0
  let B1' (k : Fin 42) : ℝ :=
    if (iOf k = 2 ∧ wOf k = 3) ∨ (iOf k = 3 ∧ wOf k = 6) then 1 else B1 k
  have hg1 : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := neg_nonneg.mpr hg.le
  have hr461 : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 3 - Y 2]).det ≤ 0 := (rho_4_6_1_lt H hg).le
  have hr465 : (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 3 - Y 2]).det ≤ 0 := (rho_4_6_5_lt H hg).le
  have hA1_nonneg : ∀ k : Fin 42, 0 ≤ A1 k := by
    intro k
    dsimp only [A1]
    split_ifs with h
    · rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_nonneg]
      exact rho_nonpos H hg1 hr461 hr465 _ _ h.1 h.2
    · exact zero_le_one
  have hB1_zero : ∀ k : Fin 42, (iOf k = 2 ∧ wOf k = 3) ∨ (iOf k = 3 ∧ wOf k = 6) →
      A1 k = 0 ∧ B1 k = 0 := by
    intro k hk
    have hne : wOf k ≠ c6 (iOf k) ∧ wOf k ≠ c6 (iOf k + 1) := by
      rcases hk with ⟨hi, hw⟩ | ⟨hi, hw⟩ <;> rw [hi, hw] <;> decide
    dsimp only [A1, B1]
    rw [ite_eq_left hne, ite_eq_left hne]
    rcases hk with ⟨hi, hw⟩ | ⟨hi, hw⟩
    · rw [hi, hw]
      simp only [z6a1, c6_eval, qBase, q1, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply]
      constructor <;> ring
    · rw [hi, hw]
      simp only [z6a1, c6_eval, qBase, q1, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply]
      constructor <;> ring
  have h1_or : ∀ k : Fin 42, 0 < A1 k ∨ 0 < B1' k := by
    intro k
    dsimp only [A1, B1', B1]
    by_cases hne : wOf k ≠ c6 (iOf k) ∧ wOf k ≠ c6 (iOf k + 1)
    · rw [ite_eq_left hne, ite_eq_left hne]
      rcases zmod6_cases (iOf k) with hi | hi | hi | hi | hi | hi <;>
        simp only [hi, z6a1, c6_eval] at hne ⊢ <;>
        revert hne <;> generalize wOf k = w <;> intro hne <;> fin_cases w
      · exact absurd rfl hne.1
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_0_4_1_lt H hg
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_0_4_2_lt H
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_0_4_3_lt H
      · exact absurd rfl hne.2
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_0_4_5_lt H
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact hg
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_4_6_0_lt H hg
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_4_6_1_lt H hg
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_4_6_2_lt H
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_4_6_3_lt H
      · exact absurd rfl hne.1
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_4_6_5_lt H hg
      · exact absurd rfl hne.2
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_6_2_0_lt H
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_6_2_1_lt H
      · exact absurd rfl hne.2
      · right; simp
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_6_2_4_lt H
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_6_2_5_lt H
      · exact absurd rfl hne.1
      · right; simp
        rw [show q1 = -(Y 6 - Y 2) from rfl, det_neg_right]
        have := H.d0; simp [Matrix.det_fin_three] at this ⊢; linarith
      · right; simp
        rw [show q1 = -(Y 6 - Y 2) from rfl, det_neg_right]
        have := H.d1; simp [Matrix.det_fin_three] at this ⊢; linarith
      · exact absurd rfl hne.1
      · exact absurd rfl hne.2
      · right; simp
        rw [show q1 = -(Y 6 - Y 2) from rfl, det_neg_right]
        have := H.d4; simp [Matrix.det_fin_three] at this ⊢; linarith
      · right; simp
        rw [show q1 = -(Y 6 - Y 2) from rfl, det_neg_right]
        have := H.d5; simp [Matrix.det_fin_three] at this ⊢; linarith
      · right; simp
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_3_5_0_lt H
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_3_5_1_lt H
      · right; simp
        rw [show q1 = -(Y 6 - Y 2) from rfl, det_neg_right]
        have := H.d5; simp [Matrix.det_fin_three] at this ⊢; linarith
      · exact absurd rfl hne.1
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_3_5_4_lt H
      · exact absurd rfl hne.2
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_3_5_6_lt H
      · exact absurd rfl hne.2
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_5_0_1_lt H
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_5_0_2_lt H
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_5_0_3_lt H
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_5_0_4_lt H
      · exact absurd rfl hne.1
      · left; rw [show qBase = -(Y 3 - Y 2) from rfl, det_neg_right, neg_pos]; exact rho_5_0_6_lt H
    · rw [ite_eq_right hne]; left; exact one_pos
  obtain ⟨ε₁, hε₁, hstep1⟩ := exists_pos_pert A1 B1' hA1_nonneg h1_or
  let A2 (k : Fin 42) : ℝ := A1 k + ε₁ * B1 k
  let B2 (k : Fin 42) : ℝ :=
    if wOf k ≠ c6 (iOf k) ∧ wOf k ≠ c6 (iOf k + 1) then
      (Matrix.of ![Y (c6 (iOf k + 1)) - Y (c6 (iOf k)), Y (wOf k) - Y (c6 (iOf k)), q2]).det
    else 0
  have hA2_nonneg : ∀ k : Fin 42, 0 ≤ A2 k := by
    intro k
    by_cases hk : (iOf k = 2 ∧ wOf k = 3) ∨ (iOf k = 3 ∧ wOf k = 6)
    · obtain ⟨ha, hb⟩ := hB1_zero k hk
      simp [A2, ha, hb]
    · have hb : B1' k = B1 k := by simp [B1', hk]
      have hpos := hstep1 k
      rw [hb] at hpos
      exact hpos.le
  have h2_or : ∀ k : Fin 42, 0 < A2 k ∨ 0 < B2 k := by
    intro k
    by_cases hk : (iOf k = 2 ∧ wOf k = 3) ∨ (iOf k = 3 ∧ wOf k = 6)
    · right
      have hne : wOf k ≠ c6 (iOf k) ∧ wOf k ≠ c6 (iOf k + 1) := by
        rcases hk with ⟨hi, hw⟩ | ⟨hi, hw⟩ <;> rw [hi, hw] <;> decide
      dsimp only [B2]
      rw [ite_eq_left hne]
      rcases hk with ⟨hi, hw⟩ | ⟨hi, hw⟩
      · rw [hi, hw]
        simp only [z6a1, c6_eval]
        have hd0 := H.d0
        have hdet : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 0 - Y 2]).det =
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
          simp [Matrix.det_fin_three]; ring
        rw [show q2 = Y 0 - Y 2 from rfl, hdet]; exact hd0
      · rw [hi, hw]
        simp only [z6a1, c6_eval]
        exact H.d0
    · left
      have hb : B1' k = B1 k := by simp [B1', hk]
      have hpos := hstep1 k
      rw [hb] at hpos
      exact hpos
  obtain ⟨ε₂, hε₂, hstep2⟩ := exists_pos_pert A2 B2 hA2_nonneg h2_or
  refine ⟨qBase + ε₁ • q1 + ε₂ • q2, fun i w h1 h2 => ?_⟩
  let k : Fin 42 := ⟨i.val * 7 + w.val, by
    have hi : i.val < 6 := i.val_lt
    have hw : w.val < 7 := w.isLt
    omega⟩
  have hik : iOf k = i := by
    dsimp only [iOf, k]
    have hw : w.val < 7 := w.isLt
    have hdiv : (i.val * 7 + w.val) / 7 = i.val := by omega
    rw [hdiv, ZMod.natCast_zmod_val]
  have hwk : wOf k = w := by
    ext; dsimp only [wOf, k]
    have hw : w.val < 7 := w.isLt
    omega
  have hne : wOf k ≠ c6 (iOf k) ∧ wOf k ≠ c6 (iOf k + 1) := by
    rw [hik, hwk]; exact ⟨h1, h2⟩
  have hpos := hstep2 k
  dsimp only [A2, A1, B1, B2] at hpos
  rw [ite_eq_left hne, ite_eq_left hne, ite_eq_left hne, hik, hwk] at hpos
  rw [det_add_right, det_add_right, det_smul_right, det_smul_right]
  exact hpos

/-- Construct `StrictS Y` from `Facts Y s t`, `hc2 < 0`, `hc3 < 0` using the two-step perturbation
`s0 = -(Y 4 - Y 0) + ε₁ • (Y 6 - Y 0) - ε₂ • (Y 2 - Y 0)`. -/
theorem strictS_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hc2 : (Matrix.of ![Y 2 - Y 6, Y 3 - Y 6, Y 4 - Y 0]).det < 0)
    (hc3 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 0]).det < 0) :
    StrictS Y := by
  let sBase : Fin 3 → ℝ := -(Y 4 - Y 0)
  let s1 : Fin 3 → ℝ := Y 6 - Y 0
  let s2 : Fin 3 → ℝ := -(Y 2 - Y 0)
  let A1 (i : Fin 6) : ℝ :=
    (Matrix.of ![Y (c6 ((i.val : ZMod 6) + 1)) - Y (c6 (i.val : ZMod 6)),
      Y (c6 ((i.val : ZMod 6) + 2)) - Y (c6 (i.val : ZMod 6)), sBase]).det
  let B1 (i : Fin 6) : ℝ :=
    (Matrix.of ![Y (c6 ((i.val : ZMod 6) + 1)) - Y (c6 (i.val : ZMod 6)),
      Y (c6 ((i.val : ZMod 6) + 2)) - Y (c6 (i.val : ZMod 6)), s1]).det
  let B1' (i : Fin 6) : ℝ := if i = 0 then 1 else B1 i
  have hA1_nonneg : ∀ i : Fin 6, 0 ≤ A1 i := by
    intro i
    dsimp only [A1]
    rw [show sBase = -(Y 4 - Y 0) from rfl, det_neg_right, neg_nonneg]
    exact sig_nonpos H hc2.le hc3.le (i.val : ZMod 6)
  have hB1_0 : A1 0 = 0 ∧ B1 0 = 0 := by
    dsimp only [A1, B1]
    simp only [Fin.val_zero, Nat.cast_zero, z6a1, z6a2, c6_eval, sBase, s1,
      Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.neg_apply, Pi.sub_apply]
    constructor <;> ring
  have h1_or : ∀ i : Fin 6, 0 < A1 i ∨ 0 < B1' i := by
    intro i
    fin_cases i
    · right; simp [B1']
    · left; dsimp only [A1]
      simp only [Fin.isValue, Nat.cast_one, z6a1, z6a2, c6_eval]
      rw [show sBase = -(Y 4 - Y 0) from rfl, det_neg_right, neg_pos]
      exact sigE_1_lt H
    · left; dsimp only [A1]
      simp only [Fin.isValue, Nat.cast_ofNat, z6a1, z6a2, c6_eval]
      rw [show sBase = -(Y 4 - Y 0) from rfl, det_neg_right, neg_pos]
      exact hc2
    · left; dsimp only [A1]
      simp only [Fin.isValue, Nat.cast_ofNat, z6a1, z6a2, c6_eval]
      rw [show sBase = -(Y 4 - Y 0) from rfl, det_neg_right, neg_pos]
      exact hc3
    · right; dsimp only [B1', B1]; rw [ite_eq_right (by decide)]
      simp only [Fin.isValue, Nat.cast_ofNat, z6a1, z6a2, c6_eval]
      have hdet : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 6 - Y 0]).det =
          s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
        rw [show Y 5 - Y 3 = (Y 5 - Y 0) - (Y 3 - Y 0) by abel,
            show Y 0 - Y 3 = -(Y 3 - Y 0) by abel, H.hx3]
        simp [Matrix.det_fin_three]; ring
      rw [show s1 = Y 6 - Y 0 from rfl, hdet]
      exact mul_pos H.hs H.a6
    · right; dsimp only [B1', B1]; rw [ite_eq_right (by decide)]
      simp only [Fin.isValue, Nat.cast_ofNat, z6a1, z6a2, c6_eval]
      have hdet : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 6 - Y 0]).det =
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
        simp [Matrix.det_fin_three]; ring
      rw [show s1 = Y 6 - Y 0 from rfl, hdet]
      exact H.a6
  obtain ⟨ε₁, hε₁, hstep1⟩ := exists_pos_pert A1 B1' hA1_nonneg h1_or
  let A2 (i : Fin 6) : ℝ := A1 i + ε₁ * B1 i
  let B2 (i : Fin 6) : ℝ :=
    (Matrix.of ![Y (c6 ((i.val : ZMod 6) + 1)) - Y (c6 (i.val : ZMod 6)),
      Y (c6 ((i.val : ZMod 6) + 2)) - Y (c6 (i.val : ZMod 6)), s2]).det
  have hA2_nonneg : ∀ i : Fin 6, 0 ≤ A2 i := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp [A2, hB1_0.1, hB1_0.2]
    · have hb : B1' i = B1 i := ite_eq_right hi
      have hpos := hstep1 i
      rw [hb] at hpos
      exact hpos.le
  have h2_or : ∀ i : Fin 6, 0 < A2 i ∨ 0 < B2 i := by
    intro i
    by_cases hi : i = 0
    · right; subst hi; dsimp only [B2]
      simp only [Fin.val_zero, Nat.cast_zero, z6a1, z6a2, c6_eval]
      rw [show s2 = -(Y 2 - Y 0) from rfl, det_neg_right, neg_pos]
      exact H.b2
    · left
      have hb : B1' i = B1 i := ite_eq_right hi
      have hpos := hstep1 i
      rw [hb] at hpos
      exact hpos
  obtain ⟨ε₂, hε₂, hstep2⟩ := exists_pos_pert A2 B2 hA2_nonneg h2_or
  refine ⟨sBase + ε₁ • s1 + ε₂ • s2, fun i => ?_⟩
  let k : Fin 6 := ⟨i.val, i.val_lt⟩
  have hik : (k.val : ZMod 6) = i := ZMod.natCast_zmod_val i
  have hpos := hstep2 k
  dsimp only [A2, A1, B1, B2] at hpos
  rw [hik] at hpos
  simp only [RimCell.omega]
  rw [det_add_right, det_add_right, det_smul_right, det_smul_right]
  exact hpos

/-! ### 3. `depthZ40''` with Only Shape Inequalities Left -/

/-- **S3''.** On the type-24 locus, `IsRupert (univ.image x) ∨ 0 ≤ ⟪x 4 - x 0, x 3 - x 2⟫`
from `F, hs, ht, hx3` and the three strict shape inequalities `g < 0`, `hc2 < 0`, `1 < t`. -/
theorem depthZ40'' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det < 0)
    (hc2 : (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det < 0)
    (ht1 : 1 < t) :
    IsRupert (univ.image x) ∨ 0 ≤ ⟪x 4 - x 0, x 3 - x 2⟫ := by
  have hE := frameE_det_ne_of_fac F
  have H := facts_of_fac F hs ht hx3
  have hhc3 : (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det < 0 := by
    rw [det_eq_det3]
    have ha2 : 0 < Minimality.Farkas3D.det3
        (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0)
        (frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0)
        (frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0) := by
      rw [← det_eq_det3]; exact H.a2
    rw [Minimality.ResidueLiterals.hc3_t (frameY x 1 0 2 6) H.hx3]
    exact mul_neg_of_neg_of_pos (by linarith) ha2
  have hg1 : 0 ≤ -(Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det := neg_nonneg.mpr hg.le
  have hr461 : (Matrix.of ![frameY x 1 0 2 6 6 - frameY x 1 0 2 6 4,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 4,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det ≤ 0 := (rho_4_6_1_lt H hg).le
  have hr465 : (Matrix.of ![frameY x 1 0 2 6 6 - frameY x 1 0 2 6 4,
      frameY x 1 0 2 6 5 - frameY x 1 0 2 6 4,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det ≤ 0 := (rho_4_6_5_lt H hg).le
  have hQ : StrictQ (frameY x 1 0 2 6) := strictQ_of H hg
  have hS : StrictS (frameY x 1 0 2 6) := strictS_of H hc2 hhc3
  have hPV := pivValid_S3 H hg1 hr461 hr465 hc2.le hhc3.le hQ hS
  rcases rowOr F (k := 6) (by norm_num) c6 c6_inj hPV with h | h
  swap
  · exact Or.inl h
  right
  have hsy : ∀ a b, frameGram x 1 0 2 6 a b = frameGram x 1 0 2 6 b a :=
    frameGram_symm x 1 0 2 6
  rw [pairG_pivC_eq _ hsy] at h
  have hip : ipG (frameGram x 1 0 2 6) (rhoS3 (frameY x 1 0 2 6))
      (sigS3 (frameY x 1 0 2 6) s t) =
      (vol0123 (frameY x 1 0 2 6) * ((s / t) * vol0346 (frameY x 1 0 2 6))) *
        ipG (frameGram x 1 0 2 6) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2)
          (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0) := by
    simp only [ipG, rhoS3, sigS3, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    ring
  have hmid : ⟪x 4 - x 0, x 3 - x 2⟫ =
      ipG (frameGram x 1 0 2 6) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2)
        (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0) := by
    rw [inner_frameGram x 1 0 2 6 hE 4 0 3 2]
    simp only [pairG, outerM, ipG, Fin.sum_univ_three]
    rw [hsy 1 0, hsy 2 0, hsy 2 1]
    ring
  have hk : 0 < vol0123 (frameY x 1 0 2 6) * ((s / t) * vol0346 (frameY x 1 0 2 6)) :=
    mul_pos_of_neg_of_neg H.vol0123_neg (mul_neg_of_pos_of_neg (div_pos hs ht) H.vol0346_neg)
  rw [hip] at h
  rw [hmid]
  by_contra hneg
  push Not at hneg
  nlinarith [mul_pos hk (neg_pos.mpr hneg)]

end Minimality.T24.ResidueRows

#print axioms Minimality.T24.ResidueRows.strictQ_of
#print axioms Minimality.T24.ResidueRows.strictS_of
#print axioms Minimality.T24.ResidueRows.depthZ40''
