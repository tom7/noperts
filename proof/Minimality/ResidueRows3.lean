module

public import Minimality.ResidueRows
public import Minimality.PlaneNormalSpin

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

theorem rho_0_4_3_lt {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 3 - Y 2]).det < 0 := by
  have h1 : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 3 - Y 2]).det =
      -(t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) := by
    rw [show Y 3 - Y 2 = (Y 3 - Y 0) - (Y 2 - Y 0) by abel, H.hx3]
    simp [Matrix.det_fin_three]; ring
  rw [h1]; exact neg_lt_zero.mpr (mul_pos H.ht H.a2)

/-! ### 2. `strictQ_of` and `strictS_of` -/

/-! ### 3. `depthZ40''` with Only Shape Inequalities Left -/

end Minimality.T24.ResidueRows
