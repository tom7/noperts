module

public import Minimality.ResidueRows6

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# HT138 Part B: Tail Depth Gaps from Single Pivot Rows (`ResidueRows7.lean`)

1. **`b1_gap`** (`T36` gap from `C0432|R:E32V6^E20V1+`, cycle `cB1 = ![0, 4, 3, 2]`):
   `IsRupert (univ.image x) ∨ 0 ≤ ⟪x 2 - x 5, x 6 - x 3⟫`,
   from `F : S0xFac 9 s0x_S24 x`, `hs : 0 < s`, `ht : 0 < t`, `hx3`, and the 4 strict
   determinant literals for `ρ = Y 2 - Y 5`:
   `(0,1) : det[Y4-Y0, Y1-Y0, Y2-Y5] > 0`, `(0,6) : det[Y4-Y0, Y6-Y0, Y2-Y5] > 0` (`= b2 - b5`),
   `(1,1) : det[Y3-Y4, Y1-Y4, Y2-Y5] > 0`, `(1,6) : det[Y3-Y4, Y6-Y4, Y2-Y5] > 0`.
   (`σ = Y 6 - Y 3` is strictly positive on all 4 cycle edges from `Facts` alone, and `q1 = Y 6 - Y 3`
   perturbs the two `0` entries `(2,5)` and `(3,5)` of `ρ` to strictly positive.)

2. **`b2_gap`** (`T32` gap from `C0635|R:E06V1^E63V2+`, cycle `cB2 = ![0, 6, 3, 5]`):
   `IsRupert (univ.image x) ∨ 0 ≤ ⟪x 6 - x 4, x 2 - x 3⟫`,
   from `F`, `hs`, `ht`, `hx3`, and the 4 strict determinant literals for `ρ = Y 6 - Y 4`:
   `(2,1) : det[Y5-Y3, Y1-Y3, Y6-Y4] > 0`, `(2,2) : det[Y5-Y3, Y2-Y3, Y6-Y4] > 0`,
   `(3,1) : det[Y0-Y5, Y1-Y5, Y6-Y4] > 0`, `(3,2) : det[Y0-Y5, Y2-Y5, Y6-Y4] > 0`.
   (`σ = Y 2 - Y 3` is strictly positive on all 4 cycle edges from `Facts` alone, and `q1 = Y 5 - Y 4`
   perturbs the two `0` entries `(0,4)` and `(1,4)` of `ρ` to strictly positive.)
-/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.T24 Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarWire
  Minimality.T24.CollarI1T Minimality.T24.CollarI1 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.Split Minimality.H21 Minimality.CoverOB1.K836Cell

namespace Minimality.T24.ResidueRows

def cB1 : ZMod 4 → Fin 7 := ![0, 4, 3, 2]
def cB2 : ZMod 4 → Fin 7 := ![0, 6, 3, 5]

theorem cB1_inj : Function.Injective cB1 := by decide
theorem cB2_inj : Function.Injective cB2 := by decide

private lemma zmod4_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> tauto

private lemma exists_pos_pert7 {n : ℕ} (A B : Fin n → ℝ)
    (hA : ∀ i, 0 ≤ A i) (hAB : ∀ i, 0 < A i ∨ 0 < B i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 < A i + ε * B i := by
  induction n with
  | zero => exact ⟨1, one_pos, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨ε₁, hε₁, htail⟩ := ih (fun j => A j.succ) (fun j => B j.succ)
      (fun j => hA j.succ) (fun j => hAB j.succ)
    have hε0 : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ 0 < A 0 + ε * B 0 := by
      rcases hAB 0 with hA0 | hB0
      · by_cases hBneg : B 0 < 0
        · refine ⟨min ε₁ (A 0 / (2 * (-B 0))), ?_, min_le_left _ _, ?_⟩
          · exact lt_min hε₁ (div_pos hA0 (mul_pos two_pos (neg_pos.mpr hBneg)))
          · have hle : min ε₁ (A 0 / (2 * (-B 0))) ≤ A 0 / (2 * (-B 0)) := min_le_right _ _
            have hmul : min ε₁ (A 0 / (2 * (-B 0))) * (-B 0) ≤ A 0 / 2 := by
              calc min ε₁ (A 0 / (2 * (-B 0))) * (-B 0)
                  ≤ (A 0 / (2 * (-B 0))) * (-B 0) :=
                    mul_le_mul_of_nonneg_right hle (neg_pos.mpr hBneg).le
                _ = A 0 / 2 := by field_simp [hBneg.ne]
            linarith
        · push Not at hBneg
          exact ⟨ε₁, hε₁, le_rfl, add_pos_of_pos_of_nonneg hA0 (mul_nonneg hε₁.le hBneg)⟩
      · exact ⟨ε₁, hε₁, le_rfl, add_pos_of_nonneg_of_pos (hA 0) (mul_pos hε₁ hB0)⟩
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
      (mul_nonneg (sub_nonneg.mpr hqle) (hA j.succ))
      (mul_pos hqpos (htail j))

private lemma det_add_right7 (u v w₁ w₂ : Fin 3 → ℝ) :
    (Matrix.of ![u, v, w₁ + w₂]).det =
      (Matrix.of ![u, v, w₁]).det + (Matrix.of ![u, v, w₂]).det := by
  simp [Matrix.det_fin_three]; ring

private lemma det_smul37 (u v w : Fin 3 → ℝ) (c : ℝ) :
    (Matrix.of ![u, v, c • w]).det = c * (Matrix.of ![u, v, w]).det := by
  simp [Matrix.det_fin_three]; ring

/-! ### B1 (`C0432|R:E32V6^E20V1+`) -/

theorem b1_sigma_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    ∀ i : ZMod 4,
      0 < (Matrix.of ![Y (cB1 (i + 1)) - Y (cB1 i), Y (cB1 (i + 2)) - Y (cB1 i), Y 6 - Y 3]).det := by
  have hx := H.hx3
  have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
    have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
    have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
    have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  intro i
  rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
    simp only [show cB1 (0 + 1) = 4 by decide, show cB1 (0 + 2) = 3 by decide, show cB1 0 = 0 by decide,
      show cB1 (1 + 1) = 3 by decide, show cB1 (1 + 2) = 2 by decide, show cB1 1 = 4 by decide,
      show cB1 (2 + 1) = 2 by decide, show cB1 (2 + 2) = 0 by decide, show cB1 2 = 3 by decide,
      show cB1 (3 + 1) = 0 by decide, show cB1 (3 + 2) = 4 by decide, show cB1 3 = 2 by decide]
  · have hdet : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 6 - Y 3]).det =
        t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp [Matrix.det_fin_three, h30, h31, h32]; ring
    rw [hdet]; exact mul_pos H.ht H.a6
  · have hdet : (Matrix.of ![Y 3 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det =
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
      simp [Matrix.det_fin_three]; ring
    rw [hdet]; exact H.d4
  · have hdet : (Matrix.of ![Y 2 - Y 3, Y 0 - Y 3, Y 6 - Y 3]).det =
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
      simp [Matrix.det_fin_three]; ring
    rw [hdet]; exact H.d0
  · have hdet : (Matrix.of ![Y 0 - Y 2, Y 4 - Y 2, Y 6 - Y 3]).det =
        -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det +
        t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      simp [Matrix.det_fin_three, h30, h31, h32]; ring
    rw [hdet]; exact add_pos (neg_pos.mpr H.b2) (mul_pos H.ht H.a2)

private lemma pivValid_cB1 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (h01 : 0 < (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, Y 2 - Y 5]).det)
    (h06 : 0 < (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 5]).det)
    (h11 : 0 < (Matrix.of ![Y 3 - Y 4, Y 1 - Y 4, Y 2 - Y 5]).det)
    (h16 : 0 < (Matrix.of ![Y 3 - Y 4, Y 6 - Y 4, Y 2 - Y 5]).det) :
    ∃ q0 s0 : Fin 3 → ℝ, PivValid Y cB1 (Y 2 - Y 5) (Y 6 - Y 3) q0 s0 := by
  have hx := H.hx3
  have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
    have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
    have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
    have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have hρ_nonneg : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cB1 i → w ≠ cB1 (i + 1) →
      0 ≤ (Matrix.of ![Y (cB1 (i + 1)) - Y (cB1 i), Y w - Y (cB1 i), Y 2 - Y 5]).det := by
    intro i w h1 h2
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
      simp only [show cB1 (0 + 1) = 4 by decide, show cB1 0 = 0 by decide,
        show cB1 (1 + 1) = 3 by decide, show cB1 1 = 4 by decide,
        show cB1 (2 + 1) = 2 by decide, show cB1 2 = 3 by decide,
        show cB1 (3 + 1) = 0 by decide, show cB1 3 = 2 by decide] at h1 h2 ⊢ <;>
      fin_cases w <;> simp only [Fin.reduceFinMk] at h1 h2 ⊢
    · exact absurd rfl h1
    · exact h01.le
    · have hdet : (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, Y 2 - Y 5]).det =
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact H.a2.le
    · have hdet : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 2 - Y 5]).det =
          t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
        simp [Matrix.det_fin_three, h30, h31, h32]; ring
      rw [hdet]; exact (mul_pos H.ht H.a2).le
    · exact absurd rfl h2
    · have hdet : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 5]).det =
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact H.a2.le
    · exact h06.le
    · have hdet : (Matrix.of ![Y 3 - Y 4, Y 0 - Y 4, Y 2 - Y 5]).det =
          t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
        simp [Matrix.det_fin_three, h30, h31, h32]; ring
      rw [hdet]; exact (mul_pos H.ht H.a2).le
    · exact h11.le
    · have hdet : (Matrix.of ![Y 3 - Y 4, Y 2 - Y 4, Y 2 - Y 5]).det =
          (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 2]).det * -1 := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact H.f4.le
    · exact absurd rfl h2
    · exact absurd rfl h1
    · have hdet : (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, Y 2 - Y 5]).det =
          (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
        simp [Matrix.det_fin_three, h30, h31, h32]; ring
      rw [hdet]; exact (mul_pos H.hst H.a2).le
    · exact h16.le
    · have hdet : (Matrix.of ![Y 2 - Y 3, Y 0 - Y 3, Y 2 - Y 5]).det =
          (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 2]).det * -1 := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact H.f0.le
    · have hdet : (Matrix.of ![Y 2 - Y 3, Y 1 - Y 3, Y 2 - Y 5]).det =
          (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det * -1 := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact H.f1.le
    · exact absurd rfl h2
    · exact absurd rfl h1
    · have hdet : (Matrix.of ![Y 2 - Y 3, Y 4 - Y 3, Y 2 - Y 5]).det =
          (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 2]).det * -1 := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact H.f4.le
    · have hdet : (Matrix.of ![Y 2 - Y 3, Y 5 - Y 3, Y 2 - Y 5]).det = 0 := by simp [Matrix.det_fin_three]; ring
      rw [hdet]
    · have hdet : (Matrix.of ![Y 2 - Y 3, Y 6 - Y 3, Y 2 - Y 5]).det =
          (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det * -1 := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact H.f6.le
    · exact absurd rfl h2
    · have hdet : (Matrix.of ![Y 0 - Y 2, Y 1 - Y 2, Y 2 - Y 5]).det = Y 5 2 := by
        simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY2]; rfl
      rw [hdet]; exact H.p52.le
    · exact absurd rfl h1
    · have hdet : (Matrix.of ![Y 0 - Y 2, Y 3 - Y 2, Y 2 - Y 5]).det =
          s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
        simp [Matrix.det_fin_three, h30, h31, h32]; ring
      rw [hdet]; exact (mul_pos H.hs H.a2).le
    · have hdet : (Matrix.of ![Y 0 - Y 2, Y 4 - Y 2, Y 2 - Y 5]).det =
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact H.a2.le
    · have hdet : (Matrix.of ![Y 0 - Y 2, Y 5 - Y 2, Y 2 - Y 5]).det = 0 := by simp [Matrix.det_fin_three]; ring
      rw [hdet]
    · have hdet : (Matrix.of ![Y 0 - Y 2, Y 6 - Y 2, Y 2 - Y 5]).det =
          -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact (neg_pos.mpr H.c6).le
  let q1 : Fin 3 → ℝ := Y 6 - Y 5
  let iOf (k : Fin 28) : ZMod 4 := (k.val / 7 : ℕ)
  let wOf (k : Fin 28) : Fin 7 := ⟨k.val % 7, Nat.mod_lt _ (by decide)⟩
  let A (k : Fin 28) : ℝ :=
    if wOf k ≠ cB1 (iOf k) ∧ wOf k ≠ cB1 (iOf k + 1) then
      (Matrix.of ![Y (cB1 (iOf k + 1)) - Y (cB1 (iOf k)), Y (wOf k) - Y (cB1 (iOf k)), Y 2 - Y 5]).det
    else 1
  let B (k : Fin 28) : ℝ :=
    if wOf k ≠ cB1 (iOf k) ∧ wOf k ≠ cB1 (iOf k + 1) then
      (Matrix.of ![Y (cB1 (iOf k + 1)) - Y (cB1 (iOf k)), Y (wOf k) - Y (cB1 (iOf k)), q1]).det
    else 0
  have hA_nonneg : ∀ k : Fin 28, 0 ≤ A k := by
    intro k; dsimp only [A]
    split_ifs with h
    · exact hρ_nonneg (iOf k) (wOf k) h.1 h.2
    · exact zero_le_one
  have hAB : ∀ k : Fin 28, 0 < A k ∨ 0 < B k := by
    intro k; dsimp only [A, B]
    by_cases hne : wOf k ≠ cB1 (iOf k) ∧ wOf k ≠ cB1 (iOf k + 1)
    · rw [ite_eq_left hne, ite_eq_left hne]
      rcases zmod4_cases (iOf k) with hi | hi | hi | hi <;>
        simp only [hi, show cB1 (0 + 1) = 4 by decide, show cB1 0 = 0 by decide,
          show cB1 (1 + 1) = 3 by decide, show cB1 1 = 4 by decide,
          show cB1 (2 + 1) = 2 by decide, show cB1 2 = 3 by decide,
          show cB1 (3 + 1) = 0 by decide, show cB1 3 = 2 by decide] at hne ⊢ <;>
        revert hne <;> generalize wOf k = w <;> intro hne <;> fin_cases w <;>
          simp only [Fin.reduceFinMk] at hne ⊢
      · exact absurd rfl hne.1
      · left; exact h01
      · left; have hdet : (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, Y 2 - Y 5]).det =
            (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact H.a2
      · left; have hdet : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, Y 2 - Y 5]).det =
            t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
          simp [Matrix.det_fin_three, h30, h31, h32]; ring
        rw [hdet]; exact mul_pos H.ht H.a2
      · exact absurd rfl hne.2
      · left; have hdet : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 5]).det =
            (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact H.a2
      · left; exact h06
      · left; have hdet : (Matrix.of ![Y 3 - Y 4, Y 0 - Y 4, Y 2 - Y 5]).det =
            t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
          simp [Matrix.det_fin_three, h30, h31, h32]; ring
        rw [hdet]; exact mul_pos H.ht H.a2
      · left; exact h11
      · left; have hdet : (Matrix.of ![Y 3 - Y 4, Y 2 - Y 4, Y 2 - Y 5]).det =
            (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 2]).det * -1 := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact H.f4
      · exact absurd rfl hne.2
      · exact absurd rfl hne.1
      · left; have hdet : (Matrix.of ![Y 3 - Y 4, Y 5 - Y 4, Y 2 - Y 5]).det =
            (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
          simp [Matrix.det_fin_three, h30, h31, h32]; ring
        rw [hdet]; exact mul_pos H.hst H.a2
      · left; exact h16
      · left; have hdet : (Matrix.of ![Y 2 - Y 3, Y 0 - Y 3, Y 2 - Y 5]).det =
            (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 2]).det * -1 := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact H.f0
      · left; have hdet : (Matrix.of ![Y 2 - Y 3, Y 1 - Y 3, Y 2 - Y 5]).det =
            (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det * -1 := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact H.f1
      · exact absurd rfl hne.2
      · exact absurd rfl hne.1
      · left; have hdet : (Matrix.of ![Y 2 - Y 3, Y 4 - Y 3, Y 2 - Y 5]).det =
            (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 2]).det * -1 := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact H.f4
      · right; have hdet : (Matrix.of ![Y 2 - Y 3, Y 5 - Y 3, q1]).det =
            (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
          simp [q1, Matrix.det_fin_three]; ring
        rw [hdet]; exact H.d5
      · left; have hdet : (Matrix.of ![Y 2 - Y 3, Y 6 - Y 3, Y 2 - Y 5]).det =
            (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det * -1 := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact H.f6
      · exact absurd rfl hne.2
      · left; have hdet : (Matrix.of ![Y 0 - Y 2, Y 1 - Y 2, Y 2 - Y 5]).det = Y 5 2 := by
          simp [Matrix.det_fin_three, H.hY0, H.hY1, H.hY2]; rfl
        rw [hdet]; exact H.p52
      · exact absurd rfl hne.1
      · left; have hdet : (Matrix.of ![Y 0 - Y 2, Y 3 - Y 2, Y 2 - Y 5]).det =
            s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
          simp [Matrix.det_fin_three, h30, h31, h32]; ring
        rw [hdet]; exact mul_pos H.hs H.a2
      · left; have hdet : (Matrix.of ![Y 0 - Y 2, Y 4 - Y 2, Y 2 - Y 5]).det =
            (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact H.a2
      · right; have hdet : (Matrix.of ![Y 0 - Y 2, Y 5 - Y 2, q1]).det =
            -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
          simp [q1, Matrix.det_fin_three]; ring
        rw [hdet]; exact neg_pos.mpr H.c6
      · left; have hdet : (Matrix.of ![Y 0 - Y 2, Y 6 - Y 2, Y 2 - Y 5]).det =
            -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact neg_pos.mpr H.c6
    · rw [ite_eq_right hne]; left; exact one_pos
  obtain ⟨ε, hε, hstep⟩ := exists_pos_pert7 A B hA_nonneg hAB
  refine ⟨(Y 2 - Y 5) + ε • q1, Y 6 - Y 3, hρ_nonneg, ?_, fun i => (b1_sigma_pos H i).le,
    b1_sigma_pos H⟩
  intro i w h1 h2
  let k : Fin 28 := ⟨i.val * 7 + w.val, by have := i.val_lt; have := w.isLt; omega⟩
  have hik : iOf k = i := by
    dsimp only [iOf, k]; have hw := w.isLt
    have hdiv : (i.val * 7 + w.val) / 7 = i.val := by omega
    rw [hdiv, ZMod.natCast_zmod_val]
  have hwk : wOf k = w := by ext; dsimp only [wOf, k]; have := w.isLt; omega
  have hne : wOf k ≠ cB1 (iOf k) ∧ wOf k ≠ cB1 (iOf k + 1) := by rw [hik, hwk]; exact ⟨h1, h2⟩
  have hpos := hstep k
  dsimp only [A, B] at hpos
  rw [ite_eq_left hne, ite_eq_left hne, hik, hwk] at hpos
  rw [det_add_right7, det_smul37]
  exact hpos

/-- **B1 (`T36` gap `0 ≤ ⟪x 2 - x 5, x 6 - x 3⟫`)** from `C0432|R:E32V6^E20V1+`. -/
theorem b1_gap {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h01 : 0 < (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 5]).det)
    (h06 : 0 < (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 5]).det)
    (h11 : 0 < (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 4,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 4,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 5]).det)
    (h16 : 0 < (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 4,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 4,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 5]).det) :
    IsRupert (univ.image x) ∨ 0 ≤ ⟪x 2 - x 5, x 6 - x 3⟫ := by
  have hE := frameE_det_ne_of_fac F
  have H := facts_of_fac F hs ht hx3
  have hPV := pivValid_cB1 H h01 h06 h11 h16
  rcases rowOr F (k := 4) (by norm_num) cB1 cB1_inj hPV with h | h
  swap
  · exact Or.inl h
  right
  have hsy : ∀ a b, frameGram x 1 0 2 6 a b = frameGram x 1 0 2 6 b a :=
    frameGram_symm x 1 0 2 6
  rw [pairG_pivC_eq _ hsy] at h
  have hmid : ⟪x 2 - x 5, x 6 - x 3⟫ =
      ipG (frameGram x 1 0 2 6) (frameY x 1 0 2 6 2 - frameY x 1 0 2 6 5)
        (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3) := by
    rw [inner_frameGram x 1 0 2 6 hE 2 5 6 3]
    simp only [pairG, outerM, ipG, Fin.sum_univ_three]
    rw [hsy 1 0, hsy 2 0, hsy 2 1]
    ring
  rw [hmid]
  linarith

/-! ### B2 (`C0635|R:E06V1^E63V2+`) -/

theorem b2_sigma_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    ∀ i : ZMod 4,
      0 < (Matrix.of ![Y (cB2 (i + 1)) - Y (cB2 i), Y (cB2 (i + 2)) - Y (cB2 i), Y 2 - Y 3]).det := by
  have hx := H.hx3
  have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
    have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have h31 : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
    have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have h32 : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
    have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  intro i
  rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
    simp only [show cB2 (0 + 1) = 6 by decide, show cB2 (0 + 2) = 3 by decide, show cB2 0 = 0 by decide,
      show cB2 (1 + 1) = 3 by decide, show cB2 (1 + 2) = 5 by decide, show cB2 1 = 6 by decide,
      show cB2 (2 + 1) = 5 by decide, show cB2 (2 + 2) = 0 by decide, show cB2 2 = 3 by decide,
      show cB2 (3 + 1) = 0 by decide, show cB2 (3 + 2) = 6 by decide, show cB2 3 = 5 by decide]
  · have hdet : (Matrix.of ![Y 6 - Y 0, Y 3 - Y 0, Y 2 - Y 3]).det =
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by simp [Matrix.det_fin_three]; ring
    rw [hdet]; exact H.d0
  · have hdet : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, Y 2 - Y 3]).det =
        (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by simp [Matrix.det_fin_three]; ring
    rw [hdet]; exact H.d5
  · have hdet : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 2 - Y 3]).det =
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det := by
      simp [Matrix.det_fin_three, h30, h31, h32]; ring
    rw [hdet]; exact mul_pos H.hs H.a2
  · have hdet : (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 2 - Y 3]).det =
        -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det +
        s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
      simp [Matrix.det_fin_three, h30, h31, h32]; ring
    rw [hdet]; exact add_pos (neg_pos.mpr H.c6) (mul_pos H.hs H.a6)

private lemma pivValid_cB2 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (h21 : 0 < (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, Y 6 - Y 4]).det)
    (h22 : 0 < (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, Y 6 - Y 4]).det)
    (h31 : 0 < (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, Y 6 - Y 4]).det)
    (h32 : 0 < (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, Y 6 - Y 4]).det) :
    ∃ q0 s0 : Fin 3 → ℝ, PivValid Y cB2 (Y 6 - Y 4) (Y 2 - Y 3) q0 s0 := by
  have hx := H.hx3
  have h30 : Y 3 0 = Y 0 0 + s * (Y 4 0 - Y 0 0) + t * (Y 5 0 - Y 0 0) := by
    have := congrFun hx 0; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have h31' : Y 3 1 = Y 0 1 + s * (Y 4 1 - Y 0 1) + t * (Y 5 1 - Y 0 1) := by
    have := congrFun hx 1; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have h32' : Y 3 2 = Y 0 2 + s * (Y 4 2 - Y 0 2) + t * (Y 5 2 - Y 0 2) := by
    have := congrFun hx 2; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this; linarith
  have hρ_nonneg : ∀ i : ZMod 4, ∀ w : Fin 7, w ≠ cB2 i → w ≠ cB2 (i + 1) →
      0 ≤ (Matrix.of ![Y (cB2 (i + 1)) - Y (cB2 i), Y w - Y (cB2 i), Y 6 - Y 4]).det := by
    intro i w h1 h2
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
      simp only [show cB2 (0 + 1) = 6 by decide, show cB2 0 = 0 by decide,
        show cB2 (1 + 1) = 3 by decide, show cB2 1 = 6 by decide,
        show cB2 (2 + 1) = 5 by decide, show cB2 2 = 3 by decide,
        show cB2 (3 + 1) = 0 by decide, show cB2 3 = 5 by decide] at h1 h2 ⊢ <;>
      fin_cases w <;> simp only [Fin.reduceFinMk] at h1 h2 ⊢
    · exact absurd rfl h1
    · have hdet : (Matrix.of ![Y 6 - Y 0, Y 1 - Y 0, Y 6 - Y 4]).det =
          -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact (neg_pos.mpr H.b1).le
    · have hdet : (Matrix.of ![Y 6 - Y 0, Y 2 - Y 0, Y 6 - Y 4]).det =
          -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact (neg_pos.mpr H.b2).le
    · have hdet : (Matrix.of ![Y 6 - Y 0, Y 3 - Y 0, Y 6 - Y 4]).det =
          -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact (neg_pos.mpr H.b3).le
    · have hdet : (Matrix.of ![Y 6 - Y 0, Y 4 - Y 0, Y 6 - Y 4]).det = 0 := by simp [Matrix.det_fin_three]; ring
      rw [hdet]
    · have hdet : (Matrix.of ![Y 6 - Y 0, Y 5 - Y 0, Y 6 - Y 4]).det =
          -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact (neg_pos.mpr H.b5).le
    · exact absurd rfl h2
    · have hdet : (Matrix.of ![Y 3 - Y 6, Y 0 - Y 6, Y 6 - Y 4]).det =
          (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact H.e0.le
    · have hdet : (Matrix.of ![Y 3 - Y 6, Y 1 - Y 6, Y 6 - Y 4]).det =
          (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact H.e1.le
    · have hdet : (Matrix.of ![Y 3 - Y 6, Y 2 - Y 6, Y 6 - Y 4]).det =
          (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact H.e2.le
    · exact absurd rfl h2
    · have hdet : (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, Y 6 - Y 4]).det = 0 := by simp [Matrix.det_fin_three]; ring
      rw [hdet]
    · have hdet : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, Y 6 - Y 4]).det =
          (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 6 - Y 3]).det := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact H.e5.le
    · exact absurd rfl h1
    · have hdet : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 6 - Y 4]).det =
          s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
        simp [Matrix.det_fin_three, h30, h31', h32']; ring
      rw [hdet]; exact (mul_pos H.hs H.a6).le
    · exact h21.le
    · exact h22.le
    · exact absurd rfl h1
    · have hdet : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, Y 6 - Y 4]).det =
          (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
        simp [Matrix.det_fin_three, h30, h31', h32']; ring
      rw [hdet]; exact (mul_pos H.hst H.a6).le
    · exact absurd rfl h2
    · have hdet : (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, Y 6 - Y 4]).det =
          (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 6 - Y 3]).det := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact H.e5.le
    · exact absurd rfl h2
    · exact h31.le
    · exact h32.le
    · have hdet : (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, Y 6 - Y 4]).det =
          s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
        simp [Matrix.det_fin_three, h30, h31', h32']; ring
      rw [hdet]; exact (mul_pos H.hs H.a6).le
    · have hdet : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 6 - Y 4]).det =
          (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact H.a6.le
    · exact absurd rfl h1
    · have hdet : (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 6 - Y 4]).det =
          -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
      rw [hdet]; exact (neg_pos.mpr H.b5).le
  let q1 : Fin 3 → ℝ := Y 5 - Y 4
  let iOf (k : Fin 28) : ZMod 4 := (k.val / 7 : ℕ)
  let wOf (k : Fin 28) : Fin 7 := ⟨k.val % 7, Nat.mod_lt _ (by decide)⟩
  let A (k : Fin 28) : ℝ :=
    if wOf k ≠ cB2 (iOf k) ∧ wOf k ≠ cB2 (iOf k + 1) then
      (Matrix.of ![Y (cB2 (iOf k + 1)) - Y (cB2 (iOf k)), Y (wOf k) - Y (cB2 (iOf k)), Y 6 - Y 4]).det
    else 1
  let B (k : Fin 28) : ℝ :=
    if wOf k ≠ cB2 (iOf k) ∧ wOf k ≠ cB2 (iOf k + 1) then
      (Matrix.of ![Y (cB2 (iOf k + 1)) - Y (cB2 (iOf k)), Y (wOf k) - Y (cB2 (iOf k)), q1]).det
    else 0
  have hA_nonneg : ∀ k : Fin 28, 0 ≤ A k := by
    intro k; dsimp only [A]
    split_ifs with h
    · exact hρ_nonneg (iOf k) (wOf k) h.1 h.2
    · exact zero_le_one
  have hAB : ∀ k : Fin 28, 0 < A k ∨ 0 < B k := by
    intro k; dsimp only [A, B]
    by_cases hne : wOf k ≠ cB2 (iOf k) ∧ wOf k ≠ cB2 (iOf k + 1)
    · rw [ite_eq_left hne, ite_eq_left hne]
      rcases zmod4_cases (iOf k) with hi | hi | hi | hi <;>
        simp only [hi, show cB2 (0 + 1) = 6 by decide, show cB2 0 = 0 by decide,
          show cB2 (1 + 1) = 3 by decide, show cB2 1 = 6 by decide,
          show cB2 (2 + 1) = 5 by decide, show cB2 2 = 3 by decide,
          show cB2 (3 + 1) = 0 by decide, show cB2 3 = 5 by decide] at hne ⊢ <;>
        revert hne <;> generalize wOf k = w <;> intro hne <;> fin_cases w <;>
          simp only [Fin.reduceFinMk] at hne ⊢
      · exact absurd rfl hne.1
      · left; have hdet : (Matrix.of ![Y 6 - Y 0, Y 1 - Y 0, Y 6 - Y 4]).det =
            -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact neg_pos.mpr H.b1
      · left; have hdet : (Matrix.of ![Y 6 - Y 0, Y 2 - Y 0, Y 6 - Y 4]).det =
            -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact neg_pos.mpr H.b2
      · left; have hdet : (Matrix.of ![Y 6 - Y 0, Y 3 - Y 0, Y 6 - Y 4]).det =
            -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact neg_pos.mpr H.b3
      · right; have hdet : (Matrix.of ![Y 6 - Y 0, Y 4 - Y 0, q1]).det =
            (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by simp [q1, Matrix.det_fin_three]; ring
        rw [hdet]; exact H.a6
      · left; have hdet : (Matrix.of ![Y 6 - Y 0, Y 5 - Y 0, Y 6 - Y 4]).det =
            -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact neg_pos.mpr H.b5
      · exact absurd rfl hne.2
      · left; have hdet : (Matrix.of ![Y 3 - Y 6, Y 0 - Y 6, Y 6 - Y 4]).det =
            (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact H.e0
      · left; have hdet : (Matrix.of ![Y 3 - Y 6, Y 1 - Y 6, Y 6 - Y 4]).det =
            (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact H.e1
      · left; have hdet : (Matrix.of ![Y 3 - Y 6, Y 2 - Y 6, Y 6 - Y 4]).det =
            (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact H.e2
      · exact absurd rfl hne.2
      · right; have hdet : (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, q1]).det =
            (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
          simp [q1, Matrix.det_fin_three, h30, h31', h32']; ring
        rw [hdet]; exact mul_pos H.hst H.a6
      · left; have hdet : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, Y 6 - Y 4]).det =
            (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 6 - Y 3]).det := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact H.e5
      · exact absurd rfl hne.1
      · left; have hdet : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 6 - Y 4]).det =
            s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
          simp [Matrix.det_fin_three, h30, h31', h32']; ring
        rw [hdet]; exact mul_pos H.hs H.a6
      · left; exact h21
      · left; exact h22
      · exact absurd rfl hne.1
      · left; have hdet : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, Y 6 - Y 4]).det =
            (s + t - 1) * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
          simp [Matrix.det_fin_three, h30, h31', h32']; ring
        rw [hdet]; exact mul_pos H.hst H.a6
      · exact absurd rfl hne.2
      · left; have hdet : (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, Y 6 - Y 4]).det =
            (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 6 - Y 3]).det := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact H.e5
      · exact absurd rfl hne.2
      · left; exact h31
      · left; exact h32
      · left; have hdet : (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, Y 6 - Y 4]).det =
            s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by
          simp [Matrix.det_fin_three, h30, h31', h32']; ring
        rw [hdet]; exact mul_pos H.hs H.a6
      · left; have hdet : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 6 - Y 4]).det =
            (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact H.a6
      · exact absurd rfl hne.1
      · left; have hdet : (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, Y 6 - Y 4]).det =
            -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det := by simp [Matrix.det_fin_three]; ring
        rw [hdet]; exact neg_pos.mpr H.b5
    · rw [ite_eq_right hne]; left; exact one_pos
  obtain ⟨ε, hε, hstep⟩ := exists_pos_pert7 A B hA_nonneg hAB
  refine ⟨(Y 6 - Y 4) + ε • q1, Y 2 - Y 3, hρ_nonneg, ?_, fun i => (b2_sigma_pos H i).le,
    b2_sigma_pos H⟩
  intro i w h1 h2
  let k : Fin 28 := ⟨i.val * 7 + w.val, by have := i.val_lt; have := w.isLt; omega⟩
  have hik : iOf k = i := by
    dsimp only [iOf, k]; have hw := w.isLt
    have hdiv : (i.val * 7 + w.val) / 7 = i.val := by omega
    rw [hdiv, ZMod.natCast_zmod_val]
  have hwk : wOf k = w := by ext; dsimp only [wOf, k]; have := w.isLt; omega
  have hne : wOf k ≠ cB2 (iOf k) ∧ wOf k ≠ cB2 (iOf k + 1) := by rw [hik, hwk]; exact ⟨h1, h2⟩
  have hpos := hstep k
  dsimp only [A, B] at hpos
  rw [ite_eq_left hne, ite_eq_left hne, hik, hwk] at hpos
  rw [det_add_right7, det_smul37]
  exact hpos

/-- **B2 (`T32` gap `0 ≤ ⟪x 6 - x 4, x 2 - x 3⟫`)** from `C0635|R:E06V1^E63V2+`. -/
theorem b2_gap {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h21 : 0 < (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 3,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 3,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 4]).det)
    (h22 : 0 < (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 3,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 3,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 4]).det)
    (h31 : 0 < (Matrix.of ![frameY x 1 0 2 6 0 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 1 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 4]).det)
    (h32 : 0 < (Matrix.of ![frameY x 1 0 2 6 0 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 5,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 4]).det) :
    IsRupert (univ.image x) ∨ 0 ≤ ⟪x 6 - x 4, x 2 - x 3⟫ := by
  have hE := frameE_det_ne_of_fac F
  have H := facts_of_fac F hs ht hx3
  have hPV := pivValid_cB2 H h21 h22 h31 h32
  rcases rowOr F (k := 4) (by norm_num) cB2 cB2_inj hPV with h | h
  swap
  · exact Or.inl h
  right
  have hsy : ∀ a b, frameGram x 1 0 2 6 a b = frameGram x 1 0 2 6 b a :=
    frameGram_symm x 1 0 2 6
  rw [pairG_pivC_eq _ hsy] at h
  have hmid : ⟪x 6 - x 4, x 2 - x 3⟫ =
      ipG (frameGram x 1 0 2 6) (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 4)
        (frameY x 1 0 2 6 2 - frameY x 1 0 2 6 3) := by
    rw [inner_frameGram x 1 0 2 6 hE 6 4 2 3]
    simp only [pairG, outerM, ipG, Fin.sum_univ_three]
    rw [hsy 1 0, hsy 2 0, hsy 2 1]
    ring
  rw [hmid]
  linarith

end Minimality.T24.ResidueRows

#print axioms Minimality.T24.ResidueRows.b1_sigma_pos
#print axioms Minimality.T24.ResidueRows.b1_gap
#print axioms Minimality.T24.ResidueRows.b2_sigma_pos
#print axioms Minimality.T24.ResidueRows.b2_gap
