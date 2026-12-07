/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TailCollarA0

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option linter.constructorNameAsVariable false

namespace Minimality.T24.TailCollarA0

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TieFighter Minimality.T24.TieFighterLex Minimality.LexCell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.TailEmpty
  Minimality.T24.TailS319 Minimality.T24.TailS410 Minimality.T24.TailS0S60
  Minimality.T24.TailCoverTH Minimality.T24.TailCoverTH2 Minimality.T24.TailTies
  Minimality.T24.TailFinal


private theorem facts_A0D {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) :
    let Y := frameY x 1 0 2 6
    1 < Y 3 1 ∧ 0 < Y 3 2 ∧ 0 < Y 3 0 ∧
    0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det ∧
    0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det ∧
    0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  refine ⟨?_, coord_pos_0 F 3 (Or.inl rfl), coord_pos_2 F 3 (Or.inl rfl),
    d0345_pos F 2 (Or.inr (Or.inl rfl)), d236_pos F 0 (Or.inl rfl),
    d236_pos F 4 (Or.inr (Or.inr (Or.inl rfl)))⟩
  have := b3_gt_one F hC hg1
  have heq := frameY_eq_obl hE 3
  have hc := congrArg (fun v => v 1) heq
  simpa [Y] using hc.symm ▸ this

/-- `hK` as a theorem: needs only `F, hC, ht, hx3, hg1`. -/
theorem hK_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) :
    let Y := frameY x 1 0 2 6
    0 < (Y 3 2 - Y 4 2) + t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k; have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
  obtain ⟨hb3, hc3, -, hd2, hD0, -⟩ := facts_A0D F hC hg1
  have hg1d := g1_det_nonneg F hg1
  have hg1' : 0 ≤ (Y 3 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2) := by
    have hg1d' : 0 ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det := hg1d
    rw [Y0, Y2, Y6] at hg1d'
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hg1d'
    linarith
  have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
      ((Y 3 2 - Y 4 2) + t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det) =
      Y 3 2 * ((Y 3 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2)) +
      (Y 3 1 - 1) * (t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) +
      Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y1, Y2, Y6]
    ring
  have hrhs : 0 < Y 3 2 * ((Y 3 1 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 4 1 * (Y 3 0 + Y 3 2)) +
      (Y 3 1 - 1) * (t * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det) +
      Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := by
    have h1 := mul_nonneg hc3.le hg1'
    have h2 := mul_nonneg (sub_pos.2 hb3).le (mul_pos ht hd2).le
    have h3 := mul_pos hc3 hD0
    linarith
  rw [← hid] at hrhs
  exact pos_of_mul_pos_right hrhs hD0.le

/-- `hLa` as a theorem: needs only `F, hC, ht, hx3, hg1, hPhiA`. -/
theorem hLa_of_TH {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) :
    let Y := frameY x 1 0 2 6
    0 < t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - Y 4 2) := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have Y0 : Y 0 = ![1, 0, 0] := frameY_0 hE
  have Y1 : Y 1 = ![0, 0, 0] := frameY_1
  have Y2 : Y 2 = ![0, 1, 0] := frameY_2 hE
  have Y6 : Y 6 = ![0, 0, 1] := frameY_6 hE
  have hy3 := frameY_hx3 hx3
  have h3c : ∀ k : Fin 3, Y 3 k = Y 0 k + s * (Y 4 k - Y 0 k) + t * (Y 5 k - Y 0 k) := by
    intro k; have hk := congrArg (fun v => v k) hy3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
  obtain ⟨hb3, hc3, ha3, -, hD0, hD4⟩ := facts_A0D F hC hg1
  have hid : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det *
      (t * PhiA Y + (Y 3 1 + Y 3 2 - 1) * (Y 3 2 - Y 4 2)) =
      (Y 3 1 + Y 3 2 - 1) * Y 3 2 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det +
      Y 3 0 * (t * PhiA Y) := by
    dsimp only [PhiA]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, h3c, Y0, Y1, Y2, Y6]
    ring
  have hS : 0 < Y 3 1 + Y 3 2 - 1 := by linarith
  have hrhs : 0 < (Y 3 1 + Y 3 2 - 1) * Y 3 2 *
      (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det + Y 3 0 * (t * PhiA Y) := by
    have h1 := mul_pos (mul_pos hS hc3) hD4
    have h2 := mul_nonneg ha3.le (mul_nonneg ht.le hPhiA)
    linarith
  rw [← hid] at hrhs
  exact pos_of_mul_pos_right hrhs hD0.le

/-- `s0Open_of_TH'` without `hK`, `hLa`. -/
theorem s0Open_collar {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6)) :
    let Y := frameY x 1 0 2 6
    S0Open Y (q0_3_TH Y) (s0_3_TH Y) (q0_412_TH Y) (s0_412_TH Y s) :=
  s0Open_of_TH' F hC hs ht hx3 hg1 hg3 hg5 hPhiA hPhiB (hK_of_TH F hC ht hx3 hg1)
    (hLa_of_TH F hC ht hx3 hg1 hPhiA)

/-- `pivValid_A0_of_TH'` without `hK`, `hLa`. -/
theorem pivValid_A0_collar {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6)) :
    PivValid (frameY x 1 0 2 6) c3 (rho3 (frameY x 1 0 2 6)) (sigA0 (frameY x 1 0 2 6))
      (q0_3_TH (frameY x 1 0 2 6)) (s0_A0_TH (frameY x 1 0 2 6)) :=
  pivValid_A0_of_TH' F hC hs ht hx3 hg1 hg3 hg5 hPhiA hPhiB (hK_of_TH F hC ht hx3 hg1)
    (hLa_of_TH F hC ht hx3 hg1 hPhiA)

/-- `tailA0_core'` with `hK` and `hLa` discharged. -/
theorem tailA0_core_collar {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) ≤ F.f 4 (x 2)) (hg3 : F.f 6 (x 6) ≤ F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) ≤ F.f 2 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) (hPhiB : 0 ≤ PhiB (frameY x 1 0 2 6))
    (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hb0 : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 0 0) ≤ 0) :
    IsRupert (univ.image x) :=
  tailA0_core' F hC hs ht hx3 hg1 hg3 hg5 hPhiA hPhiB (hK_of_TH F hC ht hx3 hg1)
    (hLa_of_TH F hC ht hx3 hg1 hPhiA) hE hGo hb0

end Minimality.T24.TailCollarA0
