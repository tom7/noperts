/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.TailCornerAP
public import Minimality.OffBandT2Cert

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace Minimality.TailCornerAP2

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell Minimality.Q4Conic
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailWire Minimality.T24.TailCerts
  Minimality.TailK2Wire Minimality.TailFlipFacet Minimality.TailLam2Split Minimality.TailR0Wedge
  Minimality.TailR0Cells Minimality.T24.Corner Minimality.TailCornerAP

/-! ### 1. Basic `a = p`, `c = r`, `b < q`, `0 < p + r - 1`, `0 < hAW`, `s < 1` facts -/

theorem b_lt_q {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2) :
    Yf x 4 1 < Yf x 3 1 := by
  have hd4 : 0 < (Matrix.of ![Yf x 3 - Yf x 2, Yf x 6 - Yf x 2, Yf x 4 - Yf x 2]).det :=
    C.facts.d4
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, C.facts.hY2, C.facts.hY6,
    hap, hcr] at hd4
  have hmul : 0 < Yf x 3 0 * (Yf x 3 1 - Yf x 4 1) := by linarith
  have hpos : 0 < Yf x 3 1 - Yf x 4 1 := (mul_pos_iff_of_pos_left C.facts.p30).mp hmul
  linarith

theorem pr1_pos {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2) :
    0 < Yf x 3 0 + Yf x 3 2 - 1 := by
  have hA4 : 1 < Yf x 4 0 + Yf x 4 2 := C.hA4
  rw [hap, hcr] at hA4
  linarith [C.facts.p41]

theorem hL2_ineq_of_hE {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2) :
    0 < (Yf x 3 0 + Yf x 3 2 - 1) * (Yf x 3 1 - 1) - Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) := by
  have hE := frameE_det_ne_of_fac F
  have h3 : x 3 - x 1 = emb (frameE x 1 0 2 6) (Yf x 3) := by
    rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 3
  have ev4 := fac_eval_Yf F 4 4
  rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide),
    hap, hcr] at ev4
  have ev3 := fac_eval_Yf F 4 3
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev3
  have h23 : ⟪F.N 4, x 2 - x 3⟫ =
      (1 - Yf x 3 1) * (F.f 4 (x 2) - F.f 4 (x 1)) +
        (Yf x 3 0 + Yf x 3 2) * F.f 4 (x 1) := by
    rw [F.inner_sub]; linarith
  have hmul : Yf x 4 1 * ⟪F.N 4, x 2 - x 3⟫ =
      (Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 3 0 + Yf x 3 2 - 1) * (Yf x 3 1 - 1)) *
        F.f 4 (x 1) := by
    rw [h23]; linear_combination -(1 - Yf x 3 1) * ev4
  have hpos : 0 < Yf x 4 1 * ⟪F.N 4, x 2 - x 3⟫ := mul_pos C.facts.p41 C.hE
  rw [hmul] at hpos
  have h41 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  nlinarith

theorem hAW_pos {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2)
    (_hL2 : 0 ≤ Lam2 x) :
    0 < (Yf x 3 1 + Yf x 3 2 - 1) * (Yf x 3 0 + Yf x 3 2 - 1) - Yf x 4 1 * Yf x 3 0 := by
  have hg := hL2_ineq_of_hE C hap hcr
  have hpr : 0 < Yf x 3 0 + Yf x 3 2 - 1 := pr1_pos C hap hcr
  have hr : 0 < Yf x 3 2 := C.facts.p32
  have hb : 0 < Yf x 4 1 := C.facts.p41
  nlinarith [mul_pos hr hpr, mul_pos hb hr]

theorem x3_sub_x4_eq {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (_C : TailCtx x F s t) (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2) :
    x 3 - x 4 = (Yf x 3 1 - Yf x 4 1) • (x 2 - x 1) := by
  have hE := frameE_det_ne_of_fac F
  have h3 : x 3 - x 1 = emb (frameE x 1 0 2 6) (Yf x 3) := by
    rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 3
  have h4 : x 4 - x 1 = emb (frameE x 1 0 2 6) (Yf x 4) := by
    rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 4
  have hsub : x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) := by abel
  rw [hsub, h3, h4, emb_frameE_eq, emb_frameE_eq]
  ext k
  simp [hap, hcr, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### 2. `c0264` at `r2 = x 2 - x 1` (`r2_Y = ![0, 1, 0]`) -/

noncomputable def r2_Y : Fin 3 → ℝ := ![0, 1, 0]

noncomputable def r2 (x : Fin 7 → ℝ³) : ℝ³ := x 2 - x 1

theorem r2_eq_emb {x : Fin 7 → ℝ³} (_hE : (frameE x 1 0 2 6).det ≠ 0) :
    r2 x = emb (frameE x 1 0 2 6) r2_Y := by
  rw [r2, emb_frameE_eq]
  ext k
  simp [r2_Y, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem r2_cellLe_I2 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2) :
    CellLe F U_I2 Dn_I2 (r2 x) := by
  have hqb : 0 < Yf x 3 1 - Yf x 4 1 := sub_pos.mpr (b_lt_q C hap hcr)
  have h34 := x3_sub_x4_eq C hap hcr
  have h0 : ⟪F.N 0, r2 x⟫ = 0 := by
    rw [r2, F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_self]
  have h5 : ⟪F.N 5, r2 x⟫ = 0 := by
    rw [r2, F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self]
  have h3 : ⟪F.N 3, r2 x⟫ = 0 := by
    have hmul : (Yf x 3 1 - Yf x 4 1) * ⟪F.N 3, r2 x⟫ = 0 := by
      rw [← inner_smul_right, r2, ← h34, F.inner_sub, F.zero 3 3 (by decide),
        F.zero 3 4 (by decide), sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hqb.ne'
  have h8 : ⟪F.N 8, r2 x⟫ = 0 := by
    have hmul : (Yf x 3 1 - Yf x 4 1) * ⟪F.N 8, r2 x⟫ = 0 := by
      rw [← inner_smul_right, r2, ← h34, F.inner_sub, F.zero 8 3 (by decide),
        F.zero 8 4 (by decide), sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hqb.ne'
  have h2 : 0 ≤ ⟪F.N 2, r2 x⟫ := by
    rw [r2, F.inner_sub, F.zero 2 2 (by decide), zero_sub]
    exact (neg_pos.mpr (F.neg 2 1 (by decide))).le
  have h7 : 0 ≤ ⟪F.N 7, r2 x⟫ := by
    rw [r2, F.inner_sub, F.zero 7 2 (by decide), zero_sub]
    exact (neg_pos.mpr (F.neg 7 1 (by decide))).le
  have h4 : ⟪F.N 4, r2 x⟫ ≤ 0 := by
    have hpr : 0 < Yf x 3 0 + Yf x 3 2 - 1 := pr1_pos C hap hcr
    have ev4 := fac_eval_Yf F 4 4
    rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide),
      hap, hcr] at ev4
    have hmul : Yf x 4 1 * ⟪F.N 4, r2 x⟫ = (Yf x 3 0 + Yf x 3 2 - 1) * F.f 4 (x 1) := by
      rw [r2, F.inner_sub]; linarith
    have hneg : Yf x 4 1 * ⟪F.N 4, r2 x⟫ < 0 := by
      rw [hmul]; exact mul_neg_of_pos_of_neg hpr (F.neg 4 1 (by decide))
    nlinarith [C.facts.p41]
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · simp only [U_I2, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> linarith
  · simp only [Dn_I2, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> linarith

theorem tailCornerAP2_c0264_r2 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1)
    (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2)
    (hnot : ¬ IsRupert (univ.image x)) :
    (∀ p ∈ diagPairs, ((Gm x) *ᵥ r2_Y) ⬝ᵥ (Yf x (cI2 p.1) - Yf x (cI2 p.2)) ≤ 0) ∧
      0 ≤ (Yf x 3 0 + Yf x 3 2 - 1) * Gm x 0 1 + Yf x 4 1 * Gm x 1 1 := by
  have hE := frameE_det_ne_of_fac F
  have hcell := r2_cellLe_I2 C hap hcr
  obtain ⟨a, ha⟩ := rA_tilt_cellAt_I2 C hr1
  have hdich := q4_diag_dichotomy_of_not_rupert F inj_cI2 cyc_I2
    ha hcell hcell hnot
  have hrew : ∀ p : Fin 4 × Fin 4,
      ⟪x (cI2 p.1) - x (cI2 p.2), r2 x⟫ =
        ((Gm x) *ᵥ r2_Y) ⬝ᵥ (Yf x (cI2 p.1) - Yf x (cI2 p.2)) := by
    intro p
    rw [r2_eq_emb hE, inner_emb_sub C.facts hE]
  have hneg02 : ((Gm x) *ᵥ r2_Y) ⬝ᵥ (Yf x (cI2 0) - Yf x (cI2 1)) < 0 := by
    have h01 : Gm x 0 1 ≤ 0 := by simpa [Gm] using C.hGo 0 1 (by decide)
    have h11 : 0 < Gm x 1 1 := by
      have := Gm_pd hE ![0, 1, 0] (fun h => by have := congrFun h 1; simp at this)
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    have h10 : Gm x 1 0 = Gm x 0 1 := by simpa using (congr_fun (congr_fun (Gm_symm x) 1) 0).symm
    simp only [cI2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Pi.sub_apply,
      C.facts.hY0, C.facts.hY2, r2_Y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [h10]
    linarith
  have hle : ∀ p ∈ diagPairs,
      ((Gm x) *ᵥ r2_Y) ⬝ᵥ (Yf x (cI2 p.1) - Yf x (cI2 p.2)) ≤ 0 := by
    rcases hdich with hpos | hneg
    · exfalso
      have hp : 0 ≤ ⟪x (cI2 0) - x (cI2 1), r2 x⟫ := hpos (0, 1) (by decide)
      have hrew01 : ⟪x (cI2 0) - x (cI2 1), r2 x⟫ =
          ((Gm x) *ᵥ r2_Y) ⬝ᵥ (Yf x (cI2 0) - Yf x (cI2 1)) := by
        rw [r2_eq_emb hE, inner_emb_sub C.facts hE]
      linarith
    · intro p hp
      rw [← hrew p]
      exact hneg p hp
  refine ⟨hle, ?_⟩
  have h04 := hle (0, 3) (by decide)
  have h64 := hle (2, 3) (by decide)
  have h10 : Gm x 1 0 = Gm x 0 1 := by simpa using (congr_fun (congr_fun (Gm_symm x) 1) 0).symm
  have h12 : Gm x 1 2 = Gm x 2 1 := by simpa using (congr_fun (congr_fun (Gm_symm x) 1) 2).symm
  simp only [cI2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
    Pi.sub_apply, C.facts.hY0, C.facts.hY6, hap, hcr,
    r2_Y, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h04 h64
  rw [h10] at h04 h64
  have hr0 : 0 ≤ 1 - Yf x 3 2 := (sub_pos.mpr hr1).le
  have hr1' : 0 ≤ Yf x 3 2 := C.facts.p32.le
  nlinarith

/-! ### 3. `c0536` at `-v47` (valid for ALL `0 ≤ LamD`, including `LamD = 0`) -/

noncomputable def v47_Y (x : Fin 7 → ℝ³) : Fin 3 → ℝ :=
  ![Yf x 3 0 * (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1),
    Yf x 4 1 * (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1),
    (Yf x 3 1 + Yf x 3 2 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 4 1 * Yf x 3 0]

noncomputable def v47 (x : Fin 7 → ℝ³) : ℝ³ :=
  emb (frameE x 1 0 2 6) (v47_Y x)

theorem v47_eq_combo {x : Fin 7 → ℝ³} (_hE : (frameE x 1 0 2 6).det ≠ 0) :
    v47 x = (Yf x 4 0 + Yf x 4 2 - 1) • wBv x +
      Yf x 4 1 • (Yf x 3 0 • (x 0 - x 1) +
        (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) • (x 2 - x 1) -
        Yf x 3 0 • (x 6 - x 1)) := by
  rw [v47, wBv, emb_frameE_eq, emb_frameE_eq]
  ext k
  simp [v47_Y, wBv_Y, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem v47_cellLe_I1 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hL : 0 ≤ LamD (Yf x))
    (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2) (hL2 : 0 ≤ Lam2 x) :
    CellLe F U_I1 Dn_I1 (-v47 x) ∧
      0 < ⟪F.N 1, -v47 x⟫ ∧ 0 < ⟪F.N 2, -v47 x⟫ ∧ 0 ≤ ⟪F.N 6, -v47 x⟫ ∧
      ⟪F.N 7, -v47 x⟫ = 0 ∧ ⟪F.N 4, -v47 x⟫ = 0 ∧ ⟪F.N 8, -v47 x⟫ < 0 ∧
      ⟪F.N 3, -v47 x⟫ < 0 := by
  have hE := frameE_det_ne_of_fac F
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [C.hq1, C.facts.p32]
  have hpr : 0 < Yf x 3 0 + Yf x 3 2 - 1 := pr1_pos C hap hcr
  have hhAW : 0 < (Yf x 3 1 + Yf x 3 2 - 1) * (Yf x 3 0 + Yf x 3 2 - 1) -
      Yf x 4 1 * Yf x 3 0 := hAW_pos C hap hcr hL2
  have hb : 0 < Yf x 4 1 := C.facts.p41
  have hp : 0 < Yf x 3 0 := C.facts.p30
  have hWsum : 0 < Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1 := by
    linarith [C.facts.p30, C.facts.p32, C.hq1]
  have hv1 : ⟪F.N 1, -v47 x⟫ = Yf x 4 1 * (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) *
      (-F.f 1 (x 2)) := by
    rw [inner_neg_right, v47, emb_frameE_eq, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right,
      F.inner_sub, F.inner_sub, F.inner_sub,
      F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    simp [v47_Y]
  have h1 : 0 < ⟪F.N 1, -v47 x⟫ := by
    rw [hv1]
    exact mul_pos (mul_pos hb hWsum) (neg_pos.mpr (F.neg 1 2 (by decide)))
  have hv7 : ⟪F.N 7, -v47 x⟫ = 0 := by
    have ev3 := fac_eval_Yf F 7 3
    rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev3
    rw [inner_neg_right, v47, emb_frameE_eq, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right,
      F.inner_sub, F.inner_sub, F.inner_sub,
      F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    simp only [v47_Y, hap, hcr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (Yf x 3 0 + Yf x 4 1 + Yf x 3 2 - 1) * ev3
  have hv4 : ⟪F.N 4, -v47 x⟫ = 0 := by
    have ev4 := fac_eval_Yf F 4 4
    rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide),
      hap, hcr] at ev4
    rw [inner_neg_right, v47, emb_frameE_eq, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right,
      F.inner_sub, F.inner_sub, F.inner_sub,
      F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
    simp only [v47_Y, hap, hcr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) * ev4
  have hwBv := wBv_cellLe_I1 C hr1 hL
  have hL2_ineq : 0 ≤ (Yf x 3 0 + Yf x 3 2 - 1) * (Yf x 3 1 - 1) -
      Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) := (hL2_ineq_of_hE C hap hcr).le
  have h2 : 0 < ⟪F.N 2, -v47 x⟫ := by
    have ev3 := fac_eval_Yf F 2 3
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev3
    have e2 : ⟪F.N 2, -v47 x⟫ =
        (Yf x 3 0 + Yf x 4 1 + Yf x 3 2 - 1) * (-F.f 2 (x 3)) +
          ((Yf x 3 0 + Yf x 3 2 - 1) * (Yf x 3 1 - 1) - Yf x 4 1 * (Yf x 3 0 + Yf x 3 2)) *
            (-F.f 2 (x 6)) := by
      rw [inner_neg_right, v47, emb_frameE_eq, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right,
        F.inner_sub, F.inner_sub, F.inner_sub,
        F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
      simp only [v47_Y, hap, hcr, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (Yf x 3 0 + Yf x 4 1 + Yf x 3 2 - 1) * ev3
    rw [e2]
    have hpbr : 0 < Yf x 3 0 + Yf x 4 1 + Yf x 3 2 - 1 := by linarith
    nlinarith [mul_pos hpbr (neg_pos.mpr (F.neg 2 3 (by decide))),
      mul_nonneg hL2_ineq (neg_pos.mpr (F.neg 2 6 (by decide))).le]
  have hv6 : ⟪F.N 6, -v47 x⟫ =
      ((Yf x 3 0 + Yf x 3 2 - 1) * (Yf x 3 1 - 1) - Yf x 4 1 * (Yf x 3 0 + Yf x 3 2)) *
        (-F.f 6 (x 6)) := by
    have ev3 := fac_eval_Yf F 6 3
    rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at ev3
    rw [inner_neg_right, v47, emb_frameE_eq, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right,
      F.inner_sub, F.inner_sub, F.inner_sub,
      F.zero 6 2 (by decide)]
    simp only [v47_Y, hap, hcr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (Yf x 3 0 + Yf x 4 1 + Yf x 3 2 - 1) * ev3
  have h6 : 0 ≤ ⟪F.N 6, -v47 x⟫ := by
    rw [hv6]
    exact mul_nonneg hL2_ineq (neg_pos.mpr (F.neg 6 6 (by decide))).le
  have hv8 : ⟪F.N 8, -v47 x⟫ =
      (Yf x 3 1 - Yf x 4 1) * (Yf x 3 0 + Yf x 3 2 - 1) * F.f 8 (x 1) := by
    have ev3 := fac_eval_Yf F 8 3
    rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at ev3
    have h82 : F.f 8 (x 2) - F.f 8 (x 1) = 0 := by
      have h34 := x3_sub_x4_eq C hap hcr
      have hqb : 0 < Yf x 3 1 - Yf x 4 1 := sub_pos.mpr (b_lt_q C hap hcr)
      have hmul : (Yf x 3 1 - Yf x 4 1) * (F.f 8 (x 2) - F.f 8 (x 1)) = 0 := by
        rw [← F.inner_sub, ← inner_smul_right, ← h34, F.inner_sub,
          F.zero 8 3 (by decide), F.zero 8 4 (by decide), sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left hqb.ne'
    rw [h82, mul_zero, add_zero] at ev3
    rw [inner_neg_right, v47, emb_frameE_eq, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right,
      F.inner_sub, F.inner_sub, F.inner_sub, h82, F.zero 8 6 (by decide)]
    simp only [v47_Y, hap, hcr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    linear_combination ((Yf x 3 0 + Yf x 4 1 + Yf x 3 2 - 1)) * ev3
  have h8 : ⟪F.N 8, -v47 x⟫ < 0 := by
    rw [hv8]
    have hqb : 0 < Yf x 3 1 - Yf x 4 1 := sub_pos.mpr (b_lt_q C hap hcr)
    have h81 : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
    exact mul_neg_of_pos_of_neg (mul_pos hqb hpr) h81
  have h3 : ⟪F.N 3, -v47 x⟫ < 0 := by
    have h32 : F.f 3 (x 2) - F.f 3 (x 1) = 0 := by
      have h34 := x3_sub_x4_eq C hap hcr
      have hqb : 0 < Yf x 3 1 - Yf x 4 1 := sub_pos.mpr (b_lt_q C hap hcr)
      have hmul : (Yf x 3 1 - Yf x 4 1) * (F.f 3 (x 2) - F.f 3 (x 1)) = 0 := by
        rw [← F.inner_sub, ← inner_smul_right, ← h34, F.inner_sub,
          F.zero 3 3 (by decide), F.zero 3 4 (by decide), sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left hqb.ne'
    have ev3 := fac_eval_Yf F 3 3
    rw [F.zero 3 3 (by decide), F.zero 3 0 (by decide), h32, mul_zero, add_zero] at ev3
    have h3w_le : ⟪F.N 3, -wBv x⟫ ≤ 0 := hwBv.1.2 3 (by decide)
    have h3w_eq : Yf x 3 2 * ⟪F.N 3, -wBv x⟫ =
        (Yf x 3 1 * (1 - Yf x 3 0) + (Yf x 3 0 + Yf x 3 2 - 1)) * F.f 3 (x 1) := by
      rw [inner_neg_right, wBv, emb_frameE_eq, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right,
        F.inner_sub, F.inner_sub, F.inner_sub, F.zero 3 0 (by decide), h32]
      simp only [wBv_Y, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      linear_combination ((Yf x 3 1 + Yf x 3 2 - 1)) * ev3
    have h31 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
    have hq_nonneg : 0 ≤ Yf x 3 1 * (1 - Yf x 3 0) + (Yf x 3 0 + Yf x 3 2 - 1) := by
      have hm : (Yf x 3 1 * (1 - Yf x 3 0) + (Yf x 3 0 + Yf x 3 2 - 1)) * F.f 3 (x 1) ≤ 0 := by
        rw [← h3w_eq]
        exact mul_nonpos_of_nonneg_of_nonpos C.facts.p32.le h3w_le
      nlinarith
    have hv3_eq : Yf x 3 2 * ⟪F.N 3, -v47 x⟫ =
        (Yf x 3 0 + Yf x 3 2 - 1) *
          (Yf x 4 1 * Yf x 3 0 + Yf x 3 1 * (1 - Yf x 3 0) + (Yf x 3 0 + Yf x 3 2 - 1)) *
          F.f 3 (x 1) := by
      rw [inner_neg_right, v47, emb_frameE_eq, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right,
        F.inner_sub, F.inner_sub, F.inner_sub, F.zero 3 0 (by decide), h32]
      simp only [v47_Y, hap, hcr, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      linear_combination ((Yf x 3 1 + Yf x 3 2 - 1) * (Yf x 3 0 + Yf x 3 2 - 1) -
        Yf x 4 1 * Yf x 3 0) * ev3
    have hpos_coeff : 0 < (Yf x 3 0 + Yf x 3 2 - 1) *
        (Yf x 4 1 * Yf x 3 0 + Yf x 3 1 * (1 - Yf x 3 0) + (Yf x 3 0 + Yf x 3 2 - 1)) := by
      refine mul_pos hpr ?_
      have hbp : 0 < Yf x 4 1 * Yf x 3 0 := mul_pos hb hp
      linarith
    have hprod_neg : Yf x 3 2 * ⟪F.N 3, -v47 x⟫ < 0 := by
      rw [hv3_eq]; exact mul_neg_of_pos_of_neg hpos_coeff h31
    nlinarith [C.facts.p32]
  refine ⟨⟨fun u hu => ?_, fun u hu => ?_⟩, h1, h2, h6, hv7, hv4, h8, h3⟩
  · simp only [U_I1, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> linarith
  · simp only [Dn_I1, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> linarith

/-- Nonemptiness of `c0536` for ALL `0 ≤ LamD` (including `LamD = 0`) by tilting `-v47 x`
along `x 2 - x 1`. -/
theorem v47_tilt_cellAt_I1 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hL : 0 ≤ LamD (Yf x))
    (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2) (hL2 : 0 ≤ Lam2 x) :
    ∃ a : ℝ³, CellAt F U_I1 Dn_I1 a := by
  obtain ⟨_, h1, h2, h6, h7, h4, h8, h3⟩ := v47_cellLe_I1 C hr1 hL hap hcr hL2
  set d := x 2 - x 1
  have hd6 : 0 < ⟪F.N 6, d⟫ := by
    rw [F.inner_sub 6 2 1, F.zero 6 2 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 6 1 (by decide))
  have hd7 : 0 < ⟪F.N 7, d⟫ := by
    rw [F.inner_sub 7 2 1, F.zero 7 2 (by decide), zero_sub]
    exact neg_pos.mpr (F.neg 7 1 (by decide))
  have hd4 : ⟪F.N 4, d⟫ < 0 := by
    have hpr : 0 < Yf x 3 0 + Yf x 3 2 - 1 := pr1_pos C hap hcr
    have ev4 := fac_eval_Yf F 4 4
    rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide),
      hap, hcr] at ev4
    have hmul : Yf x 4 1 * ⟪F.N 4, d⟫ = (Yf x 3 0 + Yf x 3 2 - 1) * F.f 4 (x 1) := by
      rw [F.inner_sub]; linarith
    have hneg : Yf x 4 1 * ⟪F.N 4, d⟫ < 0 := by
      rw [hmul]; exact mul_neg_of_pos_of_neg hpr (F.neg 4 1 (by decide))
    nlinarith [C.facts.p41]
  have hex : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ⟪F.N 1, -v47 x + ε • d⟫ ∧ 0 < ⟪F.N 2, -v47 x + ε • d⟫ ∧
      0 < ⟪F.N 6, -v47 x + ε • d⟫ ∧ 0 < ⟪F.N 7, -v47 x + ε • d⟫ ∧
      ⟪F.N 3, -v47 x + ε • d⟫ < 0 ∧ ⟪F.N 4, -v47 x + ε • d⟫ < 0 ∧
      ⟪F.N 8, -v47 x + ε • d⟫ < 0 := by
    have efun : ∀ N : ℝ³, Continuous (fun ε : ℝ => ⟪N, -v47 x + ε • d⟫) := fun N => by
      simp only [inner_add_right, inner_smul_right]
      fun_prop
    have p1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ⟪F.N 1, -v47 x + ε • d⟫ :=
      continuousWithinAt_const.eventually_lt (efun (F.N 1)).continuousAt.continuousWithinAt (by simpa using h1)
    have p2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ⟪F.N 2, -v47 x + ε • d⟫ :=
      continuousWithinAt_const.eventually_lt (efun (F.N 2)).continuousAt.continuousWithinAt (by simpa using h2)
    have p6 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ⟪F.N 6, -v47 x + ε • d⟫ := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [inner_add_right, inner_smul_right]
      linarith [mul_pos hε hd6]
    have p3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ⟪F.N 3, -v47 x + ε • d⟫ < 0 :=
      (efun (F.N 3)).continuousAt.continuousWithinAt.eventually_lt continuousWithinAt_const (by simpa using h3)
    have p8 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ⟪F.N 8, -v47 x + ε • d⟫ < 0 :=
      (efun (F.N 8)).continuousAt.continuousWithinAt.eventually_lt continuousWithinAt_const (by simpa using h8)
    have p7 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ⟪F.N 7, -v47 x + ε • d⟫ := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [inner_add_right, inner_smul_right, h7, zero_add]
      exact mul_pos hε hd7
    have p4 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ⟪F.N 4, -v47 x + ε • d⟫ < 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [inner_add_right, inner_smul_right, h4, zero_add]
      exact mul_neg_of_pos_of_neg hε hd4
    exact p1.and (p2.and (p6.and (p7.and (p3.and (p4.and p8)))))
  obtain ⟨ε, ⟨h1', h2', h6', h7', h3', h4', h8'⟩, _⟩ :=
    (hex.and self_mem_nhdsWithin).exists
  refine ⟨-v47 x + ε • d, fun u hu => ?_, fun u hu => ?_⟩
  · simp only [U_I1, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  · simp only [Dn_I1, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption

/-- `c0536` at `-v47` holds for ALL `0 ≤ LamD` (including `LamD = 0`). -/
theorem tailCornerAP2_c0536_v47 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hD : Dcls x = 0) (hL : 0 ≤ LamD (Yf x))
    (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2) (hL2 : 0 ≤ Lam2 x)
    (hnot : ¬ IsRupert (univ.image x)) :
    ∀ p ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ v47_Y x) ⬝ᵥ (Yf x (cI1 p.1) - Yf x (cI1 p.2)) := by
  have hE := frameE_det_ne_of_fac F
  have hw_le := (wBv_cellLe_I1 C hr1 hL).1
  have hv_le := (v47_cellLe_I1 C hr1 hL hap hcr hL2).1
  obtain ⟨a, ha⟩ := v47_tilt_cellAt_I1 C hr1 hL hap hcr hL2
  have hpos_conic := wBv_pos_conic_I1 C hr1 hD hL
  have hdich := q4_diag_dichotomy_of_not_rupert F inj_cI1 cyc_I1 ha hw_le hv_le hnot
  rcases hdich with hpos | hneg
  · exfalso
    obtain ⟨q, hq_mem, hq_pos⟩ := hpos_conic
    have hq_le := hpos q hq_mem
    rw [wBv, inner_emb_sub C.facts hE] at hq_pos
    have hrew : ⟪x (cI1 q.1) - x (cI1 q.2), -wBv x⟫ =
        -(((Gm x) *ᵥ wBv_Y x) ⬝ᵥ (Yf x (cI1 q.1) - Yf x (cI1 q.2))) := by
      rw [inner_neg_right, wBv, inner_emb_sub C.facts hE]
    linarith
  · intro p hp
    have hp_le := hneg p hp
    have hrew : ⟪x (cI1 p.1) - x (cI1 p.2), -v47 x⟫ =
        -(((Gm x) *ᵥ v47_Y x) ⬝ᵥ (Yf x (cI1 p.1) - Yf x (cI1 p.2))) := by
      rw [inner_neg_right, v47, inner_emb_sub C.facts hE]
    rw [hrew] at hp_le
    linarith

/-! ### 4. Branch 1 (`rA_pos`) closes in 3 lines using `r2` + `rA[62]` -/

theorem branch1_contra {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1)
    (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2) (hL2 : 0 ≤ Lam2 x)
    (hnot : ¬ IsRupert (univ.image x))
    (hrA_pos : ∀ p ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x (cI2 p.1) - Yf x (cI2 p.2))) :
    False := by
  have hE := frameE_det_ne_of_fac F
  have hR2 := (tailCornerAP2_c0264_r2 C hr1 hap hcr hnot).2
  have hA62 := hrA_pos (2, 1) (by decide)
  have h10 : Gm x 1 0 = Gm x 0 1 := by simpa using (congr_fun (congr_fun (Gm_symm x) 1) 0).symm
  have h20 : Gm x 2 0 = Gm x 0 2 := by simpa using (congr_fun (congr_fun (Gm_symm x) 2) 0).symm
  have h21 : Gm x 2 1 = Gm x 1 2 := by simpa using (congr_fun (congr_fun (Gm_symm x) 2) 1).symm
  simp only [cI2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Pi.sub_apply,
    C.facts.hY2, C.facts.hY6, rA_Y, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three] at hA62
  rw [h10, h20, h21] at hA62
  have h02 : Gm x 0 2 ≤ 0 := by simpa [Gm] using C.hGo 0 2 (by decide)
  have h12 : Gm x 1 2 ≤ 0 := by simpa [Gm] using C.hGo 1 2 (by decide)
  have hp : 0 < Yf x 3 0 := C.facts.p30
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [C.hq1, C.facts.p32]
  have hpr : 0 < Yf x 3 0 + Yf x 3 2 - 1 := pr1_pos C hap hcr
  have hhAW : 0 < (Yf x 3 1 + Yf x 3 2 - 1) * (Yf x 3 0 + Yf x 3 2 - 1) -
      Yf x 4 1 * Yf x 3 0 := hAW_pos C hap hcr hL2
  have h11 : 0 < Gm x 1 1 := by
    have := Gm_pd hE ![0, 1, 0] (fun h => by have := congrFun h 1; simp at this)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have h_rA : 0 ≤ -Yf x 3 0 * Gm x 0 1 - (Yf x 3 1 + Yf x 3 2 - 1) * Gm x 1 1 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le h02,
      mul_nonpos_of_nonneg_of_nonpos hW.le h12]
  have hcomb : 0 ≤ -(((Yf x 3 1 + Yf x 3 2 - 1) * (Yf x 3 0 + Yf x 3 2 - 1) -
      Yf x 4 1 * Yf x 3 0) * Gm x 1 1) := by
    nlinarith [mul_nonneg hp.le hR2, mul_nonneg hpr.le h_rA]
  linarith [mul_pos hhAW h11]

/-! ### 5. Branch 2 (`rA_neg`): `p > 1` reduces to `Q45HalfPred`; `p ≤ 1` uses `T3 = {v05, A40, r46}` -/

noncomputable def t3S (x : Fin 7 → ℝ³) : Fin 3 → Fin 3 → ℝ :=
  ![Yf x 0 - Yf x 5, Yf x 4 - Yf x 0, Yf x 4 - Yf x 6]

noncomputable def t3R (x : Fin 7 → ℝ³) : Fin 3 → Fin 3 → ℝ :=
  ![v47_Y x, rA_Y x, r2_Y]

noncomputable def t3W1Zero (x : Fin 7 → ℝ³) : ℝ :=
  let v := v47_Y x
  let p := Yf x 3 0
  let r := Yf x 3 2
  let W := Yf x 3 1 + Yf x 3 2 - 1
  let v05_3 := (1 - Yf x 5 0) * v 1 - Yf x 5 1 * v 0
  let v05_5 := -(Yf x 5 1 * v 2 + Yf x 5 2 * v 1)
  let A40_3 := (Yf x 4 0 - 1) * W + Yf x 4 1 * p
  let A40_5 := Yf x 4 2 * W
  let c0 := v05_3 * (1 - r) + v05_5 * p
  let c1 := A40_3 * (1 - r) + A40_5 * p
  max 0 (-c0 / c1)

noncomputable def t3W2Zero (x : Fin 7 → ℝ³) : ℝ :=
  let v := v47_Y x
  let p := Yf x 3 0
  let W := Yf x 3 1 + Yf x 3 2 - 1
  let v05_3 := (1 - Yf x 5 0) * v 1 - Yf x 5 1 * v 0
  let A40_3 := (Yf x 4 0 - 1) * W + Yf x 4 1 * p
  max 0 (-(v05_3 + t3W1Zero x * A40_3) / p)

noncomputable def t3W1Half (x : Fin 7 → ℝ³) (s t : ℝ) : ℝ :=
  let w_lo := (1 - s) * (Yf x 3 0 + Yf x 4 1 + Yf x 3 2 - 1) / t
  max 0 ((t3W1Zero x + w_lo) / 2)

noncomputable def t3W2Half (x : Fin 7 → ℝ³) (s t : ℝ) : ℝ :=
  let v := v47_Y x
  let p := Yf x 3 0
  let r := Yf x 3 2
  let b := Yf x 4 1
  let W := Yf x 3 1 + Yf x 3 2 - 1
  let w1 := t3W1Half x s t
  let m0 := (1 - Yf x 5 0) * v 0 + w1 * (Yf x 4 0 - 1) * p
  let m1_0 := Yf x 5 1 * v 1 - w1 * b * W
  let m2 := -(Yf x 5 2 * v 2)
  let m3_a := (1 - Yf x 5 0) * v 1 - Yf x 5 1 * v 0 + w1 * ((Yf x 4 0 - 1) * W + b * p)
  let m5_a := -(Yf x 5 1 * v 2 + Yf x 5 2 * v 1) + w1 * Yf x 4 2 * W
  let s0 := Real.sqrt (-m0)
  let s2 := Real.sqrt (-m2)
  let w2_bal := (m5_a * s0 - m3_a * s2) / (p * s2 + (1 - r) * s0)
  max 0 (min (0.95 * m1_0 / b) w2_bal)

theorem branch2_t3_close {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hD : Dcls x = 0) (hL : 0 ≤ LamD (Yf x))
    (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2) (hL2 : 0 ≤ Lam2 x)
    (hnot : ¬ IsRupert (univ.image x))
    (hrA_neg : ∀ p ∈ diagPairs, ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x (cI2 p.1) - Yf x (cI2 p.2)) ≤ 0)
    {w1 w2 : ℝ} (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hok : OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, w1, w2])) :
    False := by
  have hE := frameE_det_ne_of_fac F
  have hv05 : 0 ≤ ((Gm x) *ᵥ v47_Y x) ⬝ᵥ (Yf x 0 - Yf x 5) := by
    simpa [cI1] using tailCornerAP2_c0536_v47 C hr1 hD hL hap hcr hL2 hnot (0, 1) (by decide)
  have hr46 : ((Gm x) *ᵥ r2_Y) ⬝ᵥ (Yf x 6 - Yf x 4) ≤ 0 := by
    simpa [cI2] using (tailCornerAP2_c0264_r2 C hr1 hap hcr hnot).1 (2, 3) (by decide)
  have hA04 : ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x 0 - Yf x 4) ≤ 0 := by
    simpa [cI2] using hrA_neg (0, 3) (by decide)
  have hs : ∀ i j, Gm x i j = Gm x j i := fun i j => by
    simpa using (congr_fun (congr_fun (Gm_symm x) i) j).symm
  have h01 : Gm x 0 1 ≤ 0 := by simpa [Gm] using C.hGo 0 1 (by decide)
  have h02 : Gm x 0 2 ≤ 0 := by simpa [Gm] using C.hGo 0 2 (by decide)
  have h12 : Gm x 1 2 ≤ 0 := by simpa [Gm] using C.hGo 1 2 (by decide)
  have hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < OffBandDepths.pr (Gm x) w w := by
    intro w hw
    have h := Gm_pd hE w hw
    simpa [OffBandDepths.pr, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  have hrow : ∀ i, 0 ≤ (![1, w1, w2] : Fin 3 → ℝ) i * OffBandDepths.pr (Gm x) (t3S x i) (t3R x i) := by
    intro i
    have hpr_eq : ∀ u v : Fin 3 → ℝ, OffBandDepths.pr (Gm x) u v = ((Gm x) *ᵥ v) ⬝ᵥ u := by
      intro u v
      simp only [OffBandDepths.pr, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hs 1 0, hs 2 0, hs 2 1]
      ring
    rcases i with ⟨i, hi⟩
    interval_cases i
    · have hi0 : (⟨0, hi⟩ : Fin 3) = 0 := rfl
      rw [hi0]
      simp only [t3S, t3R, Matrix.cons_val_zero, one_mul, hpr_eq]
      exact hv05
    · have hi1 : (⟨1, hi⟩ : Fin 3) = 1 := rfl
      rw [hi1]
      simp only [t3S, t3R, Matrix.cons_val_one, Matrix.cons_val_zero, hpr_eq]
      have hneg : 0 ≤ ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x 4 - Yf x 0) := by
        have : ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x 4 - Yf x 0) = -(((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x 0 - Yf x 4)) := by
          simp [dotProduct, Fin.sum_univ_three]; ring
        linarith
      exact mul_nonneg hw1 hneg
    · have hi2 : (⟨2, hi⟩ : Fin 3) = 2 := rfl
      rw [hi2]
      simp only [t3S, t3R, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, hpr_eq]
      have hneg : 0 ≤ ((Gm x) *ᵥ r2_Y) ⬝ᵥ (Yf x 4 - Yf x 6) := by
        have : ((Gm x) *ᵥ r2_Y) ⬝ᵥ (Yf x 4 - Yf x 6) = -(((Gm x) *ᵥ r2_Y) ⬝ᵥ (Yf x 6 - Yf x 4)) := by
          simp [dotProduct, Fin.sum_univ_three]; ring
        linarith
      exact mul_nonneg hw2 hneg
  exact OffBandT2Cert.close_of_dualOK hs h01 h02 h12 hpd (t3S x) (t3R x) ![1, w1, w2] hrow hok

theorem q45_of_one_lt_p {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hap : Yf x 4 0 = Yf x 3 0) (hcr : Yf x 4 2 = Yf x 3 2)
    (hp1 : 1 < Yf x 3 0) : T24.Q45HalfPred F := by
  have e0 := congrFun C.facts.hx3 0
  have e2 := congrFun C.facts.hx3 2
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, C.facts.hY0] at e0 e2
  change Yf x 3 0 - 1 = s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) at e0
  change Yf x 3 2 - 0 = s * (Yf x 4 2 - 0) + t * (Yf x 5 2 - 0) at e2
  rw [hcr] at e2
  have hs1 : s < 1 := by
    have ht : 0 < t := C.ht
    have hp32 : 0 < Yf x 3 2 := C.facts.p32
    have hp52 : 0 < Yf x 5 2 := C.facts.p52
    nlinarith
  rw [hap] at e0
  have hd1 : 1 < Yf x 5 0 := by
    have ht : 0 < t := C.ht
    nlinarith
  have hE := frameE_det_ne_of_fac F
  refine T24.Reg.q45HalfPred_of_gt F ?_ ?_
  · rw [← (HeadLeafR.eo hE 4).1]; change 1 < Yf x 4 0; rw [hap]; exact hp1
  · rw [← (HeadLeafR.eo hE 5).1]; exact hd1

/-! ### 6. Residual `Prop`s (`p > 1` on `Q45HalfPred` and ~5.6% `p ≤ 1` T3-boundary) and assembly -/

/-- `p > 1` (`1 < Yf x 3 0`) in `TailDclsZeroCornerGapOpen`, where `Q45HalfPred F` holds. -/
def TailDclsZeroCornerQ45Open : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      0 ≤ LamD (Yf x) → Yf x 4 0 = Yf x 3 0 → Yf x 4 2 = Yf x 3 2 → 0 ≤ Lam2 x →
      1 < Yf x 3 0 → T24.Q45HalfPred F → ¬ IsRupert (univ.image x) → False

/-- Remaining ~5.6% of `p ≤ 1` (`Yf x 3 0 ≤ 1`) in `branch2` where neither
`(t3W1Zero, t3W2Zero)` nor `(t3W1Half, t3W2Half)` satisfies `OffBandT2Cert.ObDualOK`. -/
def TailDclsZeroCornerT3ResidOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      0 ≤ LamD (Yf x) → Yf x 4 0 = Yf x 3 0 → Yf x 4 2 = Yf x 3 2 → 0 ≤ Lam2 x →
      Yf x 3 0 ≤ 1 →
      ¬ IsRupert (univ.image x) →
      (∀ p ∈ diagPairs, ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x (cI2 p.1) - Yf x (cI2 p.2)) ≤ 0) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Zero x, t3W2Zero x]) →
      ¬ OffBandT2Cert.ObDualOK (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Half x s t, t3W2Half x s t]) →
      False

theorem tailDclsZeroCornerGap_of_open
    (hQ45 : TailDclsZeroCornerQ45Open)
    (hRes : TailDclsZeroCornerT3ResidOpen) :
    TailCornerAP.TailDclsZeroCornerGapOpen := by
  intro x F s t hdom hT h0 hD hL hap hcr hL2 hnot hdisj _
  have C := tailCtx_of hdom hT
  have hr1 : Yf x 3 2 < 1 := (facA_iff F).1 h0
  rcases hdisj with hrA_pos | hrA_neg
  · exact branch1_contra C hr1 hap hcr hL2 hnot hrA_pos
  · by_cases hp1 : 1 < Yf x 3 0
    · have hq := q45_of_one_lt_p C hap hcr hp1
      exact hQ45 x F s t hdom hT h0 hD hL hap hcr hL2 hp1 hq hnot
    · have hple1 : Yf x 3 0 ≤ 1 := not_lt.mp hp1
      by_cases hok1 : OffBandT2Cert.ObDualOK
          (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Zero x, t3W2Zero x])
      · exact branch2_t3_close C hr1 hD hL hap hcr hL2 hnot hrA_neg
          (le_max_left _ _) (le_max_left _ _) hok1
      · by_cases hok2 : OffBandT2Cert.ObDualOK
            (OffBandT2Cert.mOf (t3S x) (t3R x) ![1, t3W1Half x s t, t3W2Half x s t])
        · exact branch2_t3_close C hr1 hD hL hap hcr hL2 hnot hrA_neg
            (le_max_left _ _) (le_max_left _ _) hok2
        · exact hRes x F s t hdom hT h0 hD hL hap hcr hL2 hple1 hnot hrA_neg hok1 hok2

theorem tailDclsZeroCornerCore_of_open
    (hQ45 : TailDclsZeroCornerQ45Open)
    (hRes : TailDclsZeroCornerT3ResidOpen) :
    TailLam2Split.TailDclsZeroCornerCoreOpen :=
  TailCornerAP.tailDclsZeroCorner_of_open (tailDclsZeroCornerGap_of_open hQ45 hRes)

end Minimality.TailCornerAP2
