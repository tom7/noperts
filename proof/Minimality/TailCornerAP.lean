/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.TailR0Cells

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace Minimality.TailCornerAP

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell Minimality.Q4Conic
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailWire Minimality.T24.TailCerts
  Minimality.TailK2Wire Minimality.TailFlipFacet Minimality.TailLam2Split Minimality.TailR0Wedge
  Minimality.TailR0Cells Minimality.T24.Corner

/-! ### 1. Carbon A290 Miracle 2 (`0 < f < r < 1`) & `wBv` coordinates (valid for all `p ≤ a`) -/

noncomputable def wBv_Y (x : Fin 7 → ℝ³) : Fin 3 → ℝ :=
  ![Yf x 3 0, 0, Yf x 3 1 + Yf x 3 2 - 1]

noncomputable def wBv (x : Fin 7 → ℝ³) : ℝ³ :=
  emb (frameE x 1 0 2 6) (wBv_Y x)

theorem wBv_eq {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    wBv x = (x 3 - x 1) - Yf x 3 1 • (x 2 - x 1) + (Yf x 3 1 - 1) • (x 6 - x 1) := by
  have h3 : x 3 - x 1 = emb (frameE x 1 0 2 6) (Yf x 3) := by
    rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 3
  rw [wBv, emb_frameE_eq, h3, emb_frameE_eq]
  ext k
  simp [wBv_Y, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem det3_Y (u v w : Fin 3 → ℝ) :
    (Matrix.of ![u, v, w]).det =
      u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
      u 2 * (v 0 * w 1 - v 1 * w 0) := by
  simp [Matrix.det_fin_three]
  ring

/-- A290 Miracle 2: on `Dcls = 0` with `r < 1` and `TailCtx`, `0 < Yf x 5 2 < Yf x 3 2 < 1`
(no `p < a` assumption needed). -/
theorem r0_f_lt_r {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hD : Dcls x = 0) :
    0 < Yf x 5 2 ∧ Yf x 5 2 < Yf x 3 2 ∧ Yf x 3 2 < 1 := by
  have H := C.facts
  have hY0 : Yf x 0 = ![1, 0, 0] := H.hY0
  have hY1 : Yf x 1 = ![0, 0, 0] := H.hY1
  have hY2 : Yf x 2 = ![0, 1, 0] := H.hY2
  have hY6 : Yf x 6 = ![0, 0, 1] := H.hY6
  have hy0 : Yf x 0 0 = 1 ∧ Yf x 0 1 = 0 ∧ Yf x 0 2 = 0 := by rw [hY0]; norm_num
  have hy1 : Yf x 1 0 = 0 ∧ Yf x 1 1 = 0 ∧ Yf x 1 2 = 0 := by rw [hY1]; norm_num
  have hy2 : Yf x 2 0 = 0 ∧ Yf x 2 1 = 1 ∧ Yf x 2 2 = 0 := by rw [hY2]; norm_num
  have hy6 : Yf x 6 0 = 0 ∧ Yf x 6 1 = 0 ∧ Yf x 6 2 = 1 := by rw [hY6]; norm_num
  have hD' : Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) = 0 := by
    rwa [Dcls_eq H] at hD
  have he1 : 0 < Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0 := by
    have h := H.e1
    simp only [det3_Y, Pi.sub_apply, hy1.1, hy1.2.1, hy1.2.2, hy6.1, hy6.2.1, hy6.2.2] at h
    linarith
  have he5 : 0 < (Matrix.of ![Yf x 6 - Yf x 4, Yf x 5 - Yf x 4, Yf x 6 - Yf x 3]).det :=
    H.e5
  have hid1 : Yf x 3 0 * (Matrix.of ![Yf x 6 - Yf x 4, Yf x 5 - Yf x 4, Yf x 6 - Yf x 3]).det =
      (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0) *
        (Yf x 3 0 * (1 - Yf x 5 2) - (1 - Yf x 3 2) * Yf x 5 0) := by
    have hc_eq : Yf x 4 2 = 1 - Yf x 4 0 * (1 - Yf x 3 2) / Yf x 3 0 := by
      field_simp [H.p30.ne']; linarith
    simp only [det3_Y, Pi.sub_apply, hy6.1, hy6.2.1, hy6.2.2]
    rw [hc_eq]; field_simp [H.p30.ne']; ring
  have hpos1 : 0 < Yf x 3 0 * (1 - Yf x 5 2) - (1 - Yf x 3 2) * Yf x 5 0 := by
    have hprod : 0 < (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0) *
        (Yf x 3 0 * (1 - Yf x 5 2) - (1 - Yf x 3 2) * Yf x 5 0) := by
      rw [← hid1]; exact mul_pos H.p30 he5
    exact (mul_pos_iff_of_pos_left he1).mp hprod
  have hf1 : 0 < Yf x 5 0 * Yf x 3 2 - Yf x 5 2 * Yf x 3 0 := by
    have h := H.f1
    simp only [det3_Y, Pi.sub_apply, hy1.1, hy1.2.1, hy1.2.2, hy2.1, hy2.2.1, hy2.2.2] at h
    linarith
  have hid2 : Yf x 3 0 * (Yf x 3 2 - Yf x 5 2) =
      Yf x 3 2 * (Yf x 3 0 * (1 - Yf x 5 2) - (1 - Yf x 3 2) * Yf x 5 0) +
        (1 - Yf x 3 2) * (Yf x 5 0 * Yf x 3 2 - Yf x 5 2 * Yf x 3 0) := by ring
  have hpos2 : 0 < Yf x 3 0 * (Yf x 3 2 - Yf x 5 2) := by
    rw [hid2]
    nlinarith [mul_pos C.facts.p32 hpos1, mul_pos (sub_pos.mpr hr1) hf1]
  have hfr : 0 < Yf x 3 2 - Yf x 5 2 := (mul_pos_iff_of_pos_left C.facts.p30).mp hpos2
  exact ⟨C.facts.p52, sub_pos.mp hfr, hr1⟩

/-! ### 2. `c0536` closed cell at `-wBv` (`CellLe` on all of `p ≤ a`, `CellAt` when `0 < LamD`) -/

/-- On `Dcls = 0`, `r < 1`, `0 ≤ LamD`, and `TailCtx`, `-wBv x` lies in the closed `c0536` cell
`CellLe F U_I1 Dn_I1 (-wBv x)` (no `p < a` assumption needed). -/
theorem wBv_cellLe_I1 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (_hr1 : Yf x 3 2 < 1) (hL : 0 ≤ LamD (Yf x)) :
    CellLe F U_I1 Dn_I1 (-wBv x) ∧
      ⟪F.N 1, -wBv x⟫ = 0 ∧ ⟪F.N 7, -wBv x⟫ = 0 ∧
      0 < ⟪F.N 2, -wBv x⟫ ∧ 0 < ⟪F.N 6, -wBv x⟫ ∧
      ⟪F.N 4, -wBv x⟫ < 0 ∧ ⟪F.N 8, -wBv x⟫ < 0 ∧
      (0 < LamD (Yf x) → ⟪F.N 3, -wBv x⟫ < 0) := by
  have hE := frameE_det_ne_of_fac F
  have hw := wBv_eq hE
  have h1 : ⟪F.N 1, -wBv x⟫ = 0 := by
    rw [inner_neg_right, hw, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
      F.inner_sub, F.inner_sub, F.inner_sub]
    have ev3 := fac_eval_Yf F 1 3
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at ev3
    rw [F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    linarith
  have h7 : ⟪F.N 7, -wBv x⟫ = 0 := by
    rw [inner_neg_right, hw, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
      F.inner_sub, F.inner_sub, F.inner_sub,
      F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    ring
  have h2 : 0 < ⟪F.N 2, -wBv x⟫ := by
    have e2 : ⟪F.N 2, -wBv x⟫ = -(F.f 2 (x 3) + (Yf x 3 1 - 1) * F.f 2 (x 6)) := by
      rw [inner_neg_right, hw, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        F.inner_sub, F.inner_sub, F.inner_sub, F.zero 2 2 (by decide)]
      ring
    rw [e2]
    have f23 : F.f 2 (x 3) < 0 := F.neg 2 3 (by decide)
    have f26 : F.f 2 (x 6) < 0 := F.neg 2 6 (by decide)
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr C.hq1) f26]
  have h6 : 0 < ⟪F.N 6, -wBv x⟫ := by
    have e6 : ⟪F.N 6, -wBv x⟫ = (Yf x 3 1 - 1) * (-F.f 6 (x 6)) := by
      rw [inner_neg_right, hw, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        F.inner_sub, F.inner_sub, F.inner_sub,
        F.zero 6 3 (by decide), F.zero 6 2 (by decide)]
      ring
    rw [e6]
    exact mul_pos (sub_pos.mpr C.hq1) (neg_pos.mpr (F.neg 6 6 (by decide)))
  have h8 : ⟪F.N 8, -wBv x⟫ < 0 := by
    have e8 : ⟪F.N 8, -wBv x⟫ = Yf x 3 1 * F.f 8 (x 2) := by
      rw [inner_neg_right, hw, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        F.inner_sub, F.inner_sub, F.inner_sub,
        F.zero 8 3 (by decide), F.zero 8 6 (by decide)]
      ring
    rw [e8]
    exact mul_neg_of_pos_of_neg C.facts.p31 (F.neg 8 2 (by decide))
  have h4 : ⟪F.N 4, -wBv x⟫ < 0 := by
    have ev3 := fac_eval_Yf F 4 3
    rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev3
    have e4 : ⟪F.N 4, -wBv x⟫ = (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) * F.f 4 (x 1) := by
      rw [inner_neg_right, hw, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        F.inner_sub, F.inner_sub, F.inner_sub, F.zero 4 6 (by decide)]
      linarith
    rw [e4]
    have hsum : 0 < Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1 := by
      linarith [C.facts.p30, C.facts.p32, C.hq1]
    exact mul_neg_of_pos_of_neg hsum (F.neg 4 1 (by decide))
  have h3_eq : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 5 - Yf x 0, Yf x 1 - Yf x 0]).det *
      ⟪F.N 3, -wBv x⟫ = LamD (Yf x) * F.f 3 (x 1) := by
    have ev4 := fac_eval_Yf F 3 4
    have ev5 := fac_eval_Yf F 3 5
    rw [F.zero 3 0 (by decide), F.zero 3 4 (by decide)] at ev4
    rw [F.zero 3 0 (by decide), F.zero 3 5 (by decide)] at ev5
    have h3w : ⟪F.N 3, -wBv x⟫ =
        Yf x 3 1 * F.f 3 (x 2) + (1 - Yf x 3 1) * F.f 3 (x 6) := by
      rw [inner_neg_right, hw, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        F.inner_sub, F.inner_sub, F.inner_sub, F.zero 3 3 (by decide)]
      ring
    rw [h3w]
    simp only [LamD, aD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, C.facts.hY0, C.facts.hY1,
      C.facts.hY2, C.facts.hY6]
    linear_combination (Yf x 3 1 * Yf x 5 2 - (1 - Yf x 3 1) * Yf x 5 1) * ev4 -
      (Yf x 3 1 * Yf x 4 2 - (1 - Yf x 3 1) * Yf x 4 1) * ev5
  have ha1 : 0 < (Matrix.of ![Yf x 4 - Yf x 0, Yf x 5 - Yf x 0, Yf x 1 - Yf x 0]).det := C.facts.a1
  have hf31 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have h3_le : ⟪F.N 3, -wBv x⟫ ≤ 0 := by
    have hprod : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 5 - Yf x 0, Yf x 1 - Yf x 0]).det *
        ⟪F.N 3, -wBv x⟫ ≤ 0 := by
      rw [h3_eq]; exact mul_nonpos_of_nonneg_of_nonpos hL hf31.le
    nlinarith
  have h3_lt : 0 < LamD (Yf x) → ⟪F.N 3, -wBv x⟫ < 0 := by
    intro hLpos
    have hprod : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 5 - Yf x 0, Yf x 1 - Yf x 0]).det *
        ⟪F.N 3, -wBv x⟫ < 0 := by
      rw [h3_eq]; exact mul_neg_of_pos_of_neg hLpos hf31
    by_contra hn; push Not at hn
    linarith [mul_nonneg ha1.le hn]
  refine ⟨⟨fun t ht => ?_, fun t ht => ?_⟩, h1, h7, h2, h6, h4, h8, h3_lt⟩
  · simp only [U_I1, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> linarith
  · simp only [Dn_I1, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> linarith

/-- When `0 < LamD (Yf x)`, `c0536` is nonempty (`CellAt F U_I1 Dn_I1 a`) via
`-wBv x + ε • (-(x 2 - x 1) + 2 • (x 6 - x 1))`. -/
theorem wBv_tilt_cellAt_I1 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hL : 0 < LamD (Yf x)) :
    ∃ a : ℝ³, CellAt F U_I1 Dn_I1 a := by
  obtain ⟨_, h1, h7, h2, h6, h4, h8, h3⟩ := wBv_cellLe_I1 C hr1 hL.le
  have h3' := h3 hL
  set d := -(x 2 - x 1) + (2 : ℝ) • (x 6 - x 1)
  have hd1 : 0 < ⟪F.N 1, d⟫ := by
    rw [inner_add_right, inner_neg_right, inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    linarith [F.neg 1 2 (by decide)]
  have hd7 : 0 < ⟪F.N 7, d⟫ := by
    rw [inner_add_right, inner_neg_right, inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    linarith [F.neg 7 1 (by decide)]
  have efun : ∀ N : ℝ³, Continuous (fun ε : ℝ => ⟪N, -wBv x + ε • d⟫) := fun N => by
    simp only [inner_add_right, inner_smul_right]; fun_prop
  have p1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ⟪F.N 1, -wBv x + ε • d⟫ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [inner_add_right, inner_smul_right, h1, zero_add]; exact mul_pos hε hd1
  have p7 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ⟪F.N 7, -wBv x + ε • d⟫ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [inner_add_right, inner_smul_right, h7, zero_add]; exact mul_pos hε hd7
  have p2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ⟪F.N 2, -wBv x + ε • d⟫ :=
    continuousWithinAt_const.eventually_lt (efun (F.N 2)).continuousAt.continuousWithinAt (by simpa using h2)
  have p6 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ⟪F.N 6, -wBv x + ε • d⟫ :=
    continuousWithinAt_const.eventually_lt (efun (F.N 6)).continuousAt.continuousWithinAt (by simpa using h6)
  have p3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ⟪F.N 3, -wBv x + ε • d⟫ < 0 :=
    (efun (F.N 3)).continuousAt.continuousWithinAt.eventually_lt continuousWithinAt_const (by simpa using h3')
  have p4 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ⟪F.N 4, -wBv x + ε • d⟫ < 0 :=
    (efun (F.N 4)).continuousAt.continuousWithinAt.eventually_lt continuousWithinAt_const (by simpa using h4)
  have p8 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ⟪F.N 8, -wBv x + ε • d⟫ < 0 :=
    (efun (F.N 8)).continuousAt.continuousWithinAt.eventually_lt continuousWithinAt_const (by simpa using h8)
  obtain ⟨ε, h1', h7', h2', h6', h3'', h4', h8'⟩ :=
    (p1.and (p7.and (p2.and (p6.and (p3.and (p4.and p8)))))).exists
  refine ⟨-wBv x + ε • d, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [U_I1, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · simp only [Dn_I1, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption

/-! ### 3. Carbon A290 Miracle 3 (`Q4Conic.pos_of_conic` at `wBv`) -/

/-- A290 Miracle 3: `wBv x` is a strictly positive conic combination of `{x3 - x6, x0 - x5, x3 - x5}`
(all in `diagPairs` of `cI1 = ![0, 5, 3, 6]`), so `Q4Conic.pos_of_conic` applies at `wBv x`
and `Q4Conic.isRupert_of_q4_conic'` discharges `hn` at `-wBv x`! -/
theorem wBv_pos_conic_I1 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hD : Dcls x = 0) (hL : 0 ≤ LamD (Yf x)) :
    ∃ p ∈ diagPairs, 0 < ⟪x (cI1 p.1) - x (cI1 p.2), wBv x⟫ := by
  have H := C.facts
  have hE := frameE_det_ne_of_fac F
  obtain ⟨_, hfr, _⟩ := r0_f_lt_r C hr1 hD
  have hrf : 0 < Yf x 3 2 - Yf x 5 2 := sub_pos.mpr hfr
  set W := Yf x 3 1 + Yf x 3 2 - 1
  have hW : 0 < W := by linarith [C.hq1, H.p32]
  have hx0 : s * (Yf x 4 0 - 1) = (Yf x 3 0 - 1) - t * (Yf x 5 0 - 1) := by
    have h := congrFun H.hx3 0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
      Matrix.cons_val_zero] at h
    linarith
  have hx1 : s * Yf x 4 1 = Yf x 3 1 - t * Yf x 5 1 := by
    have h := congrFun H.hx3 1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
      Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] at h
    linarith
  have hx2 : s * Yf x 4 2 = Yf x 3 2 - t * Yf x 5 2 := by
    have h := congrFun H.hx3 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at h
    have h0 : (![1, 0, 0] : Fin 3 → ℝ) 2 = 0 := by norm_num
    rw [h0] at h; linarith
  have hY0 : Yf x 0 = ![1, 0, 0] := H.hY0
  have hY2 : Yf x 2 = ![0, 1, 0] := H.hY2
  have hY6 : Yf x 6 = ![0, 0, 1] := H.hY6
  have ha_eq : Yf x 4 0 = (Yf x 3 0 - 1 - t * (Yf x 5 0 - 1) + s) / s := by
    field_simp [C.hs.ne']; linarith
  have hb_eq : Yf x 4 1 = (Yf x 3 1 - t * Yf x 5 1) / s := by
    field_simp [C.hs.ne']; linarith
  have hc_eq : Yf x 4 2 = (Yf x 3 2 - t * Yf x 5 2) / s := by
    field_simp [C.hs.ne']; linarith
  have hy0 : Yf x 0 0 = 1 ∧ Yf x 0 1 = 0 ∧ Yf x 0 2 = 0 := by rw [hY0]; norm_num
  have hy2 : Yf x 2 0 = 0 ∧ Yf x 2 1 = 1 ∧ Yf x 2 2 = 0 := by rw [hY2]; norm_num
  have hy6 : Yf x 6 0 = 0 ∧ Yf x 6 1 = 0 ∧ Yf x 6 2 = 1 := by rw [hY6]; norm_num
  set coeff35 : ℝ := Yf x 3 0 * (Yf x 5 1 + Yf x 5 2) + (1 - Yf x 5 0) * W
  have hgam : (Yf x 3 2 - Yf x 5 2) * (Yf x 3 1 * coeff35) =
      s * aD (Yf x) 6 * W + s * LamD (Yf x) * (1 - Yf x 3 2) +
        Yf x 3 1 * dD (Yf x) 5 * Yf x 5 2 := by
    simp only [coeff35, W, LamD, aD, dD, det3_Y, Pi.sub_apply,
      hy0.1, hy0.2.1, hy0.2.2, hy2.1, hy2.2.1, hy2.2.2, hy6.1, hy6.2.1, hy6.2.2]
    rw [ha_eq, hb_eq, hc_eq]; field_simp [C.hs.ne']; ring
  have hcoeff35_pos : 0 < Yf x 3 1 * coeff35 := by
    have hrhs : 0 < s * aD (Yf x) 6 * W + s * LamD (Yf x) * (1 - Yf x 3 2) +
        Yf x 3 1 * dD (Yf x) 5 * Yf x 5 2 := by
      have h1 : 0 < s * aD (Yf x) 6 * W := mul_pos (mul_pos C.hs H.a6) hW
      have h2 : 0 ≤ s * LamD (Yf x) * (1 - Yf x 3 2) :=
        mul_nonneg (mul_nonneg C.hs.le hL) (sub_pos.mpr hr1).le
      have h3 : 0 < Yf x 3 1 * dD (Yf x) 5 * Yf x 5 2 :=
        mul_pos (mul_pos H.p31 H.d5) H.p52
      linarith
    rw [← hgam] at hrhs
    exact (mul_pos_iff_of_pos_left hrf).mp hrhs
  set scale : ℝ := s * aD (Yf x) 6
  have hscale : 0 < scale := mul_pos C.hs H.a6
  have hvec_Y : scale • wBv_Y x =
      (s * LamD (Yf x)) • (Yf x 3 - Yf x 6) +
      (Yf x 3 1 * dD (Yf x) 5) • (Yf x 0 - Yf x 5) +
      (Yf x 3 1 * coeff35) • (Yf x 3 - Yf x 5) := by
    have e0 : (scale • wBv_Y x) 0 =
        ((s * LamD (Yf x)) • (Yf x 3 - Yf x 6) +
         (Yf x 3 1 * dD (Yf x) 5) • (Yf x 0 - Yf x 5) +
         (Yf x 3 1 * coeff35) • (Yf x 3 - Yf x 5)) 0 := by
      simp only [scale, coeff35, W, LamD, aD, dD, wBv_Y, Pi.smul_apply, Pi.add_apply,
        Pi.sub_apply, smul_eq_mul, det3_Y, Matrix.cons_val_zero,
        hy0.1, hy0.2.1, hy0.2.2, hy2.1, hy2.2.1, hy2.2.2, hy6.1, hy6.2.1, hy6.2.2]
      rw [ha_eq, hb_eq, hc_eq]; field_simp [C.hs.ne']; ring
    have e1 : (scale • wBv_Y x) 1 =
        ((s * LamD (Yf x)) • (Yf x 3 - Yf x 6) +
         (Yf x 3 1 * dD (Yf x) 5) • (Yf x 0 - Yf x 5) +
         (Yf x 3 1 * coeff35) • (Yf x 3 - Yf x 5)) 1 := by
      simp only [scale, coeff35, W, LamD, aD, dD, wBv_Y, Pi.smul_apply, Pi.add_apply,
        Pi.sub_apply, smul_eq_mul, det3_Y, Matrix.cons_val_one, Matrix.cons_val_zero,
        hy0.1, hy0.2.1, hy0.2.2, hy2.1, hy2.2.1, hy2.2.2, hy6.1, hy6.2.1, hy6.2.2]
      rw [ha_eq, hb_eq, hc_eq]; field_simp [C.hs.ne']; ring
    have e2 : (scale • wBv_Y x) 2 =
        ((s * LamD (Yf x)) • (Yf x 3 - Yf x 6) +
         (Yf x 3 1 * dD (Yf x) 5) • (Yf x 0 - Yf x 5) +
         (Yf x 3 1 * coeff35) • (Yf x 3 - Yf x 5)) 2 := by
      simp only [scale, coeff35, W, LamD, aD, dD, wBv_Y, Pi.smul_apply, Pi.add_apply,
        Pi.sub_apply, smul_eq_mul, det3_Y,
        hy0.1, hy0.2.1, hy0.2.2, hy2.1, hy2.2.1, hy2.2.2, hy6.1, hy6.2.1, hy6.2.2]
      have hw2 : (![Yf x 3 0, 0, Yf x 3 1 + Yf x 3 2 - 1] : Fin 3 → ℝ) 2 = Yf x 3 1 + Yf x 3 2 - 1 := by
        simp [Matrix.cons_val_two]
      rw [hw2, ha_eq, hb_eq, hc_eq]; field_simp [C.hs.ne']; ring
    ext k; fin_cases k <;> [exact e0; exact e1; exact e2]
  have hemb_pt : ∀ i : Fin 7, emb (frameE x 1 0 2 6) (Yf x i) = x i - x 1 := fun i => by
    symm; rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE i
  have hvec : scale • wBv x =
      (s * LamD (Yf x)) • (x 3 - x 6) +
      (Yf x 3 1 * dD (Yf x) 5) • (x 0 - x 5) +
      (Yf x 3 1 * coeff35) • (x 3 - x 5) := by
    have emb_lin : ∀ (α : ℝ) (u : Fin 3 → ℝ),
        emb (frameE x 1 0 2 6) (α • u) = α • emb (frameE x 1 0 2 6) u := fun α u => by
      ext k; simp [emb_apply, Matrix.mulVec_smul]
    have emb_add : ∀ (u v : Fin 3 → ℝ),
        emb (frameE x 1 0 2 6) (u + v) =
          emb (frameE x 1 0 2 6) u + emb (frameE x 1 0 2 6) v := fun u v => by
      ext k; simp [emb_apply, Matrix.mulVec_add]
    have emb_sub_pt : ∀ i j : Fin 7,
        emb (frameE x 1 0 2 6) (Yf x i - Yf x j) = x i - x j := fun i j => by
      rw [emb_sub, hemb_pt i, hemb_pt j]; abel
    have h1 := congrArg (emb (frameE x 1 0 2 6)) hvec_Y
    rw [emb_lin, emb_add, emb_add, emb_lin, emb_lin, emb_lin,
      emb_sub_pt 3 6, emb_sub_pt 0 5, emb_sub_pt 3 5] at h1
    exact h1
  let β : ZMod 4 × ZMod 4 → ℝ := fun p =>
    if p = (2, 3) then (s * LamD (Yf x)) / scale
    else if p = (0, 1) then (Yf x 3 1 * dD (Yf x) 5) / scale
    else if p = (2, 1) then (Yf x 3 1 * coeff35) / scale
    else 0
  have hβ : ∀ p ∈ diagPairs, 0 ≤ β p := by
    intro p _
    simp only [β]
    split_ifs
    · exact div_nonneg (mul_nonneg C.hs.le hL) hscale.le
    · exact div_nonneg (mul_pos C.facts.p31 C.facts.d5).le hscale.le
    · exact div_nonneg hcoeff35_pos.le hscale.le
    · exact le_rfl
  have hdec : wBv x = ∑ p ∈ diagPairs, β p • (x (cI1 p.1) - x (cI1 p.2)) := by
    have hdp : diagPairs = {(0, 1), (0, 3), (2, 1), (2, 3)} := by decide
    rw [hdp, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have e01 : ((0 : ZMod 4), (1 : ZMod 4)) ≠ (2, 3) := by decide
    have e03 : ((0 : ZMod 4), (3 : ZMod 4)) ≠ (2, 3) ∧ ((0 : ZMod 4), (3 : ZMod 4)) ≠ (0, 1) ∧
        ((0 : ZMod 4), (3 : ZMod 4)) ≠ (2, 1) := by decide
    have e21 : ((2 : ZMod 4), (1 : ZMod 4)) ≠ (2, 3) ∧ ((2 : ZMod 4), (1 : ZMod 4)) ≠ (0, 1) := by decide
    simp only [β, e01, ↓reduceIte, e03.1, e03.2.1, e03.2.2, e21.1, e21.2, zero_smul, add_zero]
    have hsne : scale ≠ 0 := hscale.ne'
    calc wBv x = scale⁻¹ • (scale • wBv x) := by rw [smul_smul, inv_mul_cancel₀ hsne, one_smul]
      _ = _ := by
        rw [hvec]
        simp only [div_eq_inv_mul, ← smul_smul, smul_add, cI1, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        abel
  have hne : wBv x ≠ 0 := by
    intro h0
    have := (wBv_cellLe_I1 C hr1 hL).2.2.2.1
    rw [h0, inner_neg_right, inner_zero_right, neg_zero] at this
    exact lt_irrefl 0 this
  exact pos_of_conic diagPairs (fun p => x (cI1 p.1) - x (cI1 p.2)) β hβ hdec hne

/-- **Instance `c0536` on `Dcls = 0` (`p ≤ a`, `0 < LamD`):** `¬ IsRupert` forces all four
diagonal forms at `wBv x` to be `≥ 0` in `Gm x`. (If `LamD = 0`, pass `CellAt F U_I1 Dn_I1 a`.) -/
theorem tailCornerAP_c0536_of_cellAt {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hD : Dcls x = 0) (hL : 0 ≤ LamD (Yf x))
    {a : ℝ³} (ha : CellAt F U_I1 Dn_I1 a) (hnot : ¬ IsRupert (univ.image x)) :
    ∀ p ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ wBv_Y x) ⬝ᵥ (Yf x (cI1 p.1) - Yf x (cI1 p.2)) := by
  have hE := frameE_det_ne_of_fac F
  have hg := (wBv_cellLe_I1 C hr1 hL).1
  obtain ⟨q, hq, _⟩ := wBv_pos_conic_I1 C hr1 hD hL
  have hneg : ∃ p ∈ diagPairs, ⟪x (cI1 p.1) - x (cI1 p.2), -wBv x⟫ < 0 :=
    ⟨q, hq, by rw [inner_neg_right]; linarith⟩
  intro p hp
  by_contra hlt
  push Not at hlt
  have hpos_p : 0 < ⟪x (cI1 p.1) - x (cI1 p.2), -wBv x⟫ := by
    rw [inner_neg_right, wBv, inner_emb_sub C.facts hE (wBv_Y x)]
    linarith
  exact hnot (isRupert_of_closedCell_q4 F (inj_of_fac24 F) inj_cI1 cyc_I1 ha hg hg hneg ⟨p, hp, hpos_p⟩)

theorem tailCornerAP_c0536 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hD : Dcls x = 0) (hL : 0 < LamD (Yf x))
    (hnot : ¬ IsRupert (univ.image x)) :
    ∀ p ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ wBv_Y x) ⬝ᵥ (Yf x (cI1 p.1) - Yf x (cI1 p.2)) := by
  obtain ⟨a, ha⟩ := wBv_tilt_cellAt_I1 C hr1 hL
  exact tailCornerAP_c0536_of_cellAt C hr1 hD hL.le ha hnot

/-! ### 4. `c0264`, `c0236`, `c0125` instances on `Dcls = 0` (`p ≤ a` / `a = p`) -/

/-- **Instance `c0264` (`U2378 D045`):** directly from `TailR0Cells.tailR0_I2_gram` (zero extra
guards, valid for all `p ≤ a`). -/
theorem tailCornerAP_c0264 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) (hnot : ¬ IsRupert (univ.image x)) :
    (∀ p ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x (cI2 p.1) - Yf x (cI2 p.2))) ∨
      (∀ p ∈ diagPairs, ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x (cI2 p.1) - Yf x (cI2 p.2)) ≤ 0) :=
  tailR0_I2_gram C hr1 hnot

def c0236 : ZMod 4 → Fin 7 := ![0, 2, 3, 6]
def U_0236 : Finset (Fin 9) := {0, 1, 7}
def Dn_0236 : Finset (Fin 9) := {2, 4, 6, 8}

theorem cyc_0236 : S0xCycUD s0x_S24 c0236 U_0236 Dn_0236 := by decide
theorem inj_c0236 : Function.Injective c0236 := by
  intro a b h; revert a b h; decide

/-- **Instance `c0236` (`U017 D2468`):** Q4 Gram-row dichotomy given cell nonemptiness (`ha`)
and a closure point `emb (frameE x 1 0 2 6) v` (`hg`). -/
theorem tailCornerAP_c0236 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) {a : ℝ³} {v : Fin 3 → ℝ}
    (ha : CellAt F U_0236 Dn_0236 a) (hg : CellLe F U_0236 Dn_0236 (emb (frameE x 1 0 2 6) v))
    (hnot : ¬ IsRupert (univ.image x)) :
    (∀ p ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ v) ⬝ᵥ (Yf x (c0236 p.1) - Yf x (c0236 p.2))) ∨
      (∀ p ∈ diagPairs, ((Gm x) *ᵥ v) ⬝ᵥ (Yf x (c0236 p.1) - Yf x (c0236 p.2)) ≤ 0) := by
  have hE := frameE_det_ne_of_fac F
  have hq4 := q4_diag_dichotomy_of_not_rupert F inj_c0236 cyc_0236 ha hg hg hnot
  simpa only [inner_emb_sub C.facts hE v] using hq4

def c0125 : ZMod 4 → Fin 7 := ![0, 1, 2, 5]
def U_0125 : Finset (Fin 9) := {0, 2}
def Dn_0125 : Finset (Fin 9) := {1, 3, 5, 6}

theorem cyc_0125 : S0xCycUD s0x_S24 c0125 U_0125 Dn_0125 := by decide
theorem inj_c0125 : Function.Injective c0125 := by
  intro a b h; revert a b h; decide

/-- **Instance `c0125` (`U02 D1356`):** Q4 Gram-row dichotomy given cell nonemptiness (`ha`)
and a closure point `emb (frameE x 1 0 2 6) v` (`hg`). -/
theorem tailCornerAP_c0125 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) {a : ℝ³} {v : Fin 3 → ℝ}
    (ha : CellAt F U_0125 Dn_0125 a) (hg : CellLe F U_0125 Dn_0125 (emb (frameE x 1 0 2 6) v))
    (hnot : ¬ IsRupert (univ.image x)) :
    (∀ p ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ v) ⬝ᵥ (Yf x (c0125 p.1) - Yf x (c0125 p.2))) ∨
      (∀ p ∈ diagPairs, ((Gm x) *ᵥ v) ⬝ᵥ (Yf x (c0125 p.1) - Yf x (c0125 p.2)) ≤ 0) := by
  have hE := frameE_det_ne_of_fac F
  have hq4 := q4_diag_dichotomy_of_not_rupert F inj_c0125 cyc_0125 ha hg hg hnot
  simpa only [inner_emb_sub C.facts hE v] using hq4

/-! ### 5. Reduction of `TailDclsZeroCornerCoreOpen` to the remaining Gram/cell gap -/

/-- On `Dcls x = 0` and `Yf x 4 0 = Yf x 3 0`, we immediately get `Yf x 4 2 = Yf x 3 2`. -/
theorem y42_eq_y32_of_ap {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hD : Dcls x = 0) (hap : Yf x 4 0 = Yf x 3 0) :
    Yf x 4 2 = Yf x 3 2 := by
  rw [Dcls_eq C.facts, hap] at hD
  have hmul : Yf x 3 0 * (Yf x 4 2 - Yf x 3 2) = 0 := by linarith
  have hdiff : Yf x 4 2 - Yf x 3 2 = 0 := (mul_eq_zero.mp hmul).resolve_left C.facts.p30.ne'
  linarith

/-- Remaining open gap for `TailLam2Split.TailDclsZeroCornerCoreOpen` after discharging
`c0264` (at `rA`) and `c0536` (at `-wBv` when `0 < LamD`). -/
def TailDclsZeroCornerGapOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      0 ≤ LamD (Yf x) → Yf x 4 0 = Yf x 3 0 → Yf x 4 2 = Yf x 3 2 → 0 ≤ Lam2 x →
      ¬ IsRupert (univ.image x) →
      ((∀ p ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x (cI2 p.1) - Yf x (cI2 p.2))) ∨
       (∀ p ∈ diagPairs, ((Gm x) *ᵥ rA_Y x) ⬝ᵥ (Yf x (cI2 p.1) - Yf x (cI2 p.2)) ≤ 0)) →
      (0 < LamD (Yf x) →
        ∀ p ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ wBv_Y x) ⬝ᵥ (Yf x (cI1 p.1) - Yf x (cI1 p.2))) →
      False

theorem tailDclsZeroCorner_of_open (h : TailDclsZeroCornerGapOpen) :
    TailLam2Split.TailDclsZeroCornerCoreOpen := by
  intro x F s t hdom hT h0 hD hL hap hL2
  have C := tailCtx_of hdom hT
  have hr1 : Yf x 3 2 < 1 := (facA_iff F).1 h0
  have hcr := y42_eq_y32_of_ap C hD hap
  by_contra hnot
  exact h x F s t hdom hT h0 hD hL hap hcr hL2 hnot
    (tailCornerAP_c0264 C hr1 hnot)
    (fun hLpos => tailCornerAP_c0536 C hr1 hD hLpos hnot)

end Minimality.TailCornerAP
