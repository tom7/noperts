/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.TailR0T246
public import Minimality.ResidueRT246
public import Minimality.TriView246Tie
public import Minimality.TailR0Rows
public import Minimality.Type24LexRc

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Minimality.TailR0E1Pos

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell Minimality.Q4Conic
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailWire Minimality.T24.TailCerts
  Minimality.TailK2Wire Minimality.TailR0Wedge Minimality.T24.Corner Minimality.TailR0Cells
  Minimality.TailCornerAP Minimality.TailFlipFacet Minimality.TailLam2Split
  Minimality.TailClassA Minimality.TailClassALits Minimality.TailRowsC
  Minimality.TailR0Rows Minimality.TailR0T246 Minimality.ResidueRShape
  Minimality.ResidueRT246 Minimality.TriView246 Minimality.TriView246Tie

theorem emb_sub' (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    emb M (u - v) = emb M u - emb M v := by
  ext k; simp [emb, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

theorem cross_emb_det (M : Matrix (Fin 3) (Fin 3) ℝ) (u v w : Fin 3 → ℝ) :
    ⟪cross (emb M u) (emb M v), emb M w⟫ = M.det * (Matrix.of ![u, v, w]).det := by
  simp only [cross, emb, PiLp.inner_apply, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, RCLike.inner_apply,
    conj_trivial]
  ring

theorem inner_cross_self_left (u v : ℝ³) : ⟪u, cross u v⟫ = 0 := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem inner_cross_self_right (u v : ℝ³) : ⟪v, cross u v⟫ = 0 := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem exists_perp246 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) :
    ∃ b : ℝ³, ⟪x 4 - x 2, b⟫ = 0 ∧ ⟪x 6 - x 2, b⟫ = 0 ∧ 0 < ⟪x 1 - x 2, b⟫ := by
  have hE := frameE_det_ne_of_fac F
  let b0 := cross (x 4 - x 2) (x 6 - x 2)
  have hne : ⟪x 1 - x 2, b0⟫ ≠ 0 := by
    have h42 : x 4 - x 2 = emb (frameE x 1 0 2 6) (Yf x 4 - Yf x 2) := by
      rw [show x 4 - x 2 = (x 4 - x 1) - (x 2 - x 1) by abel, emb_sub']; congr 1
      · rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 4
      · rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 2
    have h62 : x 6 - x 2 = emb (frameE x 1 0 2 6) (Yf x 6 - Yf x 2) := by
      rw [show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel, emb_sub']; congr 1
      · rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 6
      · rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 2
    have h12 : x 1 - x 2 = emb (frameE x 1 0 2 6) (Yf x 1 - Yf x 2) := by
      rw [show x 1 - x 2 = (x 1 - x 1) - (x 2 - x 1) by abel, emb_sub']; congr 1
      · rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 1
      · rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 2
    dsimp only [b0]
    rw [real_inner_comm, h42, h62, h12, cross_emb_det]
    refine mul_ne_zero hE ?_
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.sub_apply, C.facts.hY1, C.facts.hY2, C.facts.hY6]
    have ha : Yf x 4 0 ≠ 0 := C.facts.p40.ne'
    intro hzero; apply ha; linarith
  refine ⟨if 0 < ⟪x 1 - x 2, b0⟫ then b0 else -b0, ?_, ?_, ?_⟩
  · split_ifs
    · exact inner_cross_self_left (x 4 - x 2) (x 6 - x 2)
    · rw [inner_neg_right, neg_eq_zero]; exact inner_cross_self_left _ _
  · split_ifs
    · exact inner_cross_self_right (x 4 - x 2) (x 6 - x 2)
    · rw [inner_neg_right, neg_eq_zero]; exact inner_cross_self_right _ _
  · split_ifs with hpos
    · exact hpos
    · rw [inner_neg_right]; exact lt_of_le_of_ne (neg_nonneg.mpr (not_lt.mp hpos)) (fun h0 => hne (by linarith))

/-! ### 1. L702c: `⟪F.N 7, b⟫ < 0` on `R0WedgeGap` when `0 < ⟪F.N 5, b⟫` -/

theorem r0_t246_f7 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hO : H24K.SAT.OB1 x) (hr1 : Yf x 3 2 < 1)
    (hW01 : 0 ≤ ⟪x 0 - x 1, x 3 - x 6⟫)
    (hV06 : 0 ≤ ((Gm x) *ᵥ wBv_Y x) ⬝ᵥ (Yf x 0 - Yf x 6))
    {b : ℝ³} (hb4 : ⟪x 4 - x 2, b⟫ = 0) (hb6 : ⟪x 6 - x 2, b⟫ = 0)
    (h1 : 0 < ⟪x 1 - x 2, b⟫) (f5 : 0 < ⟪F.N 5, b⟫) :
    ⟪F.N 7, b⟫ < 0 := by
  by_contra h7
  push Not at h7
  have hE := frameE_det_ne_of_fac F
  have hDsq : 0 < Dapex x ^ 2 := Dapex_sq_pos F
  have ha : 0 < Yf x 4 0 := C.facts.p40
  have hb : 0 < Yf x 4 1 := C.facts.p41
  have hp : 0 < Yf x 3 0 := C.facts.p30
  have hq : 0 < Yf x 3 1 := C.facts.p31
  have hQ : 0 ≤ Yf x 3 1 + Yf x 3 2 - 1 := by linarith [C.hq1, C.facts.p32]
  have hac : 1 ≤ Yf x 4 0 + Yf x 4 2 := C.hA4.le
  let m0 := -wv0 x b
  let m1 := -wv1 x b
  let m2 := -wv2 x b
  have hm0 : 0 < m0 := by
    have ff5 := frame_facing F b 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at ff5
    have hneg : 0 < -F.f 5 (x 0) := neg_pos.mpr (F.neg 5 0 (by decide))
    have hmul : 0 < m0 * (-F.f 5 (x 0)) := by
      dsimp only [m0]; linarith [mul_pos hDsq f5]
    exact (mul_pos_iff_of_pos_right hneg).mp hmul
  obtain ⟨f0, f1⟩ := ApexBlock.e1_facings F hO hb6 h1 f5.le
  have hm2 : 0 < m2 := by
    have ff0 := frame_facing F b 0
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at ff0
    have hneg : 0 < -F.f 0 (x 6) := neg_pos.mpr (F.neg 0 6 (by decide))
    have hmul : 0 < m2 * (-F.f 0 (x 6)) := by
      dsimp only [m2]; linarith [mul_pos hDsq f0]
    exact (mul_pos_iff_of_pos_right hneg).mp hmul
  have hm1 : 0 ≤ m1 := by
    have ff1 := frame_facing F b 1
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at ff1
    have hneg : 0 < -F.f 1 (x 2) := neg_pos.mpr (F.neg 1 2 (by decide))
    have hmul : 0 < m1 * (-F.f 1 (x 2)) := by
      dsimp only [m1]; linarith [mul_pos hDsq f1]
    exact ((mul_pos_iff_of_pos_right hneg).mp hmul).le
  have hcell : Yf x 3 0 * (m1 + m2) ≤ (Yf x 3 1 + Yf x 3 2 - 1) * m0 := by
    have ff7 := frame_facing F b 7
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ff7
    have ev3 := fac_eval_Yf F 7 3
    rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev3
    have h71 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
    have hmul : 0 ≤ Yf x 3 0 * (Dapex x ^ 2 * ⟪F.N 7, b⟫) :=
      mul_nonneg hp.le (mul_nonneg hDsq.le h7)
    have hid : Yf x 3 0 * (Dapex x ^ 2 * ⟪F.N 7, b⟫) =
        (-F.f 7 (x 1)) * ((Yf x 3 1 + Yf x 3 2 - 1) * m0 - Yf x 3 0 * (m1 + m2)) := by
      dsimp only [m0, m1, m2]
      linear_combination Yf x 3 0 * ff7 + m0 * ev3
    rw [hid] at hmul
    have := nonneg_of_mul_nonneg_right hmul h71
    linarith
  have he1b : ⟪x 2 - x 1, b⟫ = -⟪x 1 - x 2, b⟫ := by
    rw [show x 2 - x 1 = -(x 1 - x 2) by abel, inner_neg_left]
  have he2b : ⟪x 6 - x 1, b⟫ = -⟪x 1 - x 2, b⟫ := by
    rw [show x 6 - x 1 = (x 6 - x 2) - (x 1 - x 2) by abel, inner_sub_left, hb6, zero_sub]
  have he4b : ⟪x 4 - x 1, b⟫ = -⟪x 1 - x 2, b⟫ := by
    rw [show x 4 - x 1 = (x 4 - x 2) - (x 1 - x 2) by abel, inner_sub_left, hb4, zero_sub]
  have he0b : Yf x 4 0 * ⟪x 0 - x 1, b⟫ =
      (Yf x 4 1 + Yf x 4 2 - 1) * ⟪x 1 - x 2, b⟫ := by
    have y4 := inner_frame1 F b 4
    rw [he4b, he1b, he2b] at y4
    linarith
  let s' := Dapex x ^ 2 * ⟪x 1 - x 2, b⟫ / Yf x 4 0
  have hs' : 0 < s' := div_pos (mul_pos hDsq h1) ha
  have hGm00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, CoverOB1.frameGram]
  have hGm01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [Gm, CoverOB1.frameGram]
  have hGm02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [Gm, CoverOB1.frameGram]
  have hGm12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := by simp [Gm, CoverOB1.frameGram]
  have hGm22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := by
    rw [real_inner_self_eq_norm_sq]; simp [Gm, CoverOB1.frameGram]
  have e0 : Gm x 0 0 * m0 + Gm x 0 1 * m1 + Gm x 0 2 * m2 =
      -(s' * (Yf x 4 1 + Yf x 4 2 - 1)) := by
    have ff := frame_facing_N (x := x) b (x 0 - x 1)
    rw [hGm00, hGm01, hGm02]
    have hmul : Yf x 4 0 * (Dapex x ^ 2 * ⟪x 0 - x 1, b⟫) =
        Dapex x ^ 2 * (Yf x 4 1 + Yf x 4 2 - 1) * ⟪x 1 - x 2, b⟫ := by
      linear_combination Dapex x ^ 2 * he0b
    have hs'_mul : s' * Yf x 4 0 = Dapex x ^ 2 * ⟪x 1 - x 2, b⟫ := div_mul_cancel₀ _ ha.ne'
    dsimp only [m0, m1, m2]
    have h0' : Yf x 4 0 * (⟪x 0 - x 1, x 0 - x 1⟫ * (-wv0 x b) +
        ⟪x 0 - x 1, x 2 - x 1⟫ * (-wv1 x b) + ⟪x 0 - x 1, x 6 - x 1⟫ * (-wv2 x b)) =
        Yf x 4 0 * (-(s' * (Yf x 4 1 + Yf x 4 2 - 1))) := by
      linear_combination Yf x 4 0 * ff - hmul + (Yf x 4 1 + Yf x 4 2 - 1) * hs'_mul
    exact mul_left_cancel₀ ha.ne' h0'
  have e2 : Gm x 0 2 * m0 + Gm x 1 2 * m1 + Gm x 2 2 * m2 = s' * Yf x 4 0 := by
    have ff := frame_facing_N (x := x) b (x 6 - x 1)
    rw [hGm02, hGm12, hGm22]
    have hs'_mul : s' * Yf x 4 0 = Dapex x ^ 2 * ⟪x 1 - x 2, b⟫ := div_mul_cancel₀ _ ha.ne'
    dsimp only [m0, m1, m2]
    have hc06 : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
    have hc26 : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
    rw [hc06, hc26] at ff
    linear_combination ff - Dapex x ^ 2 * he2b - hs'_mul
  have hk : Gm x 0 2 ≤ 0 := by simpa [Gm] using C.hGo 0 2 (by decide)
  have hl : Gm x 1 2 ≤ 0 := by simpa [Gm] using C.hGo 1 2 (by decide)
  have hW : 0 ≤ Gm x 0 0 * Yf x 3 0 + Gm x 0 1 * Yf x 3 1 + Gm x 0 2 * (Yf x 3 2 - 1) := by
    have hrew : ⟪x 0 - x 1, x 3 - x 6⟫ = ((Gm x) *ᵥ (Yf x 3 - Yf x 6)) ⬝ᵥ Yf x 0 := by
      have h36 : x 3 - x 6 = emb (frameE x 1 0 2 6) (Yf x 3 - Yf x 6) := by
        rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, emb_sub']; congr 1
        · rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 3
        · rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 6
      rw [h36, TailR0Cells.inner_emb_frameE C.facts hE]
    rw [hrew] at hW01
    simp [C.facts.hY0, C.facts.hY6, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at hW01
    linarith
  have hV : 0 ≤ Gm x 0 0 * Yf x 3 0 + Gm x 0 2 * (Yf x 3 1 + Yf x 3 2 - 1) -
      (Gm x 0 2 * Yf x 3 0 + Gm x 2 2 * (Yf x 3 1 + Yf x 3 2 - 1)) := by
    have h20 : Gm x 2 0 = Gm x 0 2 := by simpa using (congr_fun (congr_fun (Gm_symm x) 2) 0).symm
    simp [C.facts.hY0, C.facts.hY6, wBv_Y, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at hV06
    rw [h20] at hV06
    linarith
  exact wv_t246_false e0 e2 hk hl hp hr1 hQ hm0 hm1 hm2 hcell hW hV hs' ha hb hq hac

/-! ### 2. L702d & L702e: `f8 : ⟪F.N 8, b⟫ < 0` and heights on R0 -/

theorem r0_t246_f8 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (C : TailCtx x F s t) (hD : Dcls x = 0)
    (hp : Yf x 3 0 < Yf x 4 0) (hr1 : Yf x 3 2 < 1)
    {b : ℝ³} (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h1 : 0 < ⟪x 1 - x 2, b⟫) (f5 : 0 < ⟪F.N 5, b⟫) :
    ⟪F.N 8, b⟫ < 0 := by
  have C24 := T24.chamber24_of_hole hdom
  obtain ⟨w0n, w1n, w2n⟩ := apex_w_neg F hdom.1 hb6 h1 f5
  have hDc : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
    rw [← Dcls_eq C.facts, hD]
  have hc_le : Yf x 4 2 ≤ Yf x 3 2 := by
    have heq : Yf x 3 0 * (Yf x 3 2 - Yf x 4 2) = (Yf x 4 0 - Yf x 3 0) * (1 - Yf x 3 2) := by
      rw [Dcls_eq C.facts] at hD; linarith
    have hpos : 0 < Yf x 3 0 * (Yf x 3 2 - Yf x 4 2) := by
      rw [heq]; exact mul_pos (sub_pos.2 hp) (sub_pos.2 hr1)
    linarith [(mul_pos_iff_of_pos_left C.facts.p30).mp hpos]
  have hbq : Yf x 4 1 ≤ Yf x 3 1 := by
    have nc := C24.noCell.1.2.2.2.1
    have co := (NoCell24.coords_of_facts C.facts).2.1
    simp only [NoCell24.Cfg.q, NoCell24.cfgY] at nc
    change frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1
    rw [co]; exact nc
  have hH3 := ResidueRShape.H3_neg_core hp hbq C.facts.p40 C.facts.p41
  have hAq : 0 ≤ Yf x 3 1 * (1 - Yf x 4 2) - Yf x 4 1 * (1 - Yf x 3 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hbq) (show 0 ≤ 1 - Yf x 4 2 by linarith [C.facts.p32]),
      mul_nonneg C.facts.p41.le (sub_nonneg.2 hc_le)]
  exact f346_down F b w0n.le w1n.le w2n hAq hDc (by linarith)

theorem r0_heights {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hT : Tail x) (C : TailCtx x F s t) (hD : Dcls x = 0)
    (hK : ¬ CellK2 x) (hp : Yf x 3 0 < Yf x 4 0) (hr1 : Yf x 3 2 < 1)
    {b : ℝ³} (hb4 : ⟪x 4 - x 2, b⟫ = 0) (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h1 : 0 < ⟪x 1 - x 2, b⟫) :
    0 < ⟪x 0 - x 2, b⟫ ∧ ⟪x 5 - x 2, b⟫ < 0 ∧ ⟪x 3 - x 2, b⟫ < 0 := by
  have C24 := T24.chamber24_of_hole hdom
  have h := C24.cham
  have B : ResidueRWindow.Basis x := ⟨C.facts.hY0, C.facts.hY1, C.facts.hY2, C.facts.hY6⟩
  have hc_le : Yf x 4 2 ≤ Yf x 3 2 := by
    have heq : Yf x 3 0 * (Yf x 3 2 - Yf x 4 2) = (Yf x 4 0 - Yf x 3 0) * (1 - Yf x 3 2) := by
      rw [Dcls_eq C.facts] at hD; linarith
    have hpos : 0 < Yf x 3 0 * (Yf x 3 2 - Yf x 4 2) := by
      rw [heq]; exact mul_pos (sub_pos.2 hp) (sub_pos.2 hr1)
    linarith [(mul_pos_iff_of_pos_left C.facts.p30).mp hpos]
  have h5n := ResidueRShape.h5_neg B h hT hK hp hc_le hr1
  have y4 := inner_frame1 F b 4
  have y5 := inner_frame1 F b 5
  have i3 : ⟪x 3 - x 0, b⟫ = s * ⟪x 4 - x 0, b⟫ + t * ⟪x 5 - x 0, b⟫ := by
    rw [C.hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [inner_sub_left] at y4 y5 i3 hb4 hb6 h1 ⊢
  have ha := h.pa4
  have k0 : Yf x 4 0 * (⟪x 0, b⟫ - ⟪x 2, b⟫) =
      (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) * (⟪x 1, b⟫ - ⟪x 2, b⟫) := by
    linear_combination -y4 + hb4 - Yf x 4 2 * hb6
  have h0 : 0 < ⟪x 0, b⟫ - ⟪x 2, b⟫ := by
    have hs4 : 0 < Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1 := by
      have he4 := h.e4
      nlinarith [mul_pos h.po4 h.pb4, h.pb4]
    have : 0 < Yf x 4 0 * (⟪x 0, b⟫ - ⟪x 2, b⟫) := by
      rw [k0]; exact mul_pos hs4 h1
    exact (mul_pos_iff_of_pos_left ha).1 this
  have k5 : Yf x 4 0 * (⟪x 5, b⟫ - ⟪x 2, b⟫) =
      ((Yf x 4 1 + Yf x 4 2 - 1) * Yf x 5 0 - Yf x 4 0 * (Yf x 5 1 + Yf x 5 2 - 1)) *
        (⟪x 1, b⟫ - ⟪x 2, b⟫) := by
    linear_combination Yf x 4 0 * y5 + Yf x 5 0 * k0 + Yf x 4 0 * Yf x 5 2 * hb6
  have h5 : ⟪x 5, b⟫ - ⟪x 2, b⟫ < 0 := by
    have : Yf x 4 0 * (⟪x 5, b⟫ - ⟪x 2, b⟫) < 0 := by
      rw [k5]; exact mul_neg_of_neg_of_pos h5n h1
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg ha.le hc]
  have h3 : ⟪x 3, b⟫ - ⟪x 2, b⟫ < 0 := by
    have hst := C.facts.hst
    have k3 : ⟪x 3, b⟫ - ⟪x 2, b⟫ =
        (1 - s - t) * (⟪x 0, b⟫ - ⟪x 2, b⟫) + t * (⟪x 5, b⟫ - ⟪x 2, b⟫) := by
      linear_combination i3 + s * hb4
    rw [k3]
    nlinarith [mul_pos hst h0, mul_neg_of_pos_of_neg C.ht h5]
  exact ⟨h0, h5, h3⟩

/-! ### 3. L702f: `T246Bad` refutation via `f046_up` and STAR2 -/

theorem star2_contra {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) {b : ℝ³}
    (f0 : 0 < ⟪F.N 0, b⟫) (f2 : ⟪F.N 2, b⟫ < 0) (f6 : 0 < ⟪F.N 6, b⟫) (f7 : ⟪F.N 7, b⟫ < 0) :
    False := by
  have hE := frameE_det_ne_of_fac F
  let Ft := fun (k : Fin 9) (v : Fin 7) => ⟪F.N k, x v - x 2⟫
  have z20 : Ft 2 0 = 0 := by simp [Ft, F.inner_sub, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
  have z25 : Ft 2 5 = 0 := by simp [Ft, F.inner_sub, F.zero 2 5 (by decide), F.zero 2 2 (by decide)]
  have z63 : Ft 6 3 = 0 := by simp [Ft, F.inner_sub, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]
  have z65 : Ft 6 5 = 0 := by simp [Ft, F.inner_sub, F.zero 6 5 (by decide), F.zero 6 2 (by decide)]
  have z73 : Ft 7 3 = 0 := by simp [Ft, F.inner_sub, F.zero 7 3 (by decide), F.zero 7 2 (by decide)]
  have n03 : Ft 0 3 < 0 := by
    simpa [Ft, F.inner_sub, F.zero 0 2 (by decide)] using F.neg 0 3 (by decide)
  have n05 : Ft 0 5 < 0 := by
    simpa [Ft, F.inner_sub, F.zero 0 2 (by decide)] using F.neg 0 5 (by decide)
  have n23 : Ft 2 3 < 0 := by
    simpa [Ft, F.inner_sub, F.zero 2 2 (by decide)] using F.neg 2 3 (by decide)
  have n60 : Ft 6 0 < 0 := by
    simpa [Ft, F.inner_sub, F.zero 6 2 (by decide)] using F.neg 6 0 (by decide)
  have n70 : Ft 7 0 < 0 := by
    simpa [Ft, F.inner_sub, F.zero 7 2 (by decide)] using F.neg 7 0 (by decide)
  have n75 : Ft 7 5 < 0 := by
    simpa [Ft, F.inner_sub, F.zero 7 2 (by decide)] using F.neg 7 5 (by decide)
  let α := Ft 7 5 * Ft 2 3 * Ft 6 0
  let β := Ft 7 5 * Ft 0 3 * Ft 6 0
  let δ := Ft 0 5 * Ft 2 3 * Ft 6 0
  let γ := Ft 0 5 * Ft 2 3 * Ft 7 0
  have hα : α < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg n75 n23) n60
  have hβ : β < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg n75 n03) n60
  have hδ : δ < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg n05 n23) n60
  have hγ : γ < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg n05 n23) n70
  let w : ℝ³ := α • F.N 0 + γ • F.N 6 - β • F.N 2 - δ • F.N 7
  have hw0 : ⟪w, x 0 - x 2⟫ = 0 := by
    simp only [w, inner_sub_left, inner_add_left, real_inner_smul_left]
    have h00 : Ft 0 0 = 0 := by simp [Ft, F.inner_sub, F.zero 0 0 (by decide), F.zero 0 2 (by decide)]
    change α * Ft 0 0 + γ * Ft 6 0 - β * Ft 2 0 - δ * Ft 7 0 = 0
    rw [h00, z20]
    dsimp only [γ, δ]; ring
  have hw3 : ⟪w, x 3 - x 2⟫ = 0 := by
    simp only [w, inner_sub_left, inner_add_left, real_inner_smul_left]
    change α * Ft 0 3 + γ * Ft 6 3 - β * Ft 2 3 - δ * Ft 7 3 = 0
    rw [z63, z73]
    dsimp only [α, β]; ring
  have hw5 : ⟪w, x 5 - x 2⟫ = 0 := by
    simp only [w, inner_sub_left, inner_add_left, real_inner_smul_left]
    change α * Ft 0 5 + γ * Ft 6 5 - β * Ft 2 5 - δ * Ft 7 5 = 0
    rw [z65, z25]
    dsimp only [α, δ]; ring
  have hdet_ne : ⟪cross (x 0 - x 2) (x 3 - x 2), x 5 - x 2⟫ ≠ 0 := by
    have h02 : x 0 - x 2 = emb (frameE x 1 0 2 6) (Yf x 0 - Yf x 2) := by
      rw [show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel, emb_sub']; congr 1
      · rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 0
      · rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 2
    have h32 : x 3 - x 2 = emb (frameE x 1 0 2 6) (Yf x 3 - Yf x 2) := by
      rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, emb_sub']; congr 1
      · rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 3
      · rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 2
    have h52 : x 5 - x 2 = emb (frameE x 1 0 2 6) (Yf x 5 - Yf x 2) := by
      rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, emb_sub']; congr 1
      · rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 5
      · rw [sub_eq_iff_eq_add']; exact frame_eq x 1 0 2 6 hE 2
    rw [h02, h32, h52, cross_emb_det]
    refine mul_ne_zero hE ?_
    have hf0 := C.facts.f0
    have heq : (Matrix.of ![Yf x 0 - Yf x 2, Yf x 3 - Yf x 2, Yf x 5 - Yf x 2]).det =
        (Matrix.of ![Yf x 3 - Yf x 2, Yf x 5 - Yf x 2, Yf x 0 - Yf x 2]).det := by
      simp [Matrix.det_fin_three]; ring
    rw [heq]
    intro hz
    change 0 < (Matrix.of ![Yf x 3 - Yf x 2, Yf x 5 - Yf x 2, Yf x 0 - Yf x 2]).det * -1 at hf0
    rw [hz] at hf0
    linarith
  have hwb : ⟪w, b⟫ = 0 := by
    have hc := ApexBlock.cramN (x 0 - x 2) (x 3 - x 2) (x 5 - x 2) b w
    rw [hw0, hw3, hw5, mul_zero, mul_zero, mul_zero, zero_add, zero_add] at hc
    exact (mul_eq_zero.mp hc).resolve_left hdet_ne
  have hwb' : α * ⟪F.N 0, b⟫ + γ * ⟪F.N 6, b⟫ = β * ⟪F.N 2, b⟫ + δ * ⟪F.N 7, b⟫ := by
    simp only [w, inner_sub_left, inner_add_left, real_inner_smul_left] at hwb
    linarith
  have hLHS : α * ⟪F.N 0, b⟫ + γ * ⟪F.N 6, b⟫ < 0 :=
    add_neg (mul_neg_of_neg_of_pos hα f0) (mul_neg_of_neg_of_pos hγ f6)
  have hRHS : 0 < β * ⟪F.N 2, b⟫ + δ * ⟪F.N 7, b⟫ :=
    add_pos (mul_pos_of_neg_of_neg hβ f2) (mul_pos_of_neg_of_neg hδ f7)
  linarith

theorem t246Bad_contra {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (C : TailCtx x F s t)
    {b : ℝ³} (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h1 : 0 < ⟪x 1 - x 2, b⟫)
    (f0 : 0 < ⟪F.N 0, b⟫) (f5 : 0 < ⟪F.N 5, b⟫) (f7 : ⟪F.N 7, b⟫ < 0)
    (hBad : T246Bad F b) : False := by
  have C24 := T24.chamber24_of_hole hdom
  have h := C24.cham
  obtain ⟨w0n, w1n, w2n⟩ := apex_w_neg F hdom.1 hb6 h1 f5
  obtain ⟨n2, hr⟩ := hBad
  have u4 := f046_up F b h w0n.le w1n.le w2n.le n2.le f7
  rcases hr with ⟨-, a4, a6⟩ | ⟨-, a4, -⟩ | ⟨-, -, a6⟩ | ⟨-, a4, -⟩ | ⟨-, a4, -⟩
  · exact star2_contra C f0 n2 a6 f7
  · linarith
  · exact star2_contra C f0 n2 a6 f7
  · linarith
  · linarith

/-! ### 4. L702g: `r0_e1pos`, `R0WedgeE1Neg`, and `r0Wedge_of_E1Neg` -/

def T246TieResid {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (b : ℝ³) : Prop :=
  (⟪F.N 2, b⟫ < 0 ∧ (⟪F.N 3, b⟫ = 0 ∨ ⟪F.N 4, b⟫ = 0 ∨ ⟪F.N 6, b⟫ = 0)) ∨
    (⟪F.N 2, b⟫ = 0 ∧ ¬ Tie025OK F b)

theorem r0_e1pos {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hT : Tail x)
    (h0 : 0 < ⟪F.N 0, x 3 - x 6⟫) (hD : Dcls x = 0)
    (hK : ¬ CellK2 x) (hp : Yf x 3 0 < Yf x 4 0)
    (hW01 : 0 ≤ ⟪x 0 - x 1, x 3 - x 6⟫)
    (hV06 : 0 ≤ ((Gm x) *ᵥ wBv_Y x) ⬝ᵥ (Yf x 0 - Yf x 6))
    {b : ℝ³} (hb4 : ⟪x 4 - x 2, b⟫ = 0) (hb6 : ⟪x 6 - x 2, b⟫ = 0)
    (h1 : 0 < ⟪x 1 - x 2, b⟫) (f5 : 0 < ⟪F.N 5, b⟫) :
    Gen.LexAny F ∨ T246TieResid F b := by
  have C := tailCtx_of hdom hT
  have hr1 : Yf x 3 2 < 1 := (facA_iff F).1 h0
  have f7 := r0_t246_f7 C hdom.1 hr1 hW01 hV06 hb4 hb6 h1 f5
  have f8 := r0_t246_f8 hdom C hD hp hr1 hb6 h1 f5
  obtain ⟨f0, f1⟩ := ApexBlock.e1_facings F hdom.1 hb6 h1 f5.le
  obtain ⟨hh0, hh5, hh3⟩ := r0_heights hdom hT C hD hK hp hr1 hb4 hb6 h1
  rcases t246_of_letters_tie F b hb4 hb6 hh0 h1 hh3 hh5 f0 f1 f5 f7 f8 with hL | hBadT
  · exact Or.inl hL
  · rcases hBadT with hBad | hTie
    · exact absurd hBad (fun hb => t246Bad_contra hdom C hb6 h1 f0 f5 f7 hb)
    · exact Or.inr hTie

/-- `R0WedgeGap` narrowed to `⟪F.N 5, b⟫ ≤ 0 ∨ T246TieResid F b` at the T246 view `b`. -/
def R0WedgeE1Neg : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      ¬ CellK2 x → 0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → 0 ≤ Lam2 x →
      ¬ IsRupert (univ.image x) →
      0 ≤ ⟪x 0 - x 1, x 3 - x 6⟫ → 0 ≤ ⟪x 0 - x 4, x 3 - x 6⟫ →
      0 < ⟪x 2 - x 0, x 3 - x 6⟫ → 0 < ⟪x 3 - x 2, x 3 - x 6⟫ →
      (∀ q ∈ diagPairs, ⟪x (cI2 q.1) - x (cI2 q.2), rA x⟫ ≤ 0) →
      (∀ q ∈ diagPairs, 0 ≤ ⟪x (cI1 q.1) - x (cI1 q.2), V47 x⟫) →
      (∀ q ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ wBv_Y x) ⬝ᵥ (Yf x (cI1 q.1) - Yf x (cI1 q.2))) →
      ∀ (b : ℝ³), ⟪x 4 - x 2, b⟫ = 0 → ⟪x 6 - x 2, b⟫ = 0 → 0 < ⟪x 1 - x 2, b⟫ →
      (⟪F.N 5, b⟫ ≤ 0 ∨ T246TieResid F b) → False

theorem r0Wedge_of_E1Neg (h : R0WedgeE1Neg) : TailR0Wedge.R0Wedge := by
  refine r0Wedge_of_gap (fun x F s t hdom hT h0 hD hK hL hp hL2 hnot f01 f04 f02 f23 hrA hV47 hwBv => ?_)
  have C := tailCtx_of hdom hT
  obtain ⟨b, hb4, hb6, h1⟩ := exists_perp246 C
  have hV06 : 0 ≤ ((Gm x) *ᵥ wBv_Y x) ⬝ᵥ (Yf x 0 - Yf x 6) := by
    simpa [cI1] using hwBv (0, 3) (by decide)
  have hdisj : ⟪F.N 5, b⟫ ≤ 0 ∨ T246TieResid F b := by
    by_cases f5 : 0 < ⟪F.N 5, b⟫
    · rcases r0_e1pos hdom hT h0 hD hK hp f01 hV06 hb4 hb6 h1 f5 with hLex | hTie
      · exact False.elim (hnot (T24.EM.isRupert_of_lexAny F hLex))
      · exact Or.inr hTie
    · exact Or.inl (not_lt.mp f5)
  exact h x F s t hdom hT h0 hD hK hL hp hL2 hnot f01 f04 f02 f23 hrA hV47 hwBv b hb4 hb6 h1 hdisj

end Minimality.TailR0E1Pos
