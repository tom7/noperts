/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24CollarWireG1

@[expose] public section

/-!
# Named facts of the collar (`Type24CollarFacts`)

One lemma per named fact of the collar point `collarPt a3 b3 c3 a4 b4 c4 s t` (the frame `Y = frameY x 1 0 2 6`
of `collar_bridge`): the t-cleared bracket numerators `[ijkl]`, `s`, `t`, `t - 1`, `s + t - 1`, `b3 - 1`, `c3 - 1`,
`c4 - 1`, `b3 + c3 - 1`, `g1 >= 0`, `g3`, `g5`, `-g6`, `PhiA >= 0`, `PhiB >= 0`, `a3Z - 1`, all from `CollarPre'`
(and `F.f 3 (x 2) < F.f 3 (x 6)` for `a3Z - 1`).  Each is `collarFact_<name> F h hY` with
`hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Minimality.T24.CollarFacts

open scoped RealInnerProductSpace
open Finset Matrix Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarI1
  Minimality.T24.CollarI1T Minimality.T24.CollarA2T Minimality.T24.TailFinal
  Minimality.T24.TailCollar Minimality.T24.CollarI2 Minimality.T24.CollarA2
  Minimality.T24.CollarA2S Minimality.T24.CollarWire Minimality.T24.CollarWireG1

theorem collarPosOf {P C L : ℝ} (hC : 0 < C) (hL : 0 < L) (e : P = C * L) : 0 < P := by
  rw [e]; exact mul_pos hC hL

theorem collarNonnegOf {P C L : ℝ} (hC : 0 < C) (hL : 0 ≤ L) (e : P = C * L) : 0 ≤ P := by
  rw [e]; exact mul_nonneg hC.le hL

/-- Strict form of `g5_det_nonneg`. -/
theorem g5_det_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hg5 : F.f 2 (x 3) < F.f 2 (x 6)) :
    let Y := frameY x 1 0 2 6
    0 < (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have h1 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det = -Y 5 2 := by
    dsimp only [Y]; rw [frameY_0 hE, frameY_1, frameY_2 hE]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have hc5 : 0 < Y 5 2 := coord_pos_0 F 5 (Or.inr (Or.inr rfl))
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 2 2 5 0 1 6 3
    (by decide) (by decide) (by decide)
  have hcr' : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det * ⟪F.N 2, x 6 - x 3⟫ =
      (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det * F.f 2 (x 1) := by
    have e1 : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 1 - Y 2]).det =
        (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    have e2 : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 6 - Y 3]).det =
        (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 3]).det := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]; ring
    rw [e1, e2] at hcr; linarith
  have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have h63 : 0 < ⟪F.N 2, x 6 - x 3⟫ := by rw [F.inner_sub]; linarith
  rw [h1] at hcr'
  by_contra hh; push Not at hh
  nlinarith [mul_pos hc5 h63, mul_nonneg_of_nonpos_of_nonpos hh hf1.le]

/-- `g3 > 0` as a determinant sign. -/
theorem g3_det_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hg3 : F.f 6 (x 6) < F.f 6 (x 4)) :
    let Y := frameY x 1 0 2 6
    0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 6]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have hD0 := d235_pos_of_r418 F 0 (by decide)
  simp only at hD0
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 6 2 3 5 0 4 6
    (by decide) (by decide) (by decide)
  have hδ : 0 < ⟪F.N 6, x 4 - x 6⟫ := by rw [F.inner_sub]; linarith
  have hf0 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  by_contra hh; push Not at hh
  nlinarith [mul_pos hδ hD0, mul_nonneg_of_nonpos_of_nonpos hh hf0.le]

/-- `-g6 > 0` as a determinant sign. -/
theorem g6_det_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hg6 : F.f 8 (x 5) < F.f 8 (x 2)) :
    let Y := frameY x 1 0 2 6
    0 < (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 5 - Y 2]).det := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have hD0 := d346_pos F 0 (by decide)
  simp only at hD0
  have e : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 0 - Y 4]).det =
      (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply]; ring
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 8 4 6 3 0 5 2
    (by decide) (by decide) (by decide)
  rw [e] at hcr
  have hδ : ⟪F.N 8, x 5 - x 2⟫ < 0 := by rw [F.inner_sub]; linarith
  have hf0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  by_contra hh; push Not at hh
  nlinarith [mul_neg_of_neg_of_pos hδ hD0, mul_nonneg_of_nonpos_of_nonpos hh hf0.le]

/-- `a3Z - 1 > 0` as a determinant sign. -/
theorem a3Z_det_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hJ : F.f 3 (x 2) < F.f 3 (x 6)) :
    let Y := frameY x 1 0 2 6
    (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 2]).det < 0 := by
  intro Y
  have hE := frameE_det_ne_of_fac F
  have hD1 := d0345_pos F 1 (by decide)
  simp only at hD1
  have hcr := facet_inner_det_eq F hE Y (fun _ => rfl) 3 0 4 5 1 6 2
    (by decide) (by decide) (by decide)
  have hδ : 0 < ⟪F.N 3, x 6 - x 2⟫ := by rw [F.inner_sub]; linarith
  have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  by_contra hh; push Not at hh
  nlinarith [mul_pos hδ hD1, mul_nonneg hh (neg_nonneg.2 hf1.le)]

/-- `1 < b3`, `1 < c3` from `CollarPre'`. -/
theorem b3c3_gt_one {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t) :
    1 < frameY x 1 0 2 6 3 1 ∧ 1 < frameY x 1 0 2 6 3 2 := by
  have hE := frameE_det_ne_of_fac F
  have h3 := frameY_eq_obl hE 3
  refine ⟨?_, ?_⟩
  · have := b3_gt_one F h.hC h.hg1
    have hc := congrArg (fun v => v 1) h3
    simpa using hc.symm ▸ this
  · have := c3_gt_one F h.hC h.hg5.le
    have hc := congrArg (fun v => v 2) h3
    simpa using hc.symm ▸ this

theorem collarFact_b0251 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < c3 - c4*s := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d025_neg F 1 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht (neg_pos.2 hd) (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b0253 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3*c4*s - a4*c3*s + b3*c4*s - b4*c3*s + c3*s - c4*s := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d025_neg F 3 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht (neg_pos.2 hd) (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b0254 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d025_neg F 4 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht (neg_pos.2 hd) (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b0256 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3 - a4*s + b3 - b4*s + c3 - c4*s + s - 1 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d025_neg F 6 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht (neg_pos.2 hd) (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b0341 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < b3*c4 - b4*c3 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d0345_pos F 1 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b0342 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d0345_pos F 2 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b0346 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d0345_pos F 6 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b0451 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < b3*c4 - b4*c3 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d0345_pos F 1 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b0452 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d0345_pos F 2 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b0456 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d0345_pos F 6 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b0351 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < b3*c4*s - b4*c3*s := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d0345_pos F 1 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf (mul_pos hs ht) hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b0352 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3*c4*s - a4*c3*s + b3*c4*s - b4*c3*s + c3*s - c4*s := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d0345_pos F 2 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf (mul_pos hs ht) hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b0356 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < -a3*b4*s + a4*b3*s + b3*c4*s - b3*s - b4*c3*s + b4*s := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d0345_pos F 6 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf (mul_pos hs ht) hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b3451 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < b3*c4*s + b3*c4*t - b3*c4 - b4*c3*s - b4*c3*t + b4*c3 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d0345_pos F 1 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf (mul_pos ht hst) hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b3452 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3*c4*s + a3*c4*t - a3*c4 - a4*c3*s - a4*c3*t + a4*c3 + b3*c4*s + b3*c4*t - b3*c4 - b4*c3*s - b4*c3*t + b4*c3 + c3*s + c3*t - c3 - c4*s - c4*t + c4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d0345_pos F 2 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf (mul_pos ht hst) hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b3456 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < -a3*b4*s - a3*b4*t + a3*b4 + a4*b3*s + a4*b3*t - a4*b3 + b3*c4*s + b3*c4*t - b3*c4 - b3*s - b3*t + b3 - b4*c3*s - b4*c3*t + b4*c3 + b4*s + b4*t - b4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d0345_pos F 6 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf (mul_pos ht hst) hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b0461 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < b4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d046_neg F 1 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf one_pos (neg_pos.2 hd) (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b0462 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a4 + b4 + c4 - 1 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d046_neg F 2 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf one_pos (neg_pos.2 hd) (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b0463 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d046_neg F 3 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf one_pos (neg_pos.2 hd) (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b0465 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d046_neg F 5 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht (neg_pos.2 hd) (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b2350 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3*c4*s - a4*c3*s + b3*c4*s - b4*c3*s + c3*s - c4*s := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d235_pos_of_r418 F 0 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b2351 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3*c4*s - a4*c3*s + c3*s + c3*t - c3 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d235_pos_of_r418 F 1 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b2354 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3*c4*s + a3*c4*t - a3*c4 - a4*c3*s - a4*c3*t + a4*c3 + b3*c4*s + b3*c4*t - b3*c4 - b4*c3*s - b4*c3*t + b4*c3 + c3*s + c3*t - c3 - c4*s - c4*t + c4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d235_pos_of_r418 F 4 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b2356 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d235_pos_of_r418 F 6 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b2360 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3 + b3 + c3 - 1 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d236_pos F 0 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf one_pos hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b2361 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d236_pos F 1 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf one_pos hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b2364 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d236_pos F 4 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf one_pos hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b2365 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3*b4*s + a3*c4*s + a3*t - a3 - a4*b3*s - a4*c3*s + a4*s + b3*s + b3*t - b3 + c3*s + c3*t - c3 - s - t + 1 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d236_pos F 5 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b3460 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < -a3*b4 + a4*b3 + b3*c4 - b3 - b4*c3 + b4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d346_pos F 0 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf one_pos hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b3461 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < -a3*b4 + a4*b3 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d346_pos F 1 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf one_pos hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b3462 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < -a3*b4 - a3*c4 + a3 + a4*b3 + a4*c3 - a4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d346_pos F 2 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf one_pos hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b3465 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < -a3*b4*s - a3*b4*t + a3*b4 + a4*b3*s + a4*b3*t - a4*b3 + b3*c4*s + b3*c4*t - b3*c4 - b3*s - b3*t + b3 - b4*c3*s - b4*c3*t + b4*c3 + b4*s + b4*t - b4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := d346_pos F 5 (by decide)
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_b0123 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < c3 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := coord_pos_0 F 3 (by decide)
  rw [hY] at hd
  simpa [collarPt] using hd

theorem collarFact_b0124 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < c4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := coord_pos_0 F 4 (by decide)
  rw [hY] at hd
  simpa [collarPt] using hd

theorem collarFact_b0125 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < c3 - c4*s := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := coord_pos_0 F 5 (by decide)
  rw [hY] at hd
  exact collarPosOf ht hd (by simp [collarPt]; field_simp)

theorem collarFact_b0163 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < b3 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := coord_pos_1 F 3 (by decide)
  rw [hY] at hd
  simpa [collarPt] using hd

theorem collarFact_b0164 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < b4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := coord_pos_1 F 4 (by decide)
  rw [hY] at hd
  simpa [collarPt] using hd

theorem collarFact_b0165 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < b3 - b4*s := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := coord_pos_1 F 5 (by decide)
  rw [hY] at hd
  exact collarPosOf ht hd (by simp [collarPt]; field_simp)

theorem collarFact_b1263 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := coord_pos_2 F 3 (by decide)
  rw [hY] at hd
  simpa [collarPt] using hd

theorem collarFact_b1264 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := coord_pos_2 F 4 (by decide)
  rw [hY] at hd
  simpa [collarPt] using hd

theorem collarFact_b1265 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3 - a4*s + s + t - 1 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := coord_pos_2 F 5 (by decide)
  rw [hY] at hd
  exact collarPosOf ht hd (by simp [collarPt]; field_simp; ring)

theorem collarFact_s {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < s := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  exact hs

theorem collarFact_t {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < t := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  exact ht

theorem collarFact_t_sub_one {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < t - 1 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have := t_gt_one F hCb hs ht hx3 hg1 hg3.le (Or.inr hg3)
  linarith

theorem collarFact_s_add_t_sub_one {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < s + t - 1 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  exact hst

theorem collarFact_b3_sub_one {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < b3 - 1 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have := (b3c3_gt_one ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩).1
  rw [hY] at this; simp [collarPt] at this; linarith

theorem collarFact_c3_sub_one {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < c3 - 1 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have := (b3c3_gt_one ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩).2
  rw [hY] at this; simp [collarPt] at this; linarith

theorem collarFact_b3_add_c3_sub_one {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < b3 + c3 - 1 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have := b3c3_gt_one ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩
  rw [hY] at this; simp [collarPt] at this; linarith

theorem collarFact_c4_sub_one {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < c4 - 1 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have := c4_gt_one_collar F ht hx3 hg3 hg5 hg6
  rw [hY] at this; simp [collarPt] at this; linarith

theorem collarFact_c3t_c4s {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < c3*t - c3 + c4*s := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have h1 := (b3c3_gt_one ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩).2
  have h2 := c4_gt_one_collar F ht hx3 hg3 hg5 hg6
  have h3 := t_gt_one F hCb hs ht hx3 hg1 hg3.le (Or.inr hg3)
  rw [hY] at h1 h2; simp [collarPt] at h1 h2
  nlinarith [mul_pos (show 0 < c3 by linarith) (show 0 < t - 1 by linarith), mul_pos hs (show 0 < c4 by linarith)]

theorem collarFact_g1 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 ≤ -a3*b4 + a4*b3 - a4 + b3*c4 - b3 - b4*c3 - c4 + 1 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := g1_det_nonneg F hg1
  simp only at hd
  rw [hY] at hd
  exact collarNonnegOf one_pos hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_g3 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3*b4*s - a3*c4*t + a3*c4 + a3*t - a3 - a4*b3*s + a4*c3*t - a4*c3 + a4*s - b3*c4*s - b3*c4*t + b3*c4 + b3*s + b3*t - b3 + b4*c3*s + b4*c3*t - b4*c3 + c4*s + c4*t - c4 - s - t + 1 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := g3_det_pos F hg3
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_g5 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < a3*c4*s - a3 - a4*c3*s + a4*s + b3*c4*s - b3 - b4*c3*s + b4*s + c3*s - c3 - s + 1 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := g5_det_pos F hg5
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_neg_g6 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 < -a3*b4*s + a3*b4 + a3*c4*t - a3*t + a4*b3*s - a4*b3 - a4*c3*t + a4*t + b3*c4*s + b3*c4*t - b3*c4 - b3*s - b3*t + b3 - b4*c3*s - b4*c3*t + b4*c3 + b4*s + b4*t - b4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := g6_det_pos F hg6
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht hd (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_PhiA {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 ≤ -a3*b4*c3 - a3*c3*c4 + a3*c4 + a4*b3*c3 + a4*c3^2 - a4*c3 - b3*c3 + b3*c4 - c3^2 + c3*c4 + c3 - c4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  rw [hY] at hPhiA
  exact collarNonnegOf ht hPhiA (by simp only [PhiA, collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_PhiB {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) :
    0 ≤ a3*b3*b4 + a3*b3*c4 - a3*b4 - a4*b3^2 - a4*b3*c3 + a4*b3 + b3^2 - b3*b4 + b3*c3 - b3 - b4*c3 + b4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  rw [hY] at hPhiB
  exact collarNonnegOf ht hPhiB (by simp only [PhiB, collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

theorem collarFact_a3Z_sub_one {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CollarPre' F s t)
    {a3 b3 c3 a4 b4 c4 : ℝ} (hY : frameY x 1 0 2 6 = collarPt a3 b3 c3 a4 b4 c4 s t) (hJ : F.f 3 (x 2) < F.f 3 (x 6)) :
    0 < a3*b4 + a3*c4 - a4*b3 - a4*c3 + b3 - b4 + c3 - c4 := by
  obtain ⟨hCb, hs, ht, hx3, hg1, hg3, hg5, hg6, hPhiA, hPhiB⟩ := h
  have hst : 0 < s + t - 1 := s_add_t_gt_one F hx3
  have hY' : ∀ i, frameY x 1 0 2 6 i = collarPt a3 b3 c3 a4 b4 c4 s t i := fun i => by rw [hY]
  have hd := a3Z_det_neg F hJ
  simp only at hd
  rw [hY] at hd
  exact collarPosOf ht (neg_pos.2 hd) (by simp only [collarPt, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; field_simp; ring)

end Minimality.T24.CollarFacts
