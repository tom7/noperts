module

public import Minimality.TailClassA
public import Minimality.SeamRouteFrame

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Minimality.TailClassALits

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.TailK1Facts Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.TailK2Facts Minimality.TailK2Close Minimality.TailK2Close2 Minimality.TailSplit
  Minimality.TailWire Minimality.T24.TailCerts Minimality.TailFlipFacet Minimality.TailRowsC
  Minimality.MidAssembly Minimality.TailK2Wire
  Minimality.TailK1cClose Minimality.T24.M4 Minimality.K02General Minimality.EdgeTieBridge
  Minimality.SeamRowK02 Minimality.TailK1aClose Minimality.TailClassA

theorem e3_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) ∧ Y 3 1 = s * Y 4 1 + t * Y 5 1 ∧
      Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
  have e3 := H.hx3
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun e3 0; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith
  · have := congrFun e3 1; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith
  · have := congrFun e3 2; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith

set_option hygiene false in
macro "chkA" : tactic => `(tactic| (
  simp only [aD, dD, cK, eD, LamD, DelG, WDG, Xc, wBv, cr36,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    H.hY0, H.hY1, H.hY2, H.hY6, e30, e31, e32]
  ring))

private theorem wdg_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hq1 : 1 < Y 3 1) :
    0 < WDG Y := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have c3 : cK Y 3 < 0 := H.c3
  have c6 : cK Y 6 < 0 := H.c6
  have key : WDG Y = -cK Y 3 + (-cK Y 6) * (Y 3 1 - 1) := by chkA
  rw [key]; nlinarith [mul_pos (neg_pos.2 c6) (sub_pos.2 hq1)]

theorem hXi_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hq1 : 1 < Y 3 1) :
    0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have e : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det = WDG Y := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, WDG]
    simp; ring
  rw [e]; exact wdg_pos H hq1

theorem hLam_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hL : 0 ≤ LamD Y) :
    0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have e : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det = LamD Y := by
    simp only [LamD, aD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6, e30, e31, e32]
    ring
  rw [e]; exact hL

theorem hOm1_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hq1 : 1 < Y 3 1)
    (hL : 0 ≤ LamD Y) :
    0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have a1 : 0 < aD Y 1 := H.a1
  have a2 : 0 < aD Y 2 := H.a2
  have d5 : 0 < dD Y 5 := H.d5
  have f1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det * (-1) := H.f1
  have key : aD Y 2 * (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
      LamD Y * ((Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det * (-1))
        + aD Y 1 * dD Y 5 * (Y 3 1 - 1) := by
    simp only [aD, dD, LamD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6, e30, e31, e32]
    ring
  refine pos_of_mul_pos_right ?_ a2.le
  rw [key]
  nlinarith [mul_nonneg hL f1.le, mul_pos (mul_pos a1 d5) (sub_pos.2 hq1)]

private theorem xc_pos' {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hq1 : 1 < Y 3 1)
    (hr1 : Y 3 2 < 1) : 0 < Xc Y := Xc_pos H hq1 hr1 (wdg_pos H hq1)

theorem hDel_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hq1 : 1 < Y 3 1)
    (hr1 : Y 3 2 < 1)
    (hg : Y 4 1 * (Y 3 0 + Y 3 2) - (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1) < 0) : 0 < DelG Y := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have hX := xc_pos' H hq1 hr1
  have e0 : 0 < eD Y 0 := H.e0
  have c3 : cK Y 3 < 0 := H.c3
  have key : DelG Y = Xc Y * (-(Y 4 1 * (Y 3 0 + Y 3 2) - (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1)))
      + eD Y 0 * (-cK Y 3) := by chkA
  rw [key]
  nlinarith [mul_pos hX (neg_pos.2 hg), mul_pos e0 (neg_pos.2 c3)]

theorem k4_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hq1 : 1 < Y 3 1)
    (hL : 0 ≤ LamD Y) : 0 < dD Y 0 - dD Y 4 := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have d0 : 0 < dD Y 0 := H.d0
  have key : Y 3 1 * (dD Y 0 - dD Y 4) = t * LamD Y + Y 4 1 * dD Y 0 := by chkA
  refine pos_of_mul_pos_right ?_ (by linarith [H.p31] : (0:ℝ) ≤ Y 3 1)
  rw [key]
  nlinarith [mul_nonneg H.ht.le hL, mul_pos H.p41 d0]

theorem h5_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hq1 : 1 < Y 3 1)
    (hr1 : Y 3 2 < 1) : 0 < dD Y 0 - dD Y 5 := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have hX := xc_pos' H hq1 hr1
  have a6 : 0 < aD Y 6 := H.a6
  have key : dD Y 0 - dD Y 5 = Xc Y + s * aD Y 6 := by chkA
  rw [key]; nlinarith [mul_pos H.hs a6]

theorem hc_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hq1 : 1 < Y 3 1)
    (hr1 : Y 3 2 < 1) : 0 < cK Y 3 - cK Y 6 := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have hX := xc_pos' H hq1 hr1
  have key : cK Y 3 - cK Y 6 = Xc Y := by chkA
  rw [key]; exact hX

theorem hN_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hg : Y 4 1 * (Y 3 0 + Y 3 2) - (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1) < 0) :
    0 ≤ (Y 3 1 - 1) * (Y 4 2 - Y 3 2) - Y 3 2 * (Y 4 1 - Y 3 1) := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have a1 : 0 < aD Y 1 := H.a1
  have a2 : 0 < aD Y 2 := H.a2
  have a6 : 0 < aD Y 6 := H.a6
  have b5 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det < 0 := H.b5
  have key : aD Y 6 * ((Y 3 1 - 1) * (Y 4 2 - Y 3 2) - Y 3 2 * (Y 4 1 - Y 3 1)) =
      aD Y 1 * (-(Y 4 1 * (Y 3 0 + Y 3 2) - (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1)))
      + aD Y 2 * Y 4 1 + (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det) * Y 3 2 := by
    simp only [aD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6, e30, e31, e32]
    ring
  have : 0 ≤ aD Y 6 * ((Y 3 1 - 1) * (Y 4 2 - Y 3 2) - Y 3 2 * (Y 4 1 - Y 3 1)) := by
    rw [key]
    nlinarith [mul_pos a1 (neg_pos.2 hg), mul_pos a2 H.p41, mul_pos (neg_pos.2 b5) H.p32]
  exact nonneg_of_mul_nonneg_right this a6

theorem pA0_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    0 < cr36 (Y 3 - Y 6) (Y 4 - Y 3) (Y 2 - Y 3) := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have d4 : 0 < dD Y 4 := H.d4
  have key : cr36 (Y 3 - Y 6) (Y 4 - Y 3) (Y 2 - Y 3) = dD Y 4 := by chkA
  rw [key]; exact d4

private theorem pAj0_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr1 : Y 3 2 < 1)
    (hnD : Y 4 0 * (1 - Y 3 2) - Y 3 0 * (1 - Y 4 2) < 0) :
    cr36 (Y 3 - Y 6) (Y 4 - Y 3) (Y 0 - Y 2) < 0 := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have d0 : 0 < dD Y 0 := H.d0
  have d1 : 0 < dD Y 1 := H.d1
  have d4 : 0 < dD Y 4 := H.d4
  have key : dD Y 1 * (-cr36 (Y 3 - Y 6) (Y 4 - Y 3) (Y 0 - Y 2)) =
      dD Y 0 * (-(Y 4 0 * (1 - Y 3 2) - Y 3 0 * (1 - Y 4 2))) + dD Y 4 * (1 - Y 3 2) := by chkA
  have : 0 < dD Y 1 * (-cr36 (Y 3 - Y 6) (Y 4 - Y 3) (Y 0 - Y 2)) := by
    rw [key]; nlinarith [mul_pos d0 (neg_pos.2 hnD), mul_pos d4 (sub_pos.2 hr1)]
  have := pos_of_mul_pos_right this d1.le
  linarith

theorem pB0_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    0 < cr36 (Y 3 - Y 6) (Y 0 - Y 4) (Y 2 - Y 4) := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have a2 : 0 < aD Y 2 := H.a2
  have b2 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det < 0 := H.b2
  have key : cr36 (Y 3 - Y 6) (Y 0 - Y 4) (Y 2 - Y 4) =
      -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det + t * aD Y 2 := by
    simp only [aD, cr36, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6, e30, e31, e32]
    ring
  rw [key]; nlinarith [mul_pos H.ht a2]

private theorem pBj1_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hA4 : 1 < Y 4 0 + Y 4 2)
    (hr1 : Y 3 2 < 1) (hnD : Y 4 0 * (1 - Y 3 2) - Y 3 0 * (1 - Y 4 2) < 0) :
    cr36 (Y 3 - Y 6) (Y 0 - Y 4) (Y 1 - Y 2) < 0 := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have d1 : 0 < dD Y 1 := H.d1
  have key : Y 4 0 * (-cr36 (Y 3 - Y 6) (Y 0 - Y 4) (Y 1 - Y 2)) =
      Y 4 2 * (-(Y 4 0 * (1 - Y 3 2) - Y 3 0 * (1 - Y 4 2)))
      + Y 4 0 * (Y 4 0 + Y 4 2 - 1) * (1 - Y 3 2) + (Y 4 0 + Y 4 2 - 1) * Y 4 2 * dD Y 1 := by chkA
  have hac : 0 < Y 4 0 + Y 4 2 - 1 := by linarith
  have : 0 < Y 4 0 * (-cr36 (Y 3 - Y 6) (Y 0 - Y 4) (Y 1 - Y 2)) := by
    rw [key]
    nlinarith [mul_pos H.p42 (neg_pos.2 hnD), mul_pos (mul_pos H.p40 hac) (sub_pos.2 hr1),
      mul_pos (mul_pos hac H.p42) d1]
  have := pos_of_mul_pos_right this H.p40.le
  linarith

theorem pBj3_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hq1 : 1 < Y 3 1)
    (hL : 0 ≤ LamD Y) : cr36 (Y 3 - Y 6) (Y 0 - Y 4) (Y 3 - Y 2) < 0 := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have key : cr36 (Y 3 - Y 6) (Y 0 - Y 4) (Y 3 - Y 2) = -(dD Y 0 - dD Y 4) := by chkA
  rw [key]; linarith [k4_pos H hq1 hL]

private theorem classALits_of {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hA : ClassA x F) (hL : 0 ≤ LamD (Yf x)) : ClassALits (Yf x) := by
  have H : Facts (Yf x) s t := C.facts
  have hr1 : Yf x 3 2 < 1 := (facA_iff F).1 hA.facing0
  have hnD : Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) < 0 := by
    have := hA.hD; rwa [Dcls_eq H] at this
  have hg : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) < 0 := by
    have := C.hg; rwa [Minimality.SeamRoute3.gdet_eq F C.hs C.ht C.hx3] at this
  have hq1 := C.hq1
  have k4 := k4_pos H hq1 hL
  have k5 := h5_pos H hq1 hr1
  have kc := hc_pos H hq1 hr1
  exact
    { hXi := hXi_of H hq1
      hLam := hLam_of H hL
      hOm1 := hOm1_of H hq1 hL
      hDel := hDel_of H hq1 hr1 hg
      h4 := by linarith
      h5 := by linarith
      hc := by linarith
      hN := hN_of H hg
      pA0 := pA0_of H
      pAj0 := pAj0_of H hr1 hnD
      pB0 := pB0_of H
      pBj1 := pBj1_of H C.hA4 hr1 hnD
      pBj3 := pBj3_of H hq1 hL }

theorem hasInwardMotion_tailA' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hA : ClassA x F) (hL : 0 ≤ LamD (Yf x)) :
    HasInwardMotion (Finset.univ.image x) :=
  hasInwardMotion_tailA C hA (classALits_of C hA hL)

end Minimality.TailClassALits
