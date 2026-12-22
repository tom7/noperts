module

public import Minimality.SeamView32Frame

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.SeamView32One

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.MidQuad
  Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly
  Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0 Minimality.MidG0Seam
  Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.EdgeTieBridge
  Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2 Minimality.T24.ResidueRows
  Minimality.TailFlipFacet Minimality.SeamRoute3 Minimality.Seam311 Minimality.Seam316
  Minimality.T24.A1 Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.Seam341
  Minimality.Seam353 Minimality.Seam356 Minimality.Seam337 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamView32 Minimality.SeamView32Frame

/-- (2) `f56` from the seam equality `h5` and `h60`. -/
theorem f56_of_h5_h60 {x : Fin 7 → ℝ³}
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) :
    0 < ⟪x 6 - x 5, x 2 - x 3⟫ := by
  rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_right, inner_sub_left]; linarith

/-- (3) `1 - s B > 0` on the seam: `det3 (x6-x2) (x0-x6) (x5-x0) = Dv (1 - s B) = Delta (d+e+f-1)`. -/
theorem one_sub_sB_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {B A s t : ℝ}
    (C : Coord x B A s t) (hD : 0 < Delta x) (hDv : 0 < Dv x) : 0 < 1 - s * B := by
  have hFD := fd_of F C.h3
  have e1 := det_vb C 6 2 0 6 5 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have e2 := Minimality.SeamRoute2.det3_frame
    (cvf (frameY x 1 0 2 6 4 0) (frameY x 1 0 2 6 4 1) (frameY x 1 0 2 6 4 2)
      (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) s t)
    (cvf_dec (frame_decomp209 (frameE_det_ne F) 4) (frame_decomp209 (frameE_det_ne F) 5) C.h3)
    6 2 0 6 5 0
  have c6 := hFD.c6
  have e3 : det3 (x 6 - x 2) (x 0 - x 6) (x 5 - x 0) = Delta x *
      (frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 1 + frameY x 1 0 2 6 5 2 - 1) := by
    rw [e2]; congr 1; simp [cvf]; ring
  have e4 : det3 (x 6 - x 2) (x 0 - x 6) (x 5 - x 0) = Dv x * (1 - s * B) := by
    rw [e1]; congr 1; simp [cfx]; try ring
  have : 0 < Dv x * (1 - s * B) := by
    rw [← e4, e3]; exact mul_pos hD (by linarith)
  exact (mul_pos_iff_of_pos_left hDv).1 this

/-! ### Satisfiability -/

end Minimality.SeamView32One
