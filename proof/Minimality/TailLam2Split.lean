module

public import MathlibSubset
public import Minimality.TailClassALits
public import Minimality.TailK1aZ16Base
public import Minimality.TailK2Closed

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.TailLam2Split

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.MidQuad
  Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly
  Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0 Minimality.MidG0Seam
  Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.EdgeTieBridge
  Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2 Minimality.T24.ResidueRows
  Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.T24.A1 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamView32 Minimality.SeamView32Frame Minimality.SeamView32One
  Minimality.SeamGeView32 Minimality.SeamUniform Minimality.SeamT1Neg Minimality.T24.Corner Minimality.T24.Stmt Minimality.TailWire
  Minimality.T24.ResidueRows Minimality.T24.Z0 Minimality.CoverOB1 Minimality.TailSplit
  Minimality.TailK2Wire Minimality.TailClassA Minimality.TailK2Close Minimality.T24.Corner Minimality.TailFlipFacet

/-- The Lam2 quantity of `tail_lam2_neg_rupert`. -/
noncomputable def Lam2 (x : Fin 7 → ℝ³) : ℝ :=
  (1 - Yf x 3 2) * aD (Yf x) 2 + Yf x 3 2 * aD (Yf x) 6

theorem lam2_neg_close {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hL2 : Lam2 x < 0) : IsRupert (univ.image x) :=
  Minimality.TailLam2Neg.tail_lam2_neg_rupert F C.hs C.ht C.hx3
    (T24.TailCerts.frameE_det_ne_of_fac F) hL2 C.hnf

end Minimality.TailLam2Split
