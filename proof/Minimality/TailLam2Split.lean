module

public import Minimality.TailTies
public import Minimality.TailSplit
public import Minimality.TailK1cTies
public import Minimality.TailK2Facts
public import Minimality.TailK2Wire
public import Minimality.RowC01234N
public import Minimality.TailLamPos
public import Minimality.TailRowsC
public import Minimality.TailK1aClose
public import Minimality.SeamT1Pos
public import Minimality.HeadLeafR
public import Minimality.RDispatch24
public import Minimality.Type24Regions
public import Minimality.TailK2Closed
public import Minimality.TailLam2Neg
public import Minimality.TailClassALits
public import Minimality.HeadOpen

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
  Minimality.TailFlipFacet Minimality.SeamRoute3 Minimality.Seam311 Minimality.Seam316
  Minimality.T24.A1 Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.Seam341
  Minimality.Seam353 Minimality.Seam356 Minimality.Seam337 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamView32 Minimality.SeamView32Frame Minimality.SeamView32One
  Minimality.SeamGeView32 Minimality.SeamUniform Minimality.SeamT1Neg Minimality.SeamT1Pos
  Minimality.SeamT1NegS Minimality.T24.SeamCarve Minimality.T24.Corner Minimality.T24.Stmt
  Minimality.MidG0SeamT1 Minimality.MidG0SeamT1B Minimality.SeamT1Wire Minimality.TailWire
  Minimality.T24.ResidueRows Minimality.T24.Z0 Minimality.CoverOB1 Minimality.TailSplit
  Minimality.TailK2Wire Minimality.TailClassA Minimality.TailK2Close Minimality.T24.Corner
  Minimality.TailTies Minimality.TailFlipFacet

/-- The Lam2 quantity of `tail_lam2_neg_rupert`. -/
noncomputable def Lam2 (x : Fin 7 → ℝ³) : ℝ :=
  (1 - Yf x 3 2) * aD (Yf x) 2 + Yf x 3 2 * aD (Yf x) 6

theorem lam2_neg_close {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hL2 : Lam2 x < 0) : IsRupert (univ.image x) :=
  Minimality.TailLam2Neg.tail_lam2_neg_rupert F C.hs C.ht C.hx3
    (T24.TailCerts.frameE_det_ne_of_fac F) hL2 C.hnf

end Minimality.TailLam2Split
