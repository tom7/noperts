/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenTwelve
public import Minimality.OffBandSeamTie

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OpenThirteen

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute
  Minimality.SeamRoute2 Minimality.T24.ResidueRows Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.SeamRoute4 Minimality.Seam311 Minimality.Seam316 Minimality.T24.A1
  Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.SeamRoute5
  Minimality.SeamRoute6 Minimality.Seam341 Minimality.Seam353 Minimality.Seam356
  Minimality.Seam330 Minimality.Seam337 Minimality.Seam358 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamView32 Minimality.SeamView32Frame
  Minimality.SeamView32One Minimality.SeamGeView32 Minimality.SeamUniform Minimality.SeamAFull
  Minimality.SeamT1Neg Minimality.SeamT1Pos Minimality.SeamT1NegS
  Minimality.T24.SeamCarve Minimality.T24.Corner Minimality.T24.Stmt Minimality.MidG0SeamT1
  Minimality.MidG0SeamT1B
  Minimality.SeamT1Wire Minimality.TailWire Minimality.T24.ResidueRows Minimality.T24.Z0 Minimality.CoverOB1
  Minimality.TailSplit Minimality.TailK2Wire Minimality.TailClassA Minimality.TailK2Close Minimality.T24.Corner
  Minimality.T24.Sym Minimality.TailMirror Minimality.TailLam2Split Minimality.TailTies Minimality.OpenSeven Minimality.HeadOpen
  Minimality.TailClassALits Minimality.TailClassC2 Minimality.TailLam2Neg Minimality.HeadMirror Minimality.T24.ChamberAssembly Minimality.T24.Sym Minimality.HeadMirrorMid
  Minimality.HeadSelf Minimality.HeadSelf2 Minimality.OpenTwelve
  Minimality.OffBandWlog Minimality.OffBandSeamTie

/-- `OpenTwelve.not_hole24_of_open12` with `OpenSeven.TailClassBOffBandOpen` replaced by
`OffBandWlog.OffBandHalf`, discharged via `OffBandWlog.offBand_of_L` and
`OffBandSeamTie.offBandSeamTie_of`. -/
theorem not_hole24_of_open13 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OpenSeven.SeamT1GeNeg' ∧
      OffBandWlog.OffBandHalf ∧ TailFacetTieW63Open ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailLam2Split.TailResidueRZeroCoreOpen ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hSeam, hHalf, hT, hR, hQ, hR0, hC0, hHd⟩ := hopen
  have hOff : OpenSeven.TailClassBOffBandOpen :=
    OffBandWlog.offBand_of_L (OffBandWlog.offBandL_of hHalf (OffBandSeamTie.offBandSeamTie_of hSeam))
  exact OpenTwelve.not_hole24_of_open12
    ⟨hSeam, hOff, hT, hR, hQ, hR0, hC0, hHd⟩ hN hH

end Minimality.OpenThirteen
