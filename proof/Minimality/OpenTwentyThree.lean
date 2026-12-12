/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenTwentyTwo
public import Minimality.OffBandT2Res6

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenTwentyThree

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v23: v22 with the off-band tie's Q45-half branch reduced to two pieces (`ResB2T` and the adjacent S2
pair of `ResJ0b` with the J0 tilt failing), the S3 cell closed by `c1 < 1` (`OffBandT2Res6.OffBandT2Residual6`;
`residual5_of_residual6`). -/
theorem not_hole24_of_open23 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OffBandT2Res6.OffBandT2Residual6 ∧ TailFacetTieW63Open ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hE, hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenTwentyTwo.not_hole24_of_open22
    ⟨OffBandT2Res6.residual5_of_residual6 hE, hT, hR, hQ, hW, hC0, hHd⟩ hN hH

end Minimality.OpenTwentyThree
