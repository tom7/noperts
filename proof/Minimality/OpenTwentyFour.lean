/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenTwentyThree
public import Minimality.OffBandT2Res7

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenTwentyFour

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v24: v23 with the off-band tie's two Q45 pieces closed by the edge-25 lex view
(`OffBandT2Edge25`) off the f4 tie and off `J52Tie` (`OffBandT2Res7.OffBandT2Residual7`;
`residual6_of_residual7`). -/
theorem not_hole24_of_open24 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OffBandT2Res7.OffBandT2Residual7 ∧ TailFacetTieW63Open ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hE, hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenTwentyThree.not_hole24_of_open23
    ⟨OffBandT2Res7.residual6_of_residual7 hE, hT, hR, hQ, hW, hC0, hHd⟩ hN hH

end Minimality.OpenTwentyFour
