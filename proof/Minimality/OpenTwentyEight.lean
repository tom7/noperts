/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenTwentySeven
public import Minimality.OffBandT2Res11

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenTwentyEight

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v28: v27 with the Q45 branch of the off-band tie closed (the f4 tie forces kOm = 0; J52Tie off it
forces J0TiltOK) (`OffBandT2Res11.OffBandT2Residual11`; `residual10_of_residual11`). -/
theorem not_hole24_of_open28 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OffBandT2Res11.OffBandT2Residual11 ∧ TailFacetTieW63Open ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hE, hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenTwentySeven.not_hole24_of_open27
    ⟨OffBandT2Res11.residual10_of_residual11 hE, hT, hR, hQ, hW, hC0, hHd⟩ hN hH

end Minimality.OpenTwentyEight
