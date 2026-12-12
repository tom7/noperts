/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenTwentyEight
public import Minimality.OffBandT2Res12

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenTwentyNine

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v29: v28 with the X = 0 edge of the off-band tie reduced to `Q45HalfPred ∧ branch 1 ∧ N_z < 0`
(`OffBandT2Res12.OffBandT2Residual12`; `residual11_of_residual12`). -/
theorem not_hole24_of_open29 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OffBandT2Res12.OffBandT2Residual12 ∧ TailFacetTieW63Open ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hE, hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenTwentyEight.not_hole24_of_open28
    ⟨OffBandT2Res12.residual11_of_residual12 hE, hT, hR, hQ, hW, hC0, hHd⟩ hN hH

end Minimality.OpenTwentyNine
