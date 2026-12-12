/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenSixteen
public import Minimality.OffBandT2Res3

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenTwenty

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v20: v19 with the off-band tie's certificate statement weakened by `¬ IsRupert`
(`OffBandT2Res3.OffBandT2Residual3`); `OffBandT2Residual2` (v19) is false as stated (s608, exact T2 counterexample
metrics that are Rupert by other cells). -/
theorem not_hole24_of_open20 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OffBandT2Res3.OffBandT2Residual3 ∧ TailFacetTieW63Open ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hE, hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenSixteen.not_hole24_of_open16
    ⟨OffBandT2Res3.offBandETieLow_of_residual3 hE, hT, hR, hQ, hW, hC0, hHd⟩ hN hH

end Minimality.OpenTwenty
