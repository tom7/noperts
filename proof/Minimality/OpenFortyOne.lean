/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenForty
public import Minimality.TailCornerAP3
public import Minimality.OffBandT2Res12
public import Minimality.TailFacetTieWeak
public import Minimality.OffBandT2Res13
public import Minimality.TailFacetTieE04

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFortyOne

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v41: v40 with the a = p corner core `TailDclsZeroCornerCoreOpen` reduced (Hydrogen HT203 / HT204,
`TailCornerAP2` / `TailCornerAP3`) to `TailDclsZeroCornerQ45Open` (p > 1) and the explicit-T3-witness residual
`TailDclsZeroCornerT3Resid3Open` (fitted multiplier family; 1 / 20000 sampled shapes left). -/
theorem not_hole24_of_open41 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : TailFacetTieZ8.TailFacetTieW63Open8 ∧
      TailResidueU47Lex.TailResidueRU47' ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧
      (TailCornerAP2.TailDclsZeroCornerQ45Open ∧ TailCornerAP3.TailDclsZeroCornerT3Resid3Open) ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenForty.not_hole24_of_open40
    ⟨hT, hR, hQ, hW, TailCornerAP3.tailDclsZeroCornerCore_of_open3 hC0.1 hC0.2, hHd⟩ hN hH

end Minimality.OpenFortyOne
