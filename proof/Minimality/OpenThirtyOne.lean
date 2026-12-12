/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenThirty
public import Minimality.OffBandT2Res12
public import Minimality.TailFacetTieWeak
public import Minimality.OffBandT2Res13

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenThirtyOne

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v31: v30 with the last off-band-tie piece closed by the triangle-normal views V234 / V356 above
explicit thresholds (`OffBandT2Res13.OffBandT2Residual13`; `residual12_of_residual13`; s669 / s670 / s674). -/
theorem not_hole24_of_open31 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OffBandT2Res13.OffBandT2Residual13 ∧ TailFacetTieWeak.TailFacetTieW63Open' ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hE, hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenThirty.not_hole24_of_open30
    ⟨OffBandT2Res13.residual12_of_residual13 hE, hT, hR, hQ, hW, hC0, hHd⟩ hN hH

end Minimality.OpenThirtyOne
