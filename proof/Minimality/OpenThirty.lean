/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenTwentyNine
public import Minimality.OffBandT2Res12
public import Minimality.TailFacetTieWeak

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenThirty

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v30: v29 with the r = 1 facet tie reduced to the tie-04 configuration with no closing sector
(`TailFacetTieWeak.TailFacetTieW63Open'`, W63Tie dropped; `c3eq1_closed_weak`, s668 / s671). -/
theorem not_hole24_of_open30 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OffBandT2Res12.OffBandT2Residual12 ∧ TailFacetTieWeak.TailFacetTieW63Open' ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hE, hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenTwentyNine.not_hole24_of_open29
    ⟨hE, TailFacetTieWeak.W63Open_of hT, hR, hQ, hW, hC0, hHd⟩ hN hH

end Minimality.OpenThirty
