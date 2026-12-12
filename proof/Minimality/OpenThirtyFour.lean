/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenThirtyThree
public import Minimality.TailResidueU47
public import Minimality.OffBandT2Res12
public import Minimality.TailFacetTieWeak
public import Minimality.OffBandT2Res13
public import Minimality.TailFacetTieE04

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenThirtyFour

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v34: v33 with the class-C residue R reduced to the u47-open set (`TailResidueU47.TailResidueRU47`:
the 046 / 236 facet-pair line u47 at the end of the 0536 wall, from `holeLeaf_c0536E`; s677 / s680). -/
theorem not_hole24_of_open34 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : TailFacetTieE04.TailFacetTieW63Open'' ∧
      TailResidueU47.TailResidueRU47 ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenThirtyThree.not_hole24_of_open33
    ⟨hT, TailResidueU47.residueR_of_u47 hR, hQ, hW, hC0, hHd⟩ hN hH

end Minimality.OpenThirtyFour
