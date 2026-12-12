/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenThirtyThree
public import Minimality.TailResidueU47Lex
public import Minimality.OffBandT2Res12
public import Minimality.TailFacetTieWeak
public import Minimality.OffBandT2Res13
public import Minimality.TailFacetTieE04

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenThirtyFive

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v35: v34 with the residue-R u47 side disjuncts closed (facings 012 / 025 / 235 from Tail, pattern B by R4,
single ties by the lex tie-break along the 046 wall): `TailResidueU47Lex.TailResidueRU47'` (lex pattern A or a double tie;
s684 / s690). -/
theorem not_hole24_of_open35 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : TailFacetTieE04.TailFacetTieW63Open'' ∧
      TailResidueU47Lex.TailResidueRU47' ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenThirtyThree.not_hole24_of_open33
    ⟨hT, TailResidueU47Lex.residueRU47_of' hR, hQ, hW, hC0, hHd⟩ hN hH

end Minimality.OpenThirtyFive
