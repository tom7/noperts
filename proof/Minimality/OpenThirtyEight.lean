/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenThirtySeven
public import Minimality.TailFacetTieRes
public import Minimality.OffBandT2Res12
public import Minimality.TailFacetTieWeak
public import Minimality.OffBandT2Res13
public import Minimality.TailFacetTieE04

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenThirtyEight

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v38: v37 with the r = 1 facet tie narrowed to `TailFacetTieRes.TailFacetTieW63Open6`: the Z corner (OB1 corner or
the c5 = 1 tie), c <= 1, or (0 <= N6·d ∧ f8 x5 < f8 x2) (N7 tie, a = 1 tie, Z t < 1 closed; s699 / s704). -/
theorem not_hole24_of_open38 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : TailFacetTieRes.TailFacetTieW63Open6 ∧
      TailResidueU47Lex.TailResidueRU47' ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenThirtySeven.not_hole24_of_open37
    ⟨TailFacetTieRes.W63Open4_of6 hT, hR, hQ, hW, hC0, hHd⟩ hN hH

end Minimality.OpenThirtyEight
