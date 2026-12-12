/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenThirtyEight
public import Minimality.TailFacetTieTau
public import Minimality.OffBandT2Res12
public import Minimality.TailFacetTieWeak
public import Minimality.OffBandT2Res13
public import Minimality.TailFacetTieE04

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenThirtyNine

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v39: v38 with the r = 1 facet tie narrowed to `TailFacetTieTau.TailFacetTieW63Open7`: the Z corner or c <= 1
(the disjunct 0 <= N6·d ∧ f8 x5 < f8 x2 is empty by `TailTauPos.sigma_nonpos_of_tail`; s705 / s711). -/
theorem not_hole24_of_open39 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : TailFacetTieTau.TailFacetTieW63Open7 ∧
      TailResidueU47Lex.TailResidueRU47' ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenThirtyEight.not_hole24_of_open38
    ⟨TailFacetTieTau.W63Open6_of7 hT, hR, hQ, hW, hC0, hHd⟩ hN hH

end Minimality.OpenThirtyNine
