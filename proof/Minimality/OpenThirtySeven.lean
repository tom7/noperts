/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenThirtySix
public import Minimality.TailFacetTieZ
public import Minimality.OffBandT2Res12
public import Minimality.TailFacetTieWeak
public import Minimality.OffBandT2Res13
public import Minimality.TailFacetTieE04

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenThirtySeven

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v37: v36 with the r = 1 facet tie's corner z0 = z2 closed by the W view (Wexpr < 0) and the L7 view
(Wexpr >= 0, t >= 1 or z3 < z5 along v7, N1 facing): `TailFacetTieZ.TailFacetTieW63Open''''` (s688 / s696). -/
theorem not_hole24_of_open37 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : TailFacetTieZ.TailFacetTieW63Open'''' ∧
      TailResidueU47Lex.TailResidueRU47' ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenThirtySix.not_hole24_of_open36
    ⟨TailFacetTieZ.W63Open'''_of hT, hR, hQ, hW, hC0, hHd⟩ hN hH

end Minimality.OpenThirtySeven
