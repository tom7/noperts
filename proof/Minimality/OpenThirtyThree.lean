/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenThirtyTwo
public import Minimality.OffBandT2X0Corner
public import Minimality.OffBandT2Res12
public import Minimality.TailFacetTieWeak
public import Minimality.OffBandT2Res13
public import Minimality.TailFacetTieE04

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenThirtyThree

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v33: six pieces.  The off-band tie T2 is closed: its last piece, the X = 0 stratum, is Rupert at
every ρ by the Corner Slide lemmas at the cube corners x4 / x5 (`OffBandT2X0Corner.residual13_holds`; Fable w679, s682). -/
theorem not_hole24_of_open33 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : TailFacetTieE04.TailFacetTieW63Open'' ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenThirtyTwo.not_hole24_of_open32
    ⟨OffBandT2X0Corner.residual13_holds, hT, hR, hQ, hW, hC0, hHd⟩ hN hH

end Minimality.OpenThirtyThree
