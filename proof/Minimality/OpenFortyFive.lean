/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenFortyFour
public import Minimality.ResidueRMerge
public import Minimality.OffBandT2Res12
public import Minimality.TailFacetTieWeak
public import Minimality.OffBandT2Res13
public import Minimality.TailFacetTieE04

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFortyFive

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v45: v44 with the residue-R branch of the Q45 core merged into piece 2 (`ResidueRMerge.TailResidueRAll`:
not Q45HalfPred was never used; Carbon A300, Hydrogen HT209). -/
theorem not_hole24_of_open45 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : TailFacetTieN17c.TailFacetTieW63Open9 ∧
      ResidueRMerge.TailResidueRAll ∧
      (TailQ45Rewire.TailQ45K1bA1 ∧ TailQ45Rewire.TailQ45K1cA1) ∧
      ResidueRT146c.R0WedgeE1Neg2 ∧
      (TailCornerAP2.TailDclsZeroCornerQ45Open ∧ TailCornerAP3.TailDclsZeroCornerT3Resid3Open) ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenFortyFour.not_hole24_of_open44
    ⟨hT, ResidueRMerge.RU47Cells2_of_all hR, ⟨hQ.1, hQ.2, ResidueRMerge.Q45ResR_of_all hR⟩, hW, hC0, hHd⟩ hN hH

end Minimality.OpenFortyFive
