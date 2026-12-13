/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenFortyFive
public import Minimality.TailQ45Loci2
public import Minimality.OffBandT2Res12
public import Minimality.TailFacetTieWeak
public import Minimality.OffBandT2Res13
public import Minimality.TailFacetTieE04

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFortySix

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v46: v45 with the Q45 subcases (3a), (3b) narrowed to the Q45Special' loci left open on s < 1
(`TailQ45Loci2`: 7 loci empty, in-plane S2 pairs impossible, S3 / TieB1 / TieC1 / TieC2 closers; Carbon A300, Hydrogen HT210). -/
theorem not_hole24_of_open46 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : TailFacetTieN17c.TailFacetTieW63Open9 ∧
      ResidueRMerge.TailResidueRAll ∧
      (TailQ45Loci2.TailQ45K1bA2 ∧ TailQ45Loci2.TailQ45K1cA2) ∧
      ResidueRT146c.R0WedgeE1Neg2 ∧
      (TailCornerAP2.TailDclsZeroCornerQ45Open ∧ TailCornerAP3.TailDclsZeroCornerT3Resid3Open) ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenFortyFive.not_hole24_of_open45
    ⟨hT, hR, ⟨TailQ45Loci2.K1bA1_of_2 hQ.1, TailQ45Loci2.K1cA1_of_2 hQ.2⟩, hW, hC0, hHd⟩ hN hH

end Minimality.OpenFortySix
