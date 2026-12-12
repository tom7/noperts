/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenFortyTwo
public import Minimality.TailQ45Rewire
public import Minimality.TailFacetTieN17c
public import Minimality.OffBandT2Res12
public import Minimality.TailFacetTieWeak
public import Minimality.OffBandT2Res13
public import Minimality.TailFacetTieE04

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFortyThree

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v43: v42 with the r = 1 facet tie narrowed to `TailFacetTieN17c.TailFacetTieW63Open9` (two-rim N1/N7,
Carbon A297, Hydrogen HT206/HT207) and the Q45 core split through TailClassC2 into `TailQ45Rewire.TailQ45K1bA1`,
`TailQ45K1cA1` and `TailQ45ResR` (Carbon A298: not Q45HalfPred was used only for a <= 1). -/
theorem not_hole24_of_open43 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : TailFacetTieN17c.TailFacetTieW63Open9 ∧
      TailResidueRCell.TailResidueRU47Cells ∧
      (TailQ45Rewire.TailQ45K1bA1 ∧ TailQ45Rewire.TailQ45K1cA1 ∧ TailQ45Rewire.TailQ45ResR) ∧
      TailR0E1Pos.R0WedgeE1Neg ∧
      (TailCornerAP2.TailDclsZeroCornerQ45Open ∧ TailCornerAP3.TailDclsZeroCornerT3Resid3Open) ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenFortyTwo.not_hole24_of_open42
    ⟨TailFacetTieN17c.W63Open8_of9 hT, hR, TailQ45Rewire.tailQ45Core_of_rewire hQ.1 hQ.2.1 hQ.2.2, hW, hC0, hHd⟩ hN hH

end Minimality.OpenFortyThree
