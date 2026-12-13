/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenFortyThree
public import Minimality.ResidueRT146c
public import Minimality.OffBandT2Res12
public import Minimality.TailFacetTieWeak
public import Minimality.OffBandT2Res13
public import Minimality.TailFacetTieE04

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFortyFour

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v44: v43 with residue R and the R0 wedge narrowed at the T146 view (`ResidueRT146c`: 046 not
facing closes, Carbon A299; 016 facing from Phi >= 0, Carbon A296 Theorem 2; Hydrogen HT208) to
`TailResidueRU47Cells2` and `R0WedgeE1Neg2`. -/
theorem not_hole24_of_open44 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : TailFacetTieN17c.TailFacetTieW63Open9 ∧
      ResidueRT146c.TailResidueRU47Cells2 ∧
      (TailQ45Rewire.TailQ45K1bA1 ∧ TailQ45Rewire.TailQ45K1cA1 ∧ TailQ45Rewire.TailQ45ResR) ∧
      ResidueRT146c.R0WedgeE1Neg2 ∧
      (TailCornerAP2.TailDclsZeroCornerQ45Open ∧ TailCornerAP3.TailDclsZeroCornerT3Resid3Open) ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenFortyThree.not_hole24_of_open43
    ⟨hT, ResidueRT146c.RU47Cells_of_2 hR, hQ, ResidueRT146c.R0WedgeE1Neg_of_2 hW, hC0, hHd⟩ hN hH

end Minimality.OpenFortyFour
