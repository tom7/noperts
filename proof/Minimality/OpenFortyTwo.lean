/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenFortyOne
public import Minimality.TailR0E1Pos
public import Minimality.TailResidueRCell
public import Minimality.OffBandT2Res12
public import Minimality.TailFacetTieWeak
public import Minimality.OffBandT2Res13
public import Minimality.TailFacetTieE04

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFortyTwo

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v42: v41 with residue R narrowed to `TailResidueRCell.TailResidueRU47Cells` (cell E1 > 0, 236 not
facing closed by T246 with ties) and the R0 wedge narrowed to `TailR0E1Pos.R0WedgeE1Neg` (E1 > 0 closed by T246 + STAR2);
Hydrogen HT205. -/
theorem not_hole24_of_open42 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : TailFacetTieZ8.TailFacetTieW63Open8 ∧
      TailResidueRCell.TailResidueRU47Cells ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0E1Pos.R0WedgeE1Neg ∧
      (TailCornerAP2.TailDclsZeroCornerQ45Open ∧ TailCornerAP3.TailDclsZeroCornerT3Resid3Open) ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenFortyOne.not_hole24_of_open41
    ⟨hT, TailResidueRCell.RU47'_of_cells hR, hQ, TailR0E1Pos.r0Wedge_of_E1Neg hW, hC0, hHd⟩ hN hH

end Minimality.OpenFortyTwo
