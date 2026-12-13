/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenFortySix
public import Minimality.ResidueRT146d
public import Minimality.TailCornerAP5
public import Minimality.OffBandT2Res12
public import Minimality.TailFacetTieWeak
public import Minimality.OffBandT2Res13
public import Minimality.TailFacetTieE04

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFortySeven

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v47: v46 with pieces 2 and 4 narrowed by the sharp M02 closer for 016 (Phi < 0 only without Psi;
Carbon A301, `ResidueRT146d`) and piece 5's p <= 1 residual stated with the single closed-form `r_clean` T3 multiplier
(Carbon A302, `TailCornerAP4` / `TailCornerAP5`; the fitted multiplier families are gone).  Hydrogen HT211. -/
theorem not_hole24_of_open47 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : TailFacetTieN17c.TailFacetTieW63Open9 ∧
      ResidueRT146d.TailResidueRAll2 ∧
      (TailQ45Loci2.TailQ45K1bA2 ∧ TailQ45Loci2.TailQ45K1cA2) ∧
      ResidueRT146d.R0WedgeE1Neg3 ∧
      (TailCornerAP2.TailDclsZeroCornerQ45Open ∧ TailCornerAP5.TailDclsZeroCornerCleanOpen) ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenForty.not_hole24_of_open40
    ⟨TailFacetTieN17c.W63Open8_of9 hT,
      TailResidueRCell.RU47'_of_cells (ResidueRT146c.RU47Cells_of_2
        (ResidueRMerge.RU47Cells2_of_all (ResidueRT146d.RAll_of_2 hR))),
      TailQ45Rewire.tailQ45Core_of_rewire (TailQ45Loci2.K1bA1_of_2 hQ.1) (TailQ45Loci2.K1cA1_of_2 hQ.2)
        (ResidueRMerge.Q45ResR_of_all (ResidueRT146d.RAll_of_2 hR)),
      TailR0E1Pos.r0Wedge_of_E1Neg (ResidueRT146c.R0WedgeE1Neg_of_2 (ResidueRT146d.R0WedgeE1Neg2_of_3 hW)),
      TailCornerAP5.cornerCore_of_clean hC0.1 hC0.2, hHd⟩ hN hH

end Minimality.OpenFortySeven
