/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenFortySeven
public import Minimality.TailFacetTieN17d
public import Minimality.ResidueRT146e
public import Minimality.OffBandT2Res12
public import Minimality.TailFacetTieWeak
public import Minimality.OffBandT2Res13
public import Minimality.TailFacetTieE04

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFortyEight

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v48: piece 1 narrowed to `TailFacetTieN17d.TailFacetTieW63Open10` (no-d1 kills z4 <= z0 off a ray, f3 = 0
absorbed; Carbon A304) and pieces 2, 4 to `ResidueRT146e.TailResidueRAll3` / `R0WedgeE1Neg4` (016 for d > 1, u_36 closer for
++--+---+; Carbon A305).  Hydrogen HT213. -/
theorem not_hole24_of_open48 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : TailFacetTieN17d.TailFacetTieW63Open10 ∧
      ResidueRT146e.TailResidueRAll3 ∧
      (TailQ45Loci2.TailQ45K1bA2 ∧ TailQ45Loci2.TailQ45K1cA2) ∧
      ResidueRT146e.R0WedgeE1Neg4 ∧
      (TailCornerAP2.TailDclsZeroCornerQ45Open ∧ TailCornerAP5.TailDclsZeroCornerCleanOpen) ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenFortySeven.not_hole24_of_open47
    ⟨TailFacetTieN17d.W63Open9_of10 hT, ResidueRT146e.RAll2_of_3 hR, hQ,
      ResidueRT146e.R0WedgeE1Neg3_of_4 hW, hC0, hHd⟩ hN hH

end Minimality.OpenFortyEight
