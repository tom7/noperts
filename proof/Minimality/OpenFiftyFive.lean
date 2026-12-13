/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.ChainTails6
public import Minimality.Type24HoleStatement
public import Minimality.Type24ChamberAssembly

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFiftyFive

open Minimality Minimality.T24 Minimality.T24.SAT Minimality.T24.Stmt

/-- Open statement v55 (Hydrogen HT238-HT239, Carbon A326): all five pieces narrowed (`ChainTails5` / `ChainTails6`:
opposite-view kill of G11b from PD + OB1 + CbarIn + boxes, the 046-tie collapse via N4, `c1 < 0 -> S5 > 0`, G12b
`n7 >= 0 -> A < delta`, double mu-overflow consequences for G13). -/
theorem not_hole24_of_open55 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : ChainTails6.ChainTailG10DU_leaf2 ∧ ChainTails6.ChainTailG11b_rem3 ∧
      (ChainTails6.ChainTailG12_12a_rem3 ∧ ChainTails6.ChainTailG12_12b_rem2) ∧ ChainTails6.ChainTailG13_leaf2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨h10, h11, h12, h13⟩ := hopen
  exact main_sorry_of_open24Rupert
    (ChamberAssembly.open24Rupert_of_coreRest
      (ChainTails6.coreRest_of_tails6 h10 h11 h12.1 h12.2 h13)) hN hH

end Minimality.OpenFiftyFive
