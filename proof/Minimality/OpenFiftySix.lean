/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.ChainTails8
public import Minimality.Type24HoleStatement
public import Minimality.Type24ChamberAssembly

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFiftySix

open Minimality Minimality.T24 Minimality.T24.SAT Minimality.T24.Stmt

/-- Open statement v56 (Hydrogen HT240-HT241, Carbon A327): `c2_025 = 0` eliminated from G11b / G12a / G12b
(`ChainTails7`), G12a opposite-view kill when A < delta (`ChainTails8`). -/
theorem not_hole24_of_open56 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : ChainTails6.ChainTailG10DU_leaf2 ∧ ChainTails7.ChainTailG11b_rem4 ∧
      (ChainTails8.ChainTailG12_12a_rem5 ∧ ChainTails7.ChainTailG12_12b_rem3) ∧ ChainTails6.ChainTailG13_leaf2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨h10, h11, h12, h13⟩ := hopen
  exact main_sorry_of_open24Rupert
    (ChamberAssembly.open24Rupert_of_coreRest
      (ChainTails8.coreRest_of_tails8 h10 h11 h12.1 h12.2 h13)) hN hH

end Minimality.OpenFiftySix
