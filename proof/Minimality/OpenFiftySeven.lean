/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.ChainTails10
public import Minimality.ChainTails12
public import Minimality.Type24HoleStatement
public import Minimality.Type24ChamberAssembly

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFiftySeven

open Minimality Minimality.T24 Minimality.T24.SAT Minimality.T24.Stmt

/-- Open statement v57 (Hydrogen HT243-HT256, Carbon A328-A338): G11b narrowed to `ChainTailG11b_rem7`
(G0a facings, LC012 box-L2 failure, S5_num >= 0 kills m12; `ChainTails9`, `10`, `12`), G12a / G12b to
`ChainTailG12_12a_rem6` / `ChainTailG12_12b_rem4` (`ChainTails9`). -/
theorem not_hole24_of_open57 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : ChainTails6.ChainTailG10DU_leaf2 ∧ ChainTails12.ChainTailG11b_rem7 ∧
      (ChainTails9.ChainTailG12_12a_rem6 ∧ ChainTails9.ChainTailG12_12b_rem4) ∧ ChainTails6.ChainTailG13_leaf2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨h10, h11, h12, h13⟩ := hopen
  exact main_sorry_of_open24Rupert
    (ChamberAssembly.open24Rupert_of_coreRest
      (ChainTails10.coreRest_of_tails10 h10 (ChainTails12.chainTailG11b_rem6_of_rem7 h11) h12.1 h12.2 h13)) hN hH

end Minimality.OpenFiftySeven
