/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.ChainTails4
public import Minimality.Type24HoleStatement
public import Minimality.Type24ChamberAssembly

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFiftyFour

open Minimality Minimality.T24 Minimality.T24.SAT Minimality.T24.Stmt

/-- Open statement v54 (Hydrogen HT237, Carbon A325): every piece now assumes `¬ FacetCellF (sym24 F)`;
`ChainTailG10DU_rem` and `ChainTailG13_rem` narrowed to `ChainTailG10DU_leaf` and `ChainTailG13_leaf` (`g13_dual`,
`boxL3_F7_neg`, 016 / 126 up at V025). -/
theorem not_hole24_of_open54 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : ChainTails4.ChainTailG10DU_leaf ∧ ChainTails4.ChainTailG11b_rem2' ∧
      (ChainTails4.ChainTailG12_12a_rem' ∧ ChainTails4.ChainTailG12_12b_rem') ∧ ChainTails4.ChainTailG13_leaf)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨h10, h11, h12, h13⟩ := hopen
  exact main_sorry_of_open24Rupert
    (ChamberAssembly.open24Rupert_of_coreRest
      (ChainTails4.coreRest_of_tails'''' h10 h11 h12.1 h12.2 h13)) hN hH

end Minimality.OpenFiftyFour
