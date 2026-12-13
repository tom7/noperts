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

namespace Minimality.OpenFiftyThree

open Minimality Minimality.T24 Minimality.T24.SAT Minimality.T24.Stmt

/-- Open statement v53 (Hydrogen HT236, Carbon A322): `ChainTailG11b_rem`, `ChainTailG12_12a`, `ChainTailG12_12b`
narrowed to `ChainTails4.ChainTailG11b_rem2`, `ChainTailG12_12a_rem`, `ChainTailG12_12b_rem` (G6 / MO1, G9a, G4 with
`b f < O4 O5`, the 0-2-6 triangle closer at V025 close everything but case (11b), boundary ties and opposite-view cases). -/
theorem not_hole24_of_open53 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : ChainTails3.ChainTailG10DU_rem ∧ ChainTails4.ChainTailG11b_rem2 ∧
      (ChainTails4.ChainTailG12_12a_rem ∧ ChainTails4.ChainTailG12_12b_rem) ∧ ChainTails3.ChainTailG13_rem)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨h10, h11, h12, h13⟩ := hopen
  exact main_sorry_of_open24Rupert
    (ChamberAssembly.open24Rupert_of_coreRest
      (ChainTails4.coreRest_of_tails''' h10 h11 h12.1 h12.2 h13)) hN hH

end Minimality.OpenFiftyThree
