/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.ChainTails3
public import Minimality.Type24HoleStatement
public import Minimality.Type24ChamberAssembly

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFiftyTwo

open Minimality Minimality.T24 Minimality.T24.SAT Minimality.T24.Stmt

/-- Open statement v52 (Hydrogen HT234-HT235, Carbon A323-A324): the G9 glue is gone (Carbon's G9a identities settle
LC126 Quad (D, D); Quad (U, U) is empty on `CbarIn`), replaced by the one-sided tail `ChainTailG10DU_rem`;
`ChainTailG11b_rem` and `ChainTailG13_rem` carry the `CbarIn` consequences (`b f < O4 O5`, R-III empty) and the G13
building-block facts as extra hypotheses; `ChainTailG12` stays split as 12a ∧ 12b. -/
theorem not_hole24_of_open52 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : ChainTails3.ChainTailG10DU_rem ∧ ChainTails3.ChainTailG11b_rem ∧
      (ChainTails.ChainTailG12_12a ∧ ChainTails.ChainTailG12_12b) ∧ ChainTails3.ChainTailG13_rem)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨h10, h11, h12, h13⟩ := hopen
  exact main_sorry_of_open24Rupert
    (ChamberAssembly.open24Rupert_of_coreRest
      (ChainTails3.coreRest_of_tails'' h10 h11 (ChainTails.chainTailG12_of_split h12.1 h12.2) h13)) hN hH

end Minimality.OpenFiftyTwo
