/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.ChainTails
public import Minimality.Type24HoleStatement
public import Minimality.Type24ChamberAssembly

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFiftyOne

open Minimality Minimality.T24 Minimality.T24.SAT Minimality.T24.Stmt

/-- Open statement v51: v50 with three pieces narrowed (Hydrogen HT233, Carbon A321-A323): `ChainTailG11` to
`ChainTailG11b` (236 strictly down at V_5 or V_4, from G5), `ChainTailG12` to `ChainTailG12_12a` ∧ `ChainTailG12_12b`
(the A' > delta' / A' <= delta' split, with the facing each case gives), and `ChainGlueG9_126_N5up` to its negative-delta
sliver `ChainGlueG9_126_N5up_negDelta`. -/
theorem not_hole24_of_open51 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : ChainTails.ChainGlueG9_126_N5up_negDelta ∧ ChainAssembly.ChainTailG10 ∧ ChainTails.ChainTailG11b ∧
      (ChainTails.ChainTailG12_12a ∧ ChainTails.ChainTailG12_12b) ∧ ChainAssembly.ChainTailG13)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨h9, h10, h11, h12, h13⟩ := hopen
  exact main_sorry_of_open24Rupert
    (ChamberAssembly.open24Rupert_of_coreRest
      (ChainAssembly.coreRest_of_tails (ChainTails.chainGlueG9_126_N5up_of_negDelta h9) h10
        (ChainTails.chainTailG11_of_G11b h11) (ChainTails.chainTailG12_of_split h12.1 h12.2) h13)) hN hH

end Minimality.OpenFiftyOne
