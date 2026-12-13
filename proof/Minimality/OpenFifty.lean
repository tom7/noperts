/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.ChainAssembly
public import Minimality.Type24HoleStatement
public import Minimality.Type24ChamberAssembly

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFifty

open Minimality Minimality.T24 Minimality.T24.SAT Minimality.T24.Stmt

/-- Open statement v50: the 7-letter `LCTriAny` chain (Carbon A307-A322, Hydrogen HT218-HT232).  `CoreRest`
(`Type24ChamberAssembly`) follows from one glue Prop (`ChainGlueG9_126_N5up`: 126 up at the LC025_02 view and its mirror
on L1a ∩ R1a) and four tail Props (`ChainTailG10`-`ChainTailG13`: explicit facing boxes at the LC012_02 / LC016_06 views
combined with letter failures are impossible), all restricted to `CoreRestDomain`
(`ChainAssembly.coreRest_of_tails`). -/
theorem not_hole24_of_open50 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : ChainAssembly.ChainGlueG9_126_N5up ∧ ChainAssembly.ChainTailG10 ∧ ChainAssembly.ChainTailG11 ∧
      ChainAssembly.ChainTailG12 ∧ ChainAssembly.ChainTailG13)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨h9, h10, h11, h12, h13⟩ := hopen
  exact main_sorry_of_open24Rupert
    (ChamberAssembly.open24Rupert_of_coreRest
      (ChainAssembly.coreRest_of_tails h9 h10 h11 h12 h13)) hN hH

end Minimality.OpenFifty
