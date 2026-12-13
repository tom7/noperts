/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenFortyEight
public import Minimality.FootView012f
public import Minimality.OffBandT2Res12
public import Minimality.TailFacetTieWeak
public import Minimality.OffBandT2Res13
public import Minimality.TailFacetTieE04

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFortyNine

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v49: piece 6 (self-mirror head) narrowed to `FootView012c.HeadCE1Rup5` (c, e >= 1 heads: only the
LC012_02 / LC016_06 exception box or ties remain, FootView012* chain, Hydrogen HT218-HT227, Carbon A307-A314) and
`HeadCE1.HeadSelfOpen3` (c < 1 or e < 1). -/
theorem not_hole24_of_open49 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : TailFacetTieN17d.TailFacetTieW63Open10 ∧
      ResidueRT146e.TailResidueRAll3 ∧
      (TailQ45Loci2.TailQ45K1bA2 ∧ TailQ45Loci2.TailQ45K1cA2) ∧
      ResidueRT146e.R0WedgeE1Neg4 ∧
      (TailCornerAP2.TailDclsZeroCornerQ45Open ∧ TailCornerAP5.TailDclsZeroCornerCleanOpen) ∧
      (FootView012c.HeadCE1Rup5 ∧ HeadCE1.HeadSelfOpen3))
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenFortyEight.not_hole24_of_open48
    ⟨hT, hR, hQ, hW, hC0,
      FootView012f.headSelf2_of_7 (FootView012c.headCE1Rup5_apply hHd.1) (HeadCE1.headSelfOpen3_apply hHd.2)⟩ hN hH

end Minimality.OpenFortyNine
