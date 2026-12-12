/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenFifteen
public import Minimality.TailR0Wedge

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenSixteen

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v16: `OpenFifteen.not_hole24_of_open15` with the R0 residue
(`TailLam2Split.TailResidueRZeroCoreOpen`) reduced to the single depth wedge
`TailR0Wedge.R0Wedge` (z1, z4 <= z0 < z2 < z3 at u0 = x3 - x6; Carbon A289 + s580). -/
theorem not_hole24_of_open16 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OffBandTies.OffBandETieLow ∧ TailFacetTieW63Open ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hE, hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenFifteen.not_hole24_of_open15
    ⟨hE, hT, hR, hQ, TailR0Wedge.tailResidueRZero_of_wedge hW, hC0, hHd⟩ hN hH

end Minimality.OpenSixteen
