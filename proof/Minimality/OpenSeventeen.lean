/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenSixteen
public import Minimality.OffBandT2Assemble

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenSeventeen

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v17: `OpenSixteen.not_hole24_of_open16` with the off-band tie `OffBandETieLow` replaced by
`OffBandT2Assemble.OffBandT2Residual`: the row guards `P4N`, `L2N`, `Gamma_46 ≠ 0` and a certificate cell
(`CellA5 ∨ CellA8 ∨ ∃ lam, CertOK`); all rows and both cells are proved. -/
theorem not_hole24_of_open17 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OffBandT2Assemble.OffBandT2Residual ∧ TailFacetTieW63Open ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hE, hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenSixteen.not_hole24_of_open16
    ⟨OffBandT2Assemble.offBandETieLow_of_residual hE, hT, hR, hQ, hW, hC0, hHd⟩ hN hH

end Minimality.OpenSeventeen
