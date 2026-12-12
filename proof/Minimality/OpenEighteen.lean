/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenSixteen
public import Minimality.OffBandT2Free

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenEighteen

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v18: `OpenSixteen.not_hole24_of_open16` with the off-band tie `OffBandETieLow` replaced by
`OffBandT2Free.P4AtPa` (the row P4 on the boundary p = a) and `OffBandT2Free.OffBandT2Residual2` (a certificate cell
`CellA5 ∨ CellA8 ∨ ∃ lam, CertOK`); every row guard is proved (L2N, P4N for p ≠ a, L5 / L8 for both signs of
`Gamma_46`). -/
theorem not_hole24_of_open18 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OffBandT2Free.P4AtPa ∧ OffBandT2Free.OffBandT2Residual2 ∧ TailFacetTieW63Open ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hP, hE, hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenSixteen.not_hole24_of_open16
    ⟨OffBandT2Free.offBandETieLow_of_residual2 hP hE, hT, hR, hQ, hW, hC0, hHd⟩ hN hH

end Minimality.OpenEighteen
