/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenEighteen
public import Minimality.OffBandT2Pa

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenNineteen

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v19: `OpenEighteen.not_hole24_of_open18` with the boundary row `P4AtPa` discharged
(`OffBandT2Pa.p4AtPa`); the off-band tie is reduced to its certificate cell `OffBandT2Residual2`. -/
theorem not_hole24_of_open19 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OffBandT2Free.OffBandT2Residual2 ∧ TailFacetTieW63Open ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False :=
  OpenEighteen.not_hole24_of_open18 ⟨OffBandT2Pa.p4AtPa, hopen⟩ hN hH

end Minimality.OpenNineteen
