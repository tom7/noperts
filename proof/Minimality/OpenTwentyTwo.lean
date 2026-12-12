/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenTwentyOne
public import Minimality.OffBandT2Res5

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenTwentyTwo

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v22: v21 with the off-band tie closed except on the edge `tauB = 0` (equivalently X = 0: parallel
edges 46 ∥ 25) and the Q45-half branch with a < p (`OffBandT2Res5.OffBandT2Residual5`; closed-form certificates
C625 (t < 1), OffBandT2T1 (t = 1), C1 (t > 1) and the p = a lift; `residual4_of_residual5`). -/
theorem not_hole24_of_open22 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OffBandT2Res5.OffBandT2Residual5 ∧ TailFacetTieW63Open ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hE, hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenTwentyOne.not_hole24_of_open21
    ⟨OffBandT2Res5.residual4_of_residual5 hE, hT, hR, hQ, hW, hC0, hHd⟩ hN hH

end Minimality.OpenTwentyTwo
