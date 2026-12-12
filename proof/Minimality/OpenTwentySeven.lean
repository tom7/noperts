/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenTwentySix
public import Minimality.OffBandT2Res10

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenTwentySeven

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v27: v26 with piece B on the f4 tie closed by the f4-tie view (rim letter `rim_f4tie`)
(`OffBandT2Res10.OffBandT2Residual10`; `residual9_of_residual10`). -/
theorem not_hole24_of_open27 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OffBandT2Res10.OffBandT2Residual10 ∧ TailFacetTieW63Open ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailR0Wedge.R0Wedge ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hE, hT, hR, hQ, hW, hC0, hHd⟩ := hopen
  exact OpenTwentySix.not_hole24_of_open26
    ⟨OffBandT2Res10.residual9_of_residual10 hE, hT, hR, hQ, hW, hC0, hHd⟩ hN hH

end Minimality.OpenTwentySeven
