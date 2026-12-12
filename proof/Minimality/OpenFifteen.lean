/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.OpenFourteen
public import Minimality.OffBandTies

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFifteen

open scoped RealInnerProductSpace
open Minimality Minimality.T24 Minimality.T24.SAT Minimality.TailTies Minimality.TailSplit Minimality.T24.Stmt

/-- Open statement v15: `OpenFourteen.not_hole24_of_open14` with off-band class B reduced to its
last tie `OffBandTies.OffBandETieLow` (sigma542 = 0 on the low half; `OffBandStrict` and all of
z2 = z6 are proved in `OffBandDepths` / `OffBandTies`). -/
theorem not_hole24_of_open15 {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ}
    {hh : ∀ t i, (i ∈ s0x_S24 t → fs t (x i) = 0) ∧ (i ∉ s0x_S24 t → fs t (x i) < 0)}
    (hopen : OffBandTies.OffBandETieLow ∧ TailFacetTieW63Open ∧
      TailLam2Split.TailResidueRCoreOpen ∧ TailLam2Split.TailQ45CoreOpen ∧
      TailLam2Split.TailResidueRZeroCoreOpen ∧ TailLam2Split.TailDclsZeroCornerCoreOpen ∧
      HeadSelf2.HeadSelfOpen2)
    (hN : IsNopert (Finset.univ.image x)) (hH : Hole24 x (mkFac24 fs hh)) : False := by
  obtain ⟨hE, hT, hR, hQ, hR0, hC0, hHd⟩ := hopen
  exact OpenFourteen.not_hole24_of_open14
    ⟨OffBandTies.offBandHalf_of_etieLow hE, hT, hR, hQ, hR0, hC0, hHd⟩ hN hH

end Minimality.OpenFifteen
