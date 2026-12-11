/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.Type24SeamCarve
public import Minimality.SeamUniform
public import Minimality.MidG0SeamS
public import Minimality.MidG0SeamT1H

/-!
# Type-24 Seam Carve-Out with `SeamUniform` (HT189)

Simplifies `Minimality.T24.SeamCarve.seamCRupert_of_gaps` by replacing the
`K1 < 0` / `s > 1` / `c < r` case splits and the `SeamK1Ge`, `SeamLe1` gaps
with `Minimality.SeamUniform.isRupert_seam_uniform`, leaving `SeamT1R6` as the
single remaining seam gap.
-/

@[expose] public section

namespace Minimality.T24.SeamCarve2

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.Frame
  Minimality.MidAssembly Minimality.MidG0 Minimality.MidG0Seam Minimality.MidG0SeamR
  Minimality.MidG0SeamS Minimality.MidG0SeamT1 Minimality.MidG0SeamT1B
  Minimality.T24.Corner Minimality.T24.SeamCarve

/-- **`SeamCRupert` from `SeamUniform.isRupert_seam_uniform`, `t_gt_one_of_gamma_neg`,
`midG0SeamRT1H_proof`, and the single remaining gap `SeamT1R6`.** -/
theorem seamCRupert_of_T1 (hT1R6 : SeamT1R6) : SeamCRupert := by
  intro x F s t hdom hSeam
  have hM : MidShape x F s t := ⟨hdom, hSeam.2⟩
  have hg : gdet x = 0 := hSeam.1
  refine isRupert_mid_g0 (oS := midG0Seam_of (midG0SeamR_of (midG0SeamR6_of_S ?_)
    (midG0SeamRG0_of (midG0SeamRT1_of_H midG0SeamRT1H_proof))) midG0SeamT056) hM hg
  intro x' F' s' t' hM' hg' h5 h60 hγ _ ha5 ha56 _ _ h21 _ _ _ _
  obtain ⟨_, _, _, _, hs', ht', hx3', _⟩ := id hM'.1
  rcases eq_or_lt_of_le hγ with hγ0 | hγ_neg
  · exact hT1R6 x' F' s' t' hM' hg' h5 h60 hγ0 h21
  · have ht1 : 1 < t' := t_gt_one_of_gamma_neg F' hs' ht' hx3' hg' h5 ha5 ha56 hγ_neg
    exact Minimality.SeamUniform.isRupert_seam_uniform F' hs' ht1 hx3' hg' h5 h60

/-- **`CoreRest` from `SeamT1R6`, `CornerOpenOffSeam`, and `T3OpenOffSeam`.** -/
theorem coreRest_of_T1 (hT1R6 : SeamT1R6) (h1 : CornerOpenOffSeam) (h2 : T3OpenOffSeam) :
    Minimality.T24.ChamberAssembly.CoreRest :=
  coreRest_of_seamC (seamCRupert_of_T1 hT1R6) h1 h2

end Minimality.T24.SeamCarve2
