module

public import Minimality.Type16SAT.ResA16
public import Minimality.Type16SAT.LinkONEH

@[expose] public section

/-!
# Type 16: every realizing solid is Rupert

The sign-matrix SAT route in one theorem. `hasInwardMotion_type16 T` holds for every `T : Type16 x`, at every metric.

* `hasInwardMotion_PL_le` (by hand): the solids of `OnPL16`, that is on the stratum `Z` (`g = d = q = 1` in the normal form), with
  `x 1 - x 6` orthogonal to `x 0 - x 3` and `x 0 - x 6`, and `C * [0134] ≤ 0` (`r ≤ 1`).  The Slide Lemma
  (`NF16.hasInwardMotion_PL_slide_le`) unless `r = 1` and `c = ⟪x 0 - x 3, x 6 - x 3⟫ = 0`; there the split leaves of `ResW16`
  (`a ≠ 1`) and `ResA16` (`a = 1`).
* `core16One` (`LinkONEH.lean`): all other solids with `0 < C` and `0 ≤ [0126]`, by one kernel-checked LRAT certificate.
* The mirror image gives `0 < C`, and `sigma16`, which changes the sign of `C * [0126]`, gives `0 ≤ C * [0126]`.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.H29.SAT

open Minimality.SignSAT
attribute [local instance] Minimality.H16.SAT.shape Minimality.H16.SAT.ruleData Minimality.H16.SAT.tieData
namespace Minimality.H16.SAT

/-- A solid on `Z`, not in `CaseT16`, with `C * [0134] ≤ 0` (`r ≤ 1`) has an inward motion. -/
theorem hasInwardMotion_PL_le {x : Fin 7 → ℝ³} (T : Type16 x) (F : S0xFac 8 Minimality.V2.fIdx x)
    (hb2 : C16 x * br16 x 0 1 3 4 ≤ 0) (hA : ¬ CaseT16 x) (hz : ZShape16 x F) :
    HasInwardMotion (univ.image x) := by
  rcases lt_or_eq_of_le hb2 with h | h
  · exact hasInwardMotion_PL16 T F h hA hz
  have N := T.toNF
  obtain ⟨hg, hd, hq⟩ := N.zshape_nf F hz
  simp only [CaseT16, not_or, not_not] at hA
  have hr := N.r_eq_one hg hd hq h
  by_cases hc : ⟪x 0 - x 3, x 6 - x 3⟫ = 0
  · by_cases ha : N.a = 1
    · exact N.hasInwardMotion_PL_res1 F hg hd hq hA.1 hA.2 hr hc ha
    · exact N.hasInwardMotion_PL_res F hg hd hq hA.1 hA.2 hr hc ha
  · exact N.hasInwardMotion_PL_slide_le hg hd hq hA.1 hA.2 hr.le (Or.inr hc)

/-- Type 16 with `0 ≤ C * [0126]`. -/
private theorem hasInwardMotion_type16_half {x : Fin 7 → ℝ³} (T : Type16 x)
    (h0 : 0 ≤ C16 x * br16 x 0 1 2 6) : HasInwardMotion (univ.image x) := by
  have F := Minimality.H16A.h16g_fac T
  by_cases hz : OnPL16 x F
  · exact hasInwardMotion_PL_le T F hz.2.2 hz.2.1 hz.1
  by_cases hz' : OnPL16 (x ∘ sigma16) (sigFac F)
  · have := hasInwardMotion_PL_le T.sigma (sigFac F) hz'.2.2 hz'.2.1 hz'.1
    rwa [Minimality.image_sigma16] at this
  rcases lt_or_gt_of_ne T.det_ne with hn | hp
  · refine hasInwardMotion_of_mir (core16One (mirFac F) ?_ ?_ (fun h => hz ((onPL16_mir x F).1 h))
      (fun h => hz' ((onPL16_mir (x ∘ sigma16) (sigFac F)).1 h)))
    · rw [C16_mir]; exact neg_pos.2 hn
    · rw [br16_mir]; exact neg_nonneg.2 (nonpos_of_mul_nonneg_right h0 hn)
  · exact core16One F hp (nonneg_of_mul_nonneg_right h0 hp) hz hz'

/-- **Type 16: every realizing solid has an inward motion.** -/
theorem hasInwardMotion_type16 {x : Fin 7 → ℝ³} (T : Type16 x) : HasInwardMotion (univ.image x) := by
  rcases le_total 0 (C16 x * br16 x 0 1 2 6) with h | h
  · exact hasInwardMotion_type16_half T h
  · have := hasInwardMotion_type16_half T.sigma (by rw [C16_sigma, b1_sigma]; linarith)
    rwa [Minimality.image_sigma16] at this

end Minimality.H16.SAT
