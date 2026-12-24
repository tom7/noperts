module

public import Minimality.Type29.KSAT.CaseBSlide
public import Minimality.Type29.KSAT.LinkONEN
public import Minimality.Type29.Main

@[expose] public section

/-!
# Type 29 from one SAT core

* `rupert_or_K1OB`: every type 29 solid has an inward motion or in class K1 on `OB6` off `Z`.  The case `0 < V` is the `σ`-image of
  `V < 0`; the Slide leaf is `NF29.hasInwardMotion_Z1_caseB_slide`; the rest is the core `core29One`.
* `hasInwardMotion_type29`: with the hand proof of that region (`type29_K1_OB6_false`), every type 29 solid has an inward motion.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21

namespace Minimality.H29K.SAT
open Minimality.H29.SAT Minimality.H29T.SAT Minimality.H29K1 Minimality.H29S Minimality.H29

variable {x : Fin 7 → ℝ³}

/-! ### Exhaustiveness -/

/-- `V ≤ 0`: an inward motion, or class K1 on `OB6` off `Z`. -/
private theorem rupert_or_K1OB_of_V (N : NF29 x) (hV : N.V ≤ 0) :
    HasInwardMotion (univ.image x) ∨ (K1_29 N ∧ ¬ Z29 x ∧ OB6 x) := by
  by_cases hK : (N.a2 < 0 ∧ 0 < N.b0 ∧ N.V < 0) ∧ ¬ Z29 x ∧ OB6 x
  · exact Or.inr ⟨Or.inl hK.1, hK.2⟩
  left
  let F := s0x_fac29 N.facets
  by_cases hS : SlideStr x F
  · obtain ⟨hz, hB, hR⟩ := hS
    have hZ1 : N.s = 1 ∧ N.t = 1 ∧ N.a0 + N.h0 = 0 := by
      by_contra h; exact hz (k2nz_of_nf N F h)
    refine N.hasInwardMotion_Z1_caseB_slide hZ1 hB ?_
    by_contra h
    push Not at h
    exact hR h
  obtain ⟨i0, i1, i2, i3⟩ := nf29_brackets N
  have hDD := N.hDD
  rcases lt_or_gt_of_ne N.hD with hD | hD
  · refine hasInwardMotion_of_mir (core29One (mirFac F) ?_ ?_ ?_ ?_)
    · show 0 < det3 (mir (x 1) - mir (x 0)) (mir (x 2) - mir (x 0)) (mir (x 3) - mir (x 0))
      rw [mir_br, i0]; have := mul_neg_of_neg_of_pos hD hDD; linarith
    · show det3 (mir (x 2) - mir (x 0)) (mir (x 4) - mir (x 0)) (mir (x 5) - mir (x 0)) ≤ 0
      rw [mir_br, i2]; have := mul_nonneg_of_nonpos_of_nonpos hD.le hV; linarith
    · rintro ⟨c0, c1, c2, c3, c4⟩
      rw [mir_br, i1] at c0
      rw [mir_br, i2] at c1
      rw [mir_br, i3] at c2
      refine hK ⟨⟨?_, ?_, ?_⟩, fun hz => c4 (cornerZ_mir hz), ?_⟩
      · by_contra h; have := mul_nonpos_of_nonpos_of_nonneg hD.le (not_lt.1 h); linarith
      · by_contra h; have := mul_nonneg_of_nonpos_of_nonpos hD.le (not_lt.1 h); linarith
      · by_contra h; have := mul_nonpos_of_nonpos_of_nonneg hD.le (not_lt.1 h); linarith
      · by_contra h; exact ob6_mir h c3
    · rintro ⟨hz, hB, hR⟩
      refine hS ⟨fun h => hz (k2nz_mir F h), ?_, fun h => hR ?_⟩
      · unfold CaseB at hB ⊢
        simpa only [← mir_sub, mir_inner] using hB
      · unfold CaseBRes at h ⊢
        simpa only [← mir_sub, mir_inner] using h
  · refine core29One F ?_ ?_ ?_ hS
    · rw [i0]; exact mul_pos hD hDD
    · rw [i2]; exact mul_nonpos_of_nonneg_of_nonpos hD.le hV
    · rintro ⟨c0, c1, c2, c3, c4⟩
      rw [i1] at c0
      rw [i2] at c1
      rw [i3] at c2
      refine hK ⟨⟨?_, ?_, ?_⟩, c4, c3⟩
      · by_contra h; have := mul_nonneg hD.le (not_lt.1 h); linarith
      · exact pos_of_mul_pos_right c0 hD.le
      · by_contra h; have := mul_nonneg hD.le (not_lt.1 h); linarith

/-- **One core closes everything off the hand region**: every type 29 solid has an inward motion, or in class K1 on `OB6` off `Z`. -/
theorem rupert_or_K1OB (N : NF29 x) :
    HasInwardMotion (univ.image x) ∨ (K1_29 N ∧ ¬ Z29 x ∧ OB6 x) := by
  rcases le_or_gt N.V 0 with hV | hV
  · exact rupert_or_K1OB_of_V N hV
  have hv : N.sigma.V = -N.V := by simp only [NF29.sigma, NF29.V]; ring
  rcases rupert_or_K1OB_of_V N.sigma (by linarith) with h | ⟨hK, hZ, hO⟩
  · left; rwa [image_sigma29] at h
  · right
    refine ⟨?_, fun h => hZ (cornerZ_sigma h), ?_⟩
    · rcases hK with ⟨a, b, -⟩ | ⟨-, -, c⟩
      · exact Or.inr ⟨b, a, hV⟩
      · linarith
    · by_contra h; exact ob6_sigma h hO

/-- **Every solid of type 29 has an inward motion**, from the single core and the hand proof of the obtuse corner. -/
theorem hasInwardMotion_type29 (N : NF29 x) (hsol : ¬ Coplanar ℝ (univ.image x : Set ℝ³)) :
    HasInwardMotion (univ.image x) := by
  by_contra hnR
  rcases rupert_or_K1OB N with h | ⟨hK, hZ, hO⟩
  · exact hnR h
  · exact type29_K1_OB6_false N ⟨hsol, hnR⟩ hK hZ hO

end Minimality.H29K.SAT
