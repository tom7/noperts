module

public import Minimality.SeamGeView32

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.SeamRoute11T

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute
  Minimality.SeamRoute2 Minimality.T24.ResidueRows Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.SeamRoute4 Minimality.Seam311 Minimality.Seam316 Minimality.T24.A1
  Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.SeamRoute5
  Minimality.SeamRoute6 Minimality.Seam341 Minimality.Seam353 Minimality.Seam356
  Minimality.Seam330 Minimality.Seam337 Minimality.Seam358 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamAFull Minimality.SeamView32One
  Minimality.SeamF62 Minimality.SeamRoute11 Minimality.SeamRoute11F
  Minimality.SeamView32Frame Minimality.SeamGeView32

/-! ### `K1 < 0` versions of `AB_pos`, `f62`, `seam_route11''`, and `isRupert_seamGe32` -/

/-- `0 < A - B` directly from `K1 x < 0` (without `d > 1` or `¬ Q45HalfHyp`). -/
theorem AB_pos_of_K1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t B A : ℝ}
    (C : Coord x B A s t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hD : 0 < Delta x) (hDv : 0 < Dv x) (hK1 : K1 x < 0) : 0 < A - B := by
  have e2 := Minimality.SeamRoute2.det3_frame
    (cvf (frameY x 1 0 2 6 4 0) (frameY x 1 0 2 6 4 1) (frameY x 1 0 2 6 4 2)
      (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) s t)
    (cvf_dec (frame_decomp209 (frameE_det_ne F) 4) (frame_decomp209 (frameE_det_ne F) 5) hx3)
    4 0 5 0 2 6
  have e3 : det3 (x 4 - x 0) (x 5 - x 0) (x 2 - x 6) = Delta x * (-K1 x) := by
    rw [e2]; congr 1; simp [cvf]; unfold K1; ring
  have : 0 < (A - B) * Dv x := by
    rw [AB_bridge C, e3]; exact mul_pos hD (neg_pos.2 hK1)
  exact (mul_pos_iff_of_pos_right hDv).1 this

/-- Case B `f62` from `K1 x < 0`. -/
theorem f62_caseB_frame_K1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs1 : 1 < s) (ht1 : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : 0 < Delta x) (hK1 : K1 x < 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫) (hcB : 0 ≤ ⟪x 4 - x 5, x 3 - x 4⟫) :
    0 < ⟪x 2 - x 6, x 2 - x 3⟫ := by
  have hs : 0 < s := by linarith
  obtain ⟨B, A, C, hB, hA0, hA1⟩ := seam_base0 F hs (by linarith) hx3 hg
  have hpc0 := pc0_of F hx3 hs ht1 hD hK1
  have hDv := Dv_pos C hA0 hs ht1 hpc0
  exact f62_caseB_coord C hB hA0 (AB_pos_of_K1 F C hx3 hD hDv hK1) hs1 ht1
    (one_sub_sB_pos F C hD hDv) h5 h60 ha5 ha56 h43 hcB

/-- Case C' `f62` from `K1 x < 0` (Lemma C'-Q). -/
theorem f62_caseCQ_frame_K1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs1 : 1 < s) (ht1 : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : 0 < Delta x) (hK1 : K1 x < 0)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (c2 : ⟪x 2 - x 4, x 3 - x 4⟫ ≤ 0) :
    0 < ⟪x 2 - x 6, x 2 - x 3⟫ := by
  have hs : 0 < s := by linarith
  obtain ⟨B, A, C, hB, hA0, hA1⟩ := seam_base0 F hs (by linarith) hx3 hg
  have hpc0 := pc0_of F hx3 hs ht1 hD hK1
  have hDv := Dv_pos C hA0 hs ht1 hpc0
  exact f62_caseCQ_coord C hB (AB_pos_of_K1 F C hx3 hD hDv hK1) hs1
    (one_sub_sB_pos F C hD hDv) h5 h60 c2

/-- Case A' closer from `K1 x < 0` (positive orientation). -/
private theorem seamA_full_K1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 1 < b3 x)
    (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hs1 : 1 < s) (hD : 0 < Delta x) (hK1 : K1 x < 0)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (z54 : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫) (z24 : ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫) :
    IsRupert (univ.image x) := by
  have hs : 0 < s := by linarith
  have h50 : x 5 ≠ x 0 := fun h => by
    have := EdgeViewLink.inj_of_fac24 F h; exact absurd this (by decide)
  exact SeamAAlt.seamA_alt F hx3 hs1 ht hD hK1 hS z24 z54
    (z26_of_seam F hs1 ht hx3 hg h43 z24)
    (SeamAAlt.z5_lt_z0_of_h5 h50 hs1 ht hx3 h5 ha5)
    (seam34_z5_lt_z6' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40' h43)

/-- **The seam route, version 11''**: `seam_route11'` with `LB / LC` replaced by `ht1 : 1 < t`
and `hd / hQ` replaced by `hK1 : K1 x < 0` (both orientations). -/
theorem seam_route11'' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hs1 : 1 < s) (ht1 : 1 < t)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hK1 : K1 x < 0) :
    IsRupert (univ.image x) := by
  obtain ⟨⟨_, -, -, -, -, ht, hx3, _⟩, hb⟩ := id hM
  rcases lt_or_gt_of_ne (SeamGeView32.Delta_ne' F) with hneg | hpos
  · refine isRupert_neg _ ?_
    let x' : Fin 7 → ℝ³ := fun i => -x i
    have himg : (univ.image x).image Neg.neg = univ.image x' := by ext v; simp [x']
    rw [himg]
    have hY : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := fY_neg (frameE_det_ne F)
    have hx3' : x' 3 - x' 0 = s • (x' 4 - x' 0) + t • (x' 5 - x' 0) := by
      simp only [x']; linear_combination (norm := module) -hx3
    have hb' : 1 < b3 x' := by unfold b3; rw [hY]; exact hb
    have hg' : gdet x' = 0 := by unfold gdet; rw [hY]; exact hg
    have hD' : 0 < Delta x' := by rw [show x' = fun i => -x i from rfl, Delta_neg']; linarith
    have hK1' : K1 x' < 0 := by unfold K1; rw [hY]; exact hK1
    have h5' : ⟪x' 5, x' 3 - x' 2⟫ = ⟪x' 0, x' 3 - x' 2⟫ := by simp only [x', i1', i2']; exact h5
    have h60' : ⟪x' 6, x' 3 - x' 2⟫ < ⟪x' 0, x' 3 - x' 2⟫ := by simp only [x', i1', i2']; exact h60
    have ha5' : ⟪x' 5 - x' 0, x' 5 - x' 2⟫ ≤ 0 := by simp only [x', i2']; exact ha5
    have ha56' : ⟪x' 5 - x' 0, x' 6 - x' 0⟫ ≤ 0 := by simp only [x', i2']; exact ha56
    have h43' : ⟪x' 4, x' 0 - x' 6⟫ ≤ ⟪x' 3, x' 0 - x' 6⟫ := by simp only [x', i1', i2']; exact h43
    have h40'' : ⟪x' 4, x' 0 - x' 6⟫ ≤ ⟪x' 0, x' 0 - x' 6⟫ := by simp only [x', i1', i2']; exact h40'
    have hS' : ¬ (frameY x' 1 0 2 6 3 0 ≤ frameY x' 1 0 2 6 4 0 ∧
        frameY x' 1 0 2 6 4 1 ≤ frameY x' 1 0 2 6 3 1 ∧
        frameY x' 1 0 2 6 4 2 ≤ frameY x' 1 0 2 6 3 2 ∧
        (frameY x' 1 0 2 6 3 0 < frameY x' 1 0 2 6 4 0 ∨
          frameY x' 1 0 2 6 4 2 < frameY x' 1 0 2 6 3 2)) := by
      rw [hY]; exact hS
    by_cases hB : ⟪x' 4, x' 4 - x' 3⟫ ≤ ⟪x' 5, x' 4 - x' 3⟫
    · have hcB : 0 ≤ ⟪x' 4 - x' 5, x' 3 - x' 4⟫ := by
        rw [show x' 3 - x' 4 = -(x' 4 - x' 3) by abel, inner_neg_right, inner_sub_left]; linarith
      exact isRupert_seam32_frame_gen (facNeg F) (by linarith) ht1 hx3' hg' hD' hK1' h60' h5'
        (f62_caseB_frame_K1 (facNeg F) hs1 ht1 hx3' hg' hD' hK1' h60' h5' ha5' ha56' h43' hcB)
    · push Not at hB
      by_cases hC : ⟪x' 4, x' 4 - x' 3⟫ ≤ ⟪x' 2, x' 4 - x' 3⟫
      · have c2 : ⟪x' 2 - x' 4, x' 3 - x' 4⟫ ≤ 0 := by
          rw [show x' 3 - x' 4 = -(x' 4 - x' 3) by abel, inner_neg_right, inner_sub_left]; linarith
        exact isRupert_seam32_frame_gen (facNeg F) (by linarith) ht1 hx3' hg' hD' hK1' h60' h5'
          (f62_caseCQ_frame_K1 (facNeg F) hs1 ht1 hx3' hg' hD' hK1' h60' h5' c2)
      · push Not at hC
        exact seamA_full_K1 x' (facNeg F) s t ht hx3' hb' hg' h5' h60' ha5' ha56' h43' h40''
          hs1 hD' hK1' hS' hB hC
  · by_cases hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫
    · have hcB : 0 ≤ ⟪x 4 - x 5, x 3 - x 4⟫ := by
        rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right, inner_sub_left]; linarith
      exact isRupert_seam32_frame_gen F (by linarith) ht1 hx3 hg hpos hK1 h60 h5
        (f62_caseB_frame_K1 F hs1 ht1 hx3 hg hpos hK1 h60 h5 ha5 ha56 h43 hcB)
    · push Not at hB
      by_cases hC : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫
      · have c2 : ⟪x 2 - x 4, x 3 - x 4⟫ ≤ 0 := by
          rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right, inner_sub_left]; linarith
        exact isRupert_seam32_frame_gen F (by linarith) ht1 hx3 hg hpos hK1 h60 h5
          (f62_caseCQ_frame_K1 F hs1 ht1 hx3 hg hpos hK1 h60 h5 c2)
      · push Not at hC
        exact seamA_full_K1 x F s t ht hx3 hb hg h5 h60 ha5 ha56 h43 h40' hs1 hpos hK1 hS hB hC

private theorem isRupert_seamGe32_pos_K1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht1 : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hD : 0 < Delta x)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫)
    (hK1 : K1 x < 0) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨B, A, C, hB, hA0, _⟩ := seam_base0 F hs (by linarith) hx3 hg
  have hDv := Dv_pos C hA0 hs ht1 (pc0_of F hx3 hs ht1 hD hK1)
  have hf62 := f62_ge_coord C hB (AB_pos_of_K1 F C hx3 hD hDv hK1)
    (one_sub_sB_pos F C hD hDv) h5 h60 h40
  exact isRupert_seam32_frame_gen F hs ht1 hx3 hg hD hK1 h60 h5 hf62

/-- `SeamGeView32.isRupert_seamGe32` with `hd` and `hQ` replaced by `hK1 : K1 x < 0` (both orientations). -/
theorem isRupert_seamGe32_K1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht1 : 1 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫)
    (hK1 : K1 x < 0) :
    IsRupert (Finset.univ.image x) := by
  rcases lt_or_gt_of_ne (SeamGeView32.Delta_ne' F) with hneg | hpos
  · refine isRupert_neg _ ?_
    let x' : Fin 7 → ℝ³ := fun i => -x i
    have himg : (Finset.univ.image x).image Neg.neg = Finset.univ.image x' := by ext v; simp [x']
    rw [himg]
    have hY : frameY x' 1 0 2 6 = frameY x 1 0 2 6 := fY_neg (frameE_det_ne F)
    refine isRupert_seamGe32_pos_K1 (facNeg F) hs ht1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [x']; linear_combination (norm := module) -hx3
    · unfold gdet; rw [hY]; exact hg
    · rw [show x' = fun i => -x i from rfl, Delta_neg']; linarith
    · simp only [x', i1', i2']; exact h5
    · simp only [x', i1', i2']; exact h60
    · simp only [x', i1', i2']; exact h40
    · unfold K1; rw [hY]; exact hK1
  · exact isRupert_seamGe32_pos_K1 F hs ht1 hx3 hg hpos h5 h60 h40 hK1

end Minimality.SeamRoute11T
