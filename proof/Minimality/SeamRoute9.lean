module
public import Minimality.SeamCaseB7
public import Minimality.SeamRoute8


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.Seam356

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
  Minimality.SeamRoute6 Minimality.Seam341

open Minimality.Seam353 Minimality.Seam341
/-! ### 1. Elimination of p q r -/

theorem f3_solve {p q r d e f s t β α : ℝ} (hw : 1 - s * β ≠ 0)
    (hR1 : p - 1 = s * (β * p - α) + t * (d - 1)) (hR2 : q = s * (β * (q - 1)) + t * e)
    (hR3 : r = s * (α + β * r) + t * f) :
    p = (1 - s * α + t * (d - 1)) / (1 - s * β) ∧ q = (t * e - s * β) / (1 - s * β) ∧
      r = (s * α + t * f) / (1 - s * β) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [eq_div_iff hw]
  · linear_combination hR1
  · linear_combination hR2
  · linear_combination hR3

theorem f3det_eq {p q r d e f s t β α : ℝ} (hw : 1 - s * β ≠ 0)
    (hR1 : p - 1 = s * (β * p - α) + t * (d - 1)) (hR2 : q = s * (β * (q - 1)) + t * e)
    (hR3 : r = s * (α + β * r) + t * f) :
    f3det (ofFrame p q r d e f s t β α) (f3Zq (ofFrame p q r d e f s t β α)) =
      (s - 1) * sa1 (ofFrame p q r d e f s t β α) *
        ((ofFrame p q r d e f s t β α).L0 - (s - 1) * sa1 (ofFrame p q r d e f s t β α)) *
        (d - 1) * (ofFrame p q r d e f s t β α).dl := by
  obtain ⟨hp, hq, hr⟩ := f3_solve hw hR1 hR2 hR3
  subst hp hq hr
  simp only [f3det, f3d3, f3R01, f3R02, f3Zq, ofFrame, P1Data.L0, fDl, fL0, fL1, fL2, sdf, sL1,
    sa1]
  field_simp
  ring
/-! ### 2. Closed forms of the Cramer multipliers -/

section closed
variable {p q r d e f s t β α : ℝ} {D : P1Data}

theorem f3det_eq' (hD : D = ofFrame p q r d e f s t β α) (hw : 1 - s * β ≠ 0)
    (hR1 : p - 1 = s * (β * p - α) + t * (d - 1)) (hR2 : q = s * (β * (q - 1)) + t * e)
    (hR3 : r = s * (α + β * r) + t * f) :
    f3det D (f3Zq D) = (s - 1) * sa1 D * (D.L0 - (s - 1) * sa1 D) * (d - 1) * D.dl := by
  subst hD; exact f3det_eq hw hR1 hR2 hR3

theorem sa1_eq : sa1 D = sKe D + D.β * D.dl := by
  unfold sa1 sKe P1Data.L0; ring

theorem x_id (hD : D = ofFrame p q r d e f s t β α) (hw : 1 - s * β ≠ 0)
    (hR1 : p - 1 = s * (β * p - α) + t * (d - 1)) (hR2 : q = s * (β * (q - 1)) + t * e)
    (hR3 : r = s * (α + β * r) + t * f) :
    (D.L0 - (s - 1) * sa1 D) * (1 - s * β) = e * α + f * (1 - (s - 1) * β) := by
  obtain ⟨hp, hq, hr⟩ := f3_solve hw hR1 hR2 hR3
  subst hD hp hq hr
  simp only [ofFrame, P1Data.L0, fDl, fL0, fL1, fL2, sa1]
  field_simp
  ring

theorem c3_eq (hD : D = ofFrame p q r d e f s t β α) (hw : 1 - s * β ≠ 0)
    (hR1 : p - 1 = s * (β * p - α) + t * (d - 1)) (hR2 : q = s * (β * (q - 1)) + t * e)
    (hR3 : r = s * (α + β * r) + t * f) :
    D.c3 = -(s * α * D.dl) := by
  obtain ⟨hp, hq, hr⟩ := f3_solve hw hR1 hR2 hR3
  subst hD hp hq hr
  simp only [ofFrame, P1Data.L0, fDl, fL0, fL1, fL2, sa1]
  field_simp
  ring

theorem sKe_eq (hD : D = ofFrame p q r d e f s t β α) {a b : ℝ}
    (R4 : a - 1 = β * p - α) (R5 : b = β * (q - 1)) :
    sKe D = b * (d - 1) + e * (1 - a) := by
  subst hD R5
  have : a = 1 + β * p - α := by linarith
  subst this
  simp only [sKe, ofFrame, fL2]; ring

theorem sKf_eq (hD : D = ofFrame p q r d e f s t β α) {a c : ℝ}
    (R4 : a - 1 = β * p - α) (R6 : c = α + β * r) :
    sKf D = c * (d - 1) + f * (1 - a) := by
  subst hD R6
  have : a = 1 + β * p - α := by linarith
  subst this
  simp only [sKf, sdf, sL1, ofFrame, P1Data.L0, fDl, fL0, fL1, fL2]; ring

theorem f3mz_eq (hD : D = ofFrame p q r d e f s t β α) (hw : 1 - s * β ≠ 0)
    (hR1 : p - 1 = s * (β * p - α) + t * (d - 1)) (hR2 : q = s * (β * (q - 1)) + t * e)
    (hR3 : r = s * (α + β * r) + t * f)
    (hdet : f3det D (f3Zq D) ≠ 0) (h2 : sa1 D + f ≠ 0) :
    f3mz D (f3Zq D) = D.dl * f / (sa1 D + f) := by
  unfold f3mz
  rw [div_eq_div_iff hdet h2, f3det_eq' hD hw hR1 hR2 hR3]
  obtain ⟨hp, hq, hr⟩ := f3_solve hw hR1 hR2 hR3
  subst hD hp hq hr
  simp only [f3d3, f3R01, f3R02, f3Zq, x5W, ofFrame, P1Data.L0, P1Data.T11, P1Data.T22,
    P1Data.T33, P1Data.T12, P1Data.T23, fDl, fL0, fL1, fL2, sdf, sL1, spr, sa1]
  field_simp
  ring

theorem f3n1_eq (hD : D = ofFrame p q r d e f s t β α) (hw : 1 - s * β ≠ 0)
    (hR1 : p - 1 = s * (β * p - α) + t * (d - 1)) (hR2 : q = s * (β * (q - 1)) + t * e)
    (hR3 : r = s * (α + β * r) + t * f)
    (hdet : f3det D (f3Zq D) ≠ 0) (h2 : e * (d - 1) * D.dl * (sa1 D + f) ≠ 0) :
    f3n1 D (f3Zq D) = sKe D * (s - 1) * ((d + e - 1) * sa1 D + f * sKe D) /
      (e * (d - 1) * D.dl * (sa1 D + f)) := by
  unfold f3n1
  rw [div_eq_div_iff hdet h2, f3det_eq' hD hw hR1 hR2 hR3]
  obtain ⟨hp, hq, hr⟩ := f3_solve hw hR1 hR2 hR3
  subst hD hp hq hr
  simp only [f3d3, f3R01, f3R02, f3Zq, x5W, ofFrame, P1Data.L0, P1Data.T11, P1Data.T22,
    P1Data.T33, P1Data.T12, P1Data.T23, fDl, fL0, fL1, fL2, sdf, sL1, spr, sa1, sKe]
  field_simp
  ring

theorem f3n2_eq (hD : D = ofFrame p q r d e f s t β α) (hw : 1 - s * β ≠ 0)
    (hR1 : p - 1 = s * (β * p - α) + t * (d - 1)) (hR2 : q = s * (β * (q - 1)) + t * e)
    (hR3 : r = s * (α + β * r) + t * f)
    (hdet : f3det D (f3Zq D) ≠ 0) (h2 : e * (d - 1) * D.dl * (sa1 D + f) ≠ 0) :
    f3n2 D (f3Zq D) = sKf D * (s - 1) * ((d + e - 1) * sa1 D + f * sKe D) /
      (e * (d - 1) * D.dl * (sa1 D + f)) := by
  unfold f3n2
  rw [div_eq_div_iff hdet h2, f3det_eq' hD hw hR1 hR2 hR3]
  obtain ⟨hp, hq, hr⟩ := f3_solve hw hR1 hR2 hR3
  subst hD hp hq hr
  simp only [f3d3, f3R01, f3R02, f3Zq, x5W, ofFrame, P1Data.L0, P1Data.T11, P1Data.T22,
    P1Data.T33, P1Data.T12, P1Data.T23, fDl, fL0, fL1, fL2, sdf, sL1, spr, sa1, sKe, sKf]
  field_simp
  ring

end closed
/-! ### 3. Positivity of the F3a multipliers from the frame facts -/

/-- Frame facts of the seam (`x3 = (p,q,r)`, `x4 = (a,b,c)`, `x5 = (d,e,f)` in the frame
`(x0 - x1, x2 - x1, x6 - x1)`), as they are available on the F3a branch. -/
structure FrameF (p q r a b c d e f s t β α : ℝ) : Prop where
  c1 : p - 1 = s * (a - 1) + t * (d - 1)
  c2 : q = s * b + t * e
  c3 : r = s * c + t * f
  R4 : a - 1 = β * p - α
  R5 : b = β * (q - 1)
  R6 : c = α + β * r
  hs : 1 < s
  hd : 1 < d
  he : 0 < e
  hf : 0 < f
  hα : 0 < α
  hβ : 0 < β
  hb : 0 < b
  hc : 0 < c
  ha : a ≤ 1
  hΔ : 0 < fDl p q r d e f

theorem FrameF.hR1 {p q r a b c d e f s t β α : ℝ} (F : FrameF p q r a b c d e f s t β α) :
    p - 1 = s * (β * p - α) + t * (d - 1) := by rw [← F.R4]; exact F.c1

theorem FrameF.hR2 {p q r a b c d e f s t β α : ℝ} (F : FrameF p q r a b c d e f s t β α) :
    q = s * (β * (q - 1)) + t * e := by rw [← F.R5]; exact F.c2

theorem FrameF.hR3 {p q r a b c d e f s t β α : ℝ} (F : FrameF p q r a b c d e f s t β α) :
    r = s * (α + β * r) + t * f := by rw [← F.R6]; exact F.c3

theorem FrameF.hw {p q r a b c d e f s t β α : ℝ} (F : FrameF p q r a b c d e f s t β α) :
    0 < 1 - s * β := by
  have h := c6_id F.hR1 F.hR2 F.hR3
  have h6 : 0 < d + e + f - 1 := by linarith [F.hd, F.he, F.hf]
  have hΔ := F.hΔ
  unfold fDl at hΔ
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hΔ.le (neg_nonneg.2 hc)]

/-- F3a: every sign literal except those of `ma` and `c` follows from the frame facts. -/
theorem f3a_pure {p q r a b c d e f s t β α : ℝ} (F : FrameF p q r a b c d e f s t β α)
    {D : P1Data} (hD : D = ofFrame p q r d e f s t β α) :
    0 < D.dl ∧ f3det D (f3Zq D) ≠ 0 ∧ D.c3 ≠ 0 ∧ 0 ≤ f3n1 D (f3Zq D) ∧ 0 ≤ f3n2 D (f3Zq D) ∧
      0 < f3mz D (f3Zq D) := by
  have hw := F.hw
  have hw' : 1 - s * β ≠ 0 := hw.ne'
  have hdl : 0 < D.dl := by subst hD; exact F.hΔ
  have hs1 : 0 < s - 1 := sub_pos.2 F.hs
  have hd1 : 0 < d - 1 := sub_pos.2 F.hd
  have hKe : 0 < sKe D := by
    rw [sKe_eq hD F.R4 F.R5]
    nlinarith [mul_pos F.hb hd1, mul_nonneg F.he.le (sub_nonneg.2 F.ha)]
  have hKf : 0 < sKf D := by
    rw [sKf_eq hD F.R4 F.R6]
    nlinarith [mul_pos F.hc hd1, mul_nonneg F.hf.le (sub_nonneg.2 F.ha)]
  have ha1 : 0 < sa1 D := by
    rw [sa1_eq]; nlinarith [mul_pos (show 0 < D.β from by subst hD; exact F.hβ) hdl]
  have hx : 0 < D.L0 - (s - 1) * sa1 D := by
    have h := x_id hD hw' F.hR1 F.hR2 F.hR3
    have h1 : (s - 1) * β < 1 := by nlinarith [F.hβ]
    have h2 : 0 < e * α + f * (1 - (s - 1) * β) := by
      nlinarith [mul_pos F.he F.hα, mul_pos F.hf (sub_pos.2 h1)]
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.2 hc) hw.le]
  have hdetp : 0 < (s - 1) * sa1 D * (D.L0 - (s - 1) * sa1 D) * (d - 1) * D.dl := by positivity
  have hdet : f3det D (f3Zq D) ≠ 0 := by
    rw [f3det_eq' hD hw' F.hR1 F.hR2 F.hR3]; exact hdetp.ne'
  have hden : 0 < e * (d - 1) * D.dl * (sa1 D + f) := by
    have := F.he; have := F.hf; positivity
  have hnum : 0 < ((d + e - 1) * sa1 D + f * sKe D) := by
    have := F.he; have := F.hf; have : 0 < d + e - 1 := by linarith [F.hd]
    positivity
  refine ⟨hdl, hdet, ?_, ?_, ?_, ?_⟩
  · rw [c3_eq hD hw' F.hR1 F.hR2 F.hR3]
    have := F.hα; have := mul_pos (mul_pos (by linarith [F.hs] : 0 < s) F.hα) hdl
    linarith
  · rw [f3n1_eq hD hw' F.hR1 F.hR2 F.hR3 hdet hden.ne']
    exact (div_pos (mul_pos (mul_pos hKe hs1) hnum) hden).le
  · rw [f3n2_eq hD hw' F.hR1 F.hR2 F.hR3 hdet hden.ne']
    exact (div_pos (mul_pos (mul_pos hKf hs1) hnum) hden).le
  · have h2 : 0 < sa1 D + f := by linarith [F.hf]
    rw [f3mz_eq hD hw' F.hR1 F.hR2 F.hR3 hdet h2.ne']
    exact div_pos (mul_pos hdl F.hf) h2

/-- The F3a literals with only `ma` and `c` left. -/
def F3aLits' (D : P1Data) : Prop := 0 ≤ f3ma D (f3Zq D) ∧ 0 ≤ f3c D (f3Zq D)

theorem F3aLits_of {p q r a b c d e f s t β α : ℝ} (F : FrameF p q r a b c d e f s t β α)
    {D : P1Data} (hD : D = ofFrame p q r d e f s t β α) (L : F3aLits' D) : F3aLits D := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := f3a_pure F hD
  exact ⟨h1, h2, h3, h4, h5, L.1, h6, L.2⟩
/-! ### 4. The frame facts from the seam hypotheses, and F3a with `ma`, `c` only -/

theorem Delta_ne' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Delta x ≠ 0 := by
  have T := type24OfFac F
  have h : Delta x = det24 x := by
    simp [Delta, det24, vol3, det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  rw [h]; exact T.det_ne

/-- `coords3_eq` for a nonzero (not necessarily positive) determinant. -/
theorem coords3_eq' {E0 E1 E2 : ℝ³} (hΔ : Minimality.Split.det3 E0 E1 E2 ≠ 0)
    {u0 u1 u2 w0 w1 w2 : ℝ}
    (h : u0 • E0 + u1 • E1 + u2 • E2 = w0 • E0 + w1 • E1 + w2 • E2) :
    u0 = w0 ∧ u1 = w1 ∧ u2 = w2 := by
  rcases lt_or_gt_of_ne hΔ with hn | hp
  · have hd : 0 < Minimality.Split.det3 (-E0) E1 E2 := by
      have : Minimality.Split.det3 (-E0) E1 E2 = -Minimality.Split.det3 E0 E1 E2 := by
        unfold Minimality.Split.det3; simp; ring
      rw [this]; linarith
    have h' : (-u0) • (-E0) + u1 • E1 + u2 • E2 = (-w0) • (-E0) + w1 • E1 + w2 • E2 := by
      simpa only [smul_neg, neg_smul, neg_neg] using h
    obtain ⟨a, b, c⟩ := coords3_eq hd h'
    exact ⟨by linarith, b, c⟩
  · exact coords3_eq hp h

theorem frameF_x {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : Minimality.H24K.SAT.OB1 x)
    {s t : ℝ} (hs1 : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 1 < b3 x)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t) {α β : ℝ}
    (hq : x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2)) :
    FrameF (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2)
      (frameY x 1 0 2 6 4 0) (frameY x 1 0 2 6 4 1) (frameY x 1 0 2 6 4 2)
      (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) s t β α := by
  have hs : 0 < s := by linarith
  have H := facts_of_fac F hs ht hx3
  have D := fd_of F hx3
  obtain ⟨c1, c2, c3⟩ := Minimality.SeamRoute3.coords3 F hs ht hx3
  obtain ⟨hA6, -⟩ := Minimality.SeamRoute3.facts_poly H
  have hE := frameE_det_ne F
  have dd := frame_decomp209 hE
  have S := seam_facts F hO hx3 h5 hq
  have hdet : Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := by
    have h : Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = Delta x := by
      simp [Delta, det3, Minimality.Split.det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
    rw [h]; exact Delta_ne' F
  have l1 : (frameY x 1 0 2 6 4 0 - 1) • (x 0 - x 1) + frameY x 1 0 2 6 4 1 • (x 2 - x 1)
      + frameY x 1 0 2 6 4 2 • (x 6 - x 1) = x 4 - x 0 := by
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, dd 4]; module
  have l2 : x 4 - x 0 = (β * frameY x 1 0 2 6 3 0 - α) • (x 0 - x 1)
      + (β * (frameY x 1 0 2 6 3 1 - 1)) • (x 2 - x 1)
      + (α + β * frameY x 1 0 2 6 3 2) • (x 6 - x 1) := by
    rw [hq, show x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) by abel, S.hv1]; module
  obtain ⟨R4, R5, R6⟩ := coords3_eq' hdet (l1.trans l2)
  have hb' : 1 < frameY x 1 0 2 6 3 1 := hb
  have hβ : 0 < β := by
    have h1 := D.hb
    rw [R5] at h1
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.2 hc) (sub_pos.2 hb').le]
  have hα : 0 < α := seam_alpha_pos F hβ hq h60 h40'
  have hDv : 0 < frameY x 1 0 2 6 5 1 * (frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 2)
      - (frameY x 1 0 2 6 3 1 - 1) * (frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 2 - 1) := by
    rw [Minimality.SeamRoute3.Dv_eq c1 c2 c3]
    nlinarith [mul_pos hs (Minimality.SeamRoute3.facts_poly H).1, D.c6]
  have ha1 := Minimality.SeamRoute3.a_le_one F hs ht (by linarith) hx3 hd hQ
  exact ⟨by linarith, by linarith, by linarith, R4, R5, R6, hs1, hd, D.he, D.hf, hα, hβ, D.hb,
    D.hc, ha1, hDv⟩

/-- **F3a** (view 34, `z2 < z0`, case A'): only the signs of `ma` and `c` remain as literals. -/
theorem seam34_z2_lt_z0_F3a' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : Minimality.H24K.SAT.OB1 x) {s t : ℝ} (hs1 : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : 1 < b3 x) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (hC : ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫)
    (lits : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      F3aLits' (D53 x s t β α)) :
    ⟪x 2, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ :=
  seam34_z2_lt_z0_F3a F hO hx3 hb hg h5 ha5 hC (fun α β hq =>
    F3aLits_of (frameF_x F hO hs1 ht hx3 hb h5 h60 h40' hd hQ hq) rfl (lits α β hq))
/-! ### 5. The seam route with the reduced F3a alternative -/

/-- `SeamLitsA8` with the F3a alternative replaced by `F3aLits'` (only `ma`, `c` literals). -/
structure SeamLitsA9 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  z26 :
    (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → (D53 x s t β α).Lits) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → H21Lits (D53 x s t β α)) ∨
    (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      PcLits (D53 x s t β α) (p1T (D53 x s t β α)))
  z20 :
    (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      (D53 x s t β α).Lits ∧ (D53 x s t β α).dl ≤ (D53 x s t β α).m43) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
        H21Lits (D53 x s t β α) ∧ (D53 x s t β α).dl ≤ h21m43 (D53 x s t β α)) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
        X5Lits (D53 x s t β α)
          ⟨-((s - 1) * β ^ 2), -((s - 1) * α ^ 2), t, 2 * (s - 1) * α * β, (t - s + 1) * α⟩) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧
      (∀ β α : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → (s - 1) * β < 1) ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
        X5Lits (D53 x s t β α)
          ⟨-((s - 1) * β * (1 - (s - 1) * β)), (s - 1) ^ 2 * α ^ 2, t ^ 2,
            -((s - 1) * α * (2 * (s - 1) * β - 1)), -(2 * t * (s - 1) * α)⟩) ∨
    (⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ ∧ C12Hyp (frameY x 1 0 2 6) ∧
      ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
        C12Lits (D53 x s t β α) (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 0)
          (Minimality.SeamRowC12346.Fk (frameY x 1 0 2 6) 1)) ∨
    (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → F3aLits' (D53 x s t β α)) ∨
    (∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → F1Lits (D53 x s t β α))


theorem SeamLitsA9.toA8 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hO : Minimality.H24K.SAT.OB1 x) (hs1 : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 1 < b3 x)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (L : SeamLitsA9 x F s t) : SeamLitsA8 x F s t := by
  refine ⟨L.z26, ?_⟩
  rcases L.z20 with h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    intro α β hq
    exact F3aLits_of (frameF_x F hO hs1 ht hx3 hb h5 h60 h40' hd hQ hq) rfl (h α β hq)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

theorem seam_route9 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (LA : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ →
      SeamLitsA9 x F s t)
    (LB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ → SeamLitsB6 x F s t ∨ SeamLitsB7 x F s t)
    (LC : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 2, x 4 - x 3⟫ →
      SeamLitsC5 x F s t) :
    IsRupert (univ.image x) := by
  obtain ⟨⟨hO, -, -, -, -, ht, hx3, -⟩, hb⟩ := id hM
  exact seam_route8 x F s t hM hg h5 h60 ha5 ha56 h43 h40' hd hs1 hS hQ
    (fun h1 h2 => (LA h1 h2).toA8 hO hs1 ht hx3 hb h5 h60 h40' hd hQ) LB LC
/-! ### 6. Satisfiability: shape s208seamR6P103_009051 -/

example :
    let p : ℝ := 39530034134316988528773 / 38691502669550000000000
    let q : ℝ := 426650817382855289966941 / 386915026695500000000000
    let r : ℝ := 2517523152993795610874167 / 773830053391000000000000
    let a : ℝ := 46059 / 50000
    let b : ℝ := 30403 / 500000
    let c : ℝ := 2609961 / 1000000
    let d : ℝ := 1030059 / 1000000
    let e : ℝ := 62203 / 200000
    let f : ℝ := 38039 / 200000
    let s : ℝ := 1002417 / 1000000
    let t : ℝ := 2591947000000 / 773830053391
    let β : ℝ := 773830053391000000 / 1306969400630046047
    let α : ℝ := 893616010844000000 / 1306969400630046047
    FrameF p q r a b c d e f s t β α ∧ F3aLits' (ofFrame p q r d e f s t β α) ∧
      F3aLits (ofFrame p q r d e f s t β α) := by
  intro p q r a b c d e f s t β α
  have hF : FrameF p q r a b c d e f s t β α := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [fDl, p, q, r, a, b, c, d, e, f, s, t, β, α]
  have hL : F3aLits' (ofFrame p q r d e f s t β α) := by
    simp only [F3aLits', f3ma, f3c, f3det, f3n1, f3n2, f3mz, f3d3, f3R01, f3R02, f3Zq,
      f3Rha, x5W, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.L0,
      ofFrame, fDl, fL0, fL1, fL2, sdf, sL1, spr, p, q, r, d, e, f, s, t, β, α]
    norm_num
  exact ⟨hF, hL, F3aLits_of hF rfl hL⟩

/-- Closed forms of `ma` and `c` in the same variables (for a positivity consult): the Cramer
multipliers are substituted, `ma = (T23 - R01.z23 n1 - R02.z23 n2 - Z.z23 mz) / c3`. -/
theorem f3ma_formula (D : P1Data) :
    f3ma D (f3Zq D) = ((x5W D).T23 - (f3R01 D).z23 * f3n1 D (f3Zq D)
      - (f3R02 D).z23 * f3n2 D (f3Zq D) - (f3Zq D).z23 * f3mz D (f3Zq D)) / D.c3 := rfl
end Minimality.Seam356
