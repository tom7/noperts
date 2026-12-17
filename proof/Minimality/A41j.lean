module

public import Minimality.H38b

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.O38SubC Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b
open Filter Topology

namespace Minimality.A41j

variable {x : Fin 7 → ℝ³}

/-- `a < 1` from `CoreRestDomain`, `r > 1`, `q < 1`, `t >= 1` (A41 sec. 1a); no `C2Ctx` needed. -/
theorem a_lt_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : 1 < Yf x 3 2) (hq : Yf x 3 1 < 1) (ht1 : 1 ≤ t) : Yf x 4 0 < 1 := by
  have hs : 0 < s := hCR.2.2.2.2.1
  obtain ⟨c0, c1, c2⟩ := A38.coords_comb' F hCR
  obtain ⟨-, hb, hc⟩ := yf_pos' F 4 (by decide)
  obtain ⟨-, he, hf⟩ := yf_pos' F 5 (by decide)
  have hK := A38.K_nonneg' F hCR hr hq
  obtain ⟨e1, e2⟩ := Kc_eqs F
  have hrd := A38.rd_pf_yf' F
  have hL1 := A38.L_lt_one F
  have heq : Yf x 5 1 < Yf x 3 1 := by nlinarith [mul_pos hs hb, mul_nonneg (sub_nonneg.2 ht1) he.le]
  have hfr : Yf x 5 2 < Yf x 3 2 := by nlinarith [mul_pos hs hc, mul_nonneg (sub_nonneg.2 ht1) hf.le]
  have hL : 0 < Lc F := by
    have key : (Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2) * Lc F =
        Yf x 3 2 * (1 - Yf x 5 1) - Yf x 5 2 * (1 - Yf x 3 1) := by
      linear_combination Yf x 3 2 * e2 - Yf x 5 2 * e1
    have h3 : 0 < Yf x 3 2 * (1 - Yf x 5 1) - Yf x 5 2 * (1 - Yf x 3 1) := by
      have hr0 : 0 < Yf x 3 2 := by linarith
      nlinarith [mul_pos hr0 (sub_pos.2 heq), mul_pos (sub_pos.2 hfr) (sub_pos.2 hq)]
    by_contra hL0; push Not at hL0
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hrd.le hL0]
  have n6 : s * ((Yf x 4 0 - 1) * Lc F + Yf x 4 1 + Yf x 4 2 * Kc F) = (1 - t) * (1 - Lc F) := by
    linear_combination e1 - t * e2 - Lc F * c0 - Kc F * c2 - c1
  have hle : (Yf x 4 0 - 1) * Lc F + Yf x 4 1 + Yf x 4 2 * Kc F ≤ 0 := by
    have : s * ((Yf x 4 0 - 1) * Lc F + Yf x 4 1 + Yf x 4 2 * Kc F) ≤ 0 := by
      rw [n6]; nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_pos.2 hL1).le]
    by_contra h; push Not at h
    nlinarith [mul_pos hs h]
  have h1 : (Yf x 4 0 - 1) * Lc F < 0 := by nlinarith [mul_nonneg hc.le hK]
  by_contra ha; push Not at ha
  nlinarith [mul_nonneg (sub_nonneg.2 ha) hL.le]

/-- `JLow` is empty on `q < 1` (H38 context). -/
theorem jlow_false (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hD : RedD x F t)
    (hq : Yf x 3 1 < 1) (hJ : JLow x F) : False := by
  have ha := a_lt_one F (h38_dom hF) (h38_hr hF) hq hD.1
  have := jge_of_a_lt_one_w F hF ha hD.2.2
  exact absurd hJ.1 (not_lt.2 this)

/-- same on `B17Facts`. -/
theorem jlow_false_b17 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : B17Facts x F s t) (hD : RedD x F t)
    (hq : Yf x 3 1 < 1) (hJ : JLow x F) : False := by
  have ha := a_lt_one F (facts_dom hF) (facts_hr hF) hq hD.1
  have := jge_of_a_lt_one F hF ha hD.2.2
  exact absurd hJ.1 (not_lt.2 this)

/-- `RedD` sharpened: `R5 < 1`, and either `q = 1` or the orthogonal configuration. -/
def RedD4 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  RedD x F t ∧ R5 x < 1 ∧ (Yf x 3 1 = 1 ∨ Orth235 x F)

theorem redD4_of_h38 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t)
    (h : RedD3 x F t) : RedD4 x F t := by
  obtain ⟨hD, h5, h3⟩ := h
  refine ⟨hD, h5, ?_⟩
  rcases h3 with h3 | h3 | h3
  · exact Or.inl h3
  · exact Or.inr h3
  · exact Or.inl (by
      by_contra hne
      exact jlow_false F hF hD (lt_of_le_of_ne (h38_hq hF) hne) h3)

theorem redD4_of_b17 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : B17Facts x F s t)
    (h : RedD3 x F t) : RedD4 x F t := by
  obtain ⟨hD, h5, h3⟩ := h
  refine ⟨hD, h5, ?_⟩
  rcases h3 with h3 | h3 | h3
  · exact Or.inl h3
  · exact Or.inr h3
  · exact Or.inl (by
      by_contra hne
      exact jlow_false_b17 F hF hD (lt_of_le_of_ne (facts_hq hF) hne) h3)

/-- `H38Res` with `RedD3` replaced by `RedD4`. -/
def H38Res4 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  H38Facts x F s t ∧ Open38 x ∧
  ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧
  (((1 < t ∨ (t = 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0)) ∧
      (RedA x ∨ RedC2 x F ∨ RedD4 x F t)) ∨
   ((t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 5 < oblX2 x 3 ∧
        0 < ⟪x 2 - x 1, x 3 - x 5⟫) ∧ (RedA x ∨ RedD4 x F t)) ∨
   ((t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 3 = 1 ∧ oblX2 x 5 = 1 ∧
      (0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∨ (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0))) ∧
    (RedA x ∨ RedD4 x F t)))

theorem h38Res4_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : H38Res x F s t) : H38Res4 x F s t := by
  obtain ⟨hF, hO, h3, h6, hc⟩ := h
  refine ⟨hF, hO, h3, h6, ?_⟩
  have k := redD4_of_h38 F hF
  rcases hc with ⟨hA, hr⟩ | ⟨hA, hr⟩ | ⟨hA, hr⟩
  · refine Or.inl ⟨hA, ?_⟩
    rcases hr with r | r | r
    · exact Or.inl r
    · exact Or.inr (Or.inl r)
    · exact Or.inr (Or.inr (k r))
  · refine Or.inr (Or.inl ⟨hA, ?_⟩)
    rcases hr with r | r
    · exact Or.inl r
    · exact Or.inr (k r)
  · refine Or.inr (Or.inr ⟨hA, ?_⟩)
    rcases hr with r | r
    · exact Or.inl r
    · exact Or.inr (k r)

theorem resH38_of_res4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : H38Res4 x F s t → False) :
    H38Res x F s t → False :=
  fun hr => h (h38Res4_of F hr)

end Minimality.A41j
