module

public import Minimality.A586
public import Minimality.A8
public import Minimality.FootView012

/-!
# A590: `A8.pkg2` discharges most of `A586.OpenA583Rest` (Carbon A590, w727/A590.md)

Pure algebra: `pdM`, `thm1`, `thm1b`, `thm2`.  Geometry: `core_facts`, `alpha_neg`, `h4_lt_one`, `h4_lt_h6`,
`bd_pos`.  Remainder `Rem590` (SAMPLED).
-/

@[expose] public section

namespace Minimality.A590

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.FootView126
  Minimality.FootView025 Minimality.LC126Red Minimality.TailK2Close Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.H24K.SAT Minimality.Frame Minimality.CoverOB1
  Minimality.T24.Corner Minimality.T24.Sym Minimality.C2Tie Minimality.A583
  Minimality.FootView012b Minimality.A586 Minimality.FootView012 Minimality.ChainAssembly

variable {x : Fin 7 → ℝ³}

/-! ### Pure algebra -/

/-- `PD_M`: `γ < M (-α)`. -/
theorem pdM {G00 G11 G22 g01 g02 g12 f o5 M A B dl α γ : ℝ}
    (hA : A = G11 - g01) (hB : B = G00 - g01) (hdl : dl = (-g02) - (-g12))
    (hD01 : 0 < G00 * G11 - g01 ^ 2) (hf : 0 < f)
    (hdet : 0 < G00 * G11 * G22 + 2 * g01 * g02 * g12 - G00 * g12 ^ 2 - G11 * g02 ^ 2 - G22 * g01 ^ 2)
    (hAB : 0 < A + B)
    (hM : M * (G00 * G11 - g01 ^ 2) = A * (-g02) + B * (-g12))
    (hα : α = (-(f * (A * o5 + dl))) * G00 + (-(f * (B * o5 - dl))) * g01 + (-(f * (A + B))) * g02)
    (hγ : γ = (-(f * (A * o5 + dl))) * g02 + (-(f * (B * o5 - dl))) * g12 + (-(f * (A + B))) * G22) :
    γ < M * (-α) := by
  have key : (A * (-g02) + B * (-g12)) * (-α) - (G00 * G11 - g01 ^ 2) * γ =
      f * ((A + B) * (G00 * G11 * G22 + 2 * g01 * g02 * g12 - G00 * g12 ^ 2 - G11 * g02 ^ 2 -
        G22 * g01 ^ 2)) := by
    rw [hα, hγ]; subst hA hB hdl; ring
  have h1 : (G00 * G11 - g01 ^ 2) * (M * (-α) - γ) = f * ((A + B) * (G00 * G11 * G22 + 2 * g01 * g02 * g12 -
      G00 * g12 ^ 2 - G11 * g02 ^ 2 - G22 * g01 ^ 2)) := by
    rw [← key, ← hM]; ring
  have h2 : 0 < (G00 * G11 - g01 ^ 2) * (M * (-α) - γ) := by
    rw [h1]; exact mul_pos hf (mul_pos hAB hdet)
  have := (pos_iff_pos_of_mul_pos h2).1 hD01
  linarith

theorem thm1 {a b c M α γ : ℝ} (hc : 0 < c) (hP2 : c * M ≤ a + b - 1) (hα : α < 0)
    (hγ : γ < M * (-α)) : (a + b - 1) * α + c * γ < 0 := by
  nlinarith [mul_lt_mul_of_pos_left hγ hc, mul_nonneg (sub_nonneg.2 hP2) (neg_nonneg.2 hα.le)]

theorem thm1b {a b c M α γ : ℝ} (hc : 1 ≤ c) (hM0 : 0 ≤ M) (hP2 : c * M ≤ a + b - 1) (hα : α < 0)
    (hγ : γ < M * (-α)) : (a + b) * α + (c - 1) * γ < 0 := by
  have h1 : (c - 1) * γ ≤ (c - 1) * (M * (-α)) := mul_le_mul_of_nonneg_left hγ.le (by linarith)
  have h2 : 0 < (a + b) - (c - 1) * M := by nlinarith
  nlinarith [mul_pos h2 (neg_pos.2 hα)]

theorem thm2 {G00 G11 G22 h01 h02 h12 o4 : ℝ} (hG00 : 0 < G00) (hG11 : 0 < G11) (h01p : 0 ≤ h01)
    (h02p : 0 ≤ h02) (ho4 : 0 < o4) (hbox : G11 + h01 ≤ o4 * (G00 + h01))
    (hn4 : o4 * (G22 + h12) < G11 + h12) (hpd : h12 ^ 2 < G11 * G22) :
    0 < G00 + h01 + h02 - h12 := by
  by_contra hcon
  push Not at hcon
  have hh12 : G00 + h01 ≤ h12 := by linarith
  have hh12p : 0 < h12 := by linarith
  rcases le_or_gt 1 o4 with h1 | h1
  · have e1 : o4 * G22 < G00 := by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hh12)]
    have e2 : o4 * (G11 * G22) < G00 * G11 := by nlinarith [mul_pos hG11 (sub_pos.2 e1)]
    have e3 : G00 * G11 ≤ G00 * (o4 * G00 + (o4 - 1) * h01) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hG00.le
    have e4 : (G00 + h01) ^ 2 ≤ h12 ^ 2 := by nlinarith
    have e5 : 0 ≤ G00 * h01 := mul_nonneg hG00.le h01p
    have e6 : 0 ≤ h01 ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left e4 ho4.le, mul_nonneg ho4.le e5, mul_nonneg ho4.le e6]
  · have e1 : G11 ≤ o4 * h12 := by nlinarith [mul_nonneg (sub_nonneg.2 h1.le) h01p]
    have e2 : o4 * G22 < h12 := by nlinarith
    have e3 : o4 * (G11 * G22) < G11 * h12 := by nlinarith [mul_pos hG11 (sub_pos.2 e2)]
    nlinarith [mul_le_mul_of_nonneg_right e1 hh12p.le]

/-! ### Geometry -/

theorem gram_facts (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    0 < Gm x 0 0 ∧ 0 < Gm x 1 1 ∧ 0 < Gm x 2 2 ∧ Gm x 0 1 ≤ 0 ∧ Gm x 0 2 ≤ 0 ∧ Gm x 1 2 ≤ 0 ∧
      0 < Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2 := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h21 : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h61 : x 6 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  refine ⟨by simpa [Gm, frameGram] using real_inner_self_pos.mpr h01,
    by simpa [Gm, frameGram] using real_inner_self_pos.mpr h21,
    by simpa [Gm, frameGram] using real_inner_self_pos.mpr h61,
    by simpa [Gm, frameGram] using hO.1, by simpa [Gm, frameGram] using hO.2.1,
    by simpa [Gm, frameGram] using hO.2.2, ?_⟩
  have := (v126_pos_of_ob1 F hO).2.2.1
  unfold M00_126 at this; exact this

theorem core_facts {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1) :
    0 ≤ mu012 x ∧ Yf x 4 2 * mu012 x ≤ Yf x 4 0 + Yf x 4 1 - 1 ∧ mu012 x < o5_of x ∧ BoxL1 x F := by
  obtain ⟨hbox, h4, -, h5⟩ := Minimality.A8.pkg2 hCR hr
  have hv := v012_pos_of_ob1 F hCR.1
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hv.2.2.1.ne'
  have hM0 : 0 ≤ mu012 x := by rw [mu012_eq]; exact hv.2.2.2
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have hf := H.p52
  rw [h012_eq F hM22] at h4 h5
  refine ⟨hM0, by nlinarith, ?_, hbox⟩
  have ho := o5f F
  have : Yf x 5 2 * mu012 x < Yf x 5 2 * o5_of x := by rw [ho]; linarith
  exact lt_of_mul_lt_mul_left this hf.le

/-- `α` through `μ`. -/
theorem alpha_M (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    ⟪x 0 - x 1, V025 x⟫ = -(Yf x 5 2 * ((Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) * (o5_of x - mu012 x))) := by
  have hD := (v012_pos_of_ob1 F hO).2.2.1
  have hM : mu012 x * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) =
      (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) := by
    rw [mu012_eq]; exact div_mul_cancel₀ _ hD.ne'
  rw [alpha_eq x]
  unfold A025 B025 delta012
  linear_combination (-Yf x 5 2) * hM

theorem alpha_neg {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1) :
    ⟪x 0 - x 1, V025 x⟫ < 0 := by
  obtain ⟨-, -, h3, -⟩ := core_facts hCR hr
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have hD := (v012_pos_of_ob1 F hCR.1).2.2.1
  rw [alpha_M F hCR.1]
  have := mul_pos H.p52 (mul_pos hD (sub_pos.2 h3))
  linarith

theorem gamma_M {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    ⟪x 6 - x 1, V025 x⟫ < mu012 x * (-⟪x 0 - x 1, V025 x⟫) := by
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have hv := v012_pos_of_ob1 F hCR.1
  have hAB : 0 < (Gm x 1 1 - Gm x 0 1) + (Gm x 0 0 - Gm x 0 1) := by linarith [hv.1, hv.2.1]
  have hM : mu012 x * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) =
      (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) := by
    rw [mu012_eq]; exact div_mul_cancel₀ _ hv.2.2.1.ne'
  exact pdM (A := A025 x) (B := B025 x) (dl := delta012 x) rfl rfl rfl hv.2.2.1 H.p52 (gm_det_pos' F)
    hAB hM (alpha_eq x) (gamma_eq x)

theorem sub_V (x : Fin 7 → ℝ³) (i j : Fin 7) :
    ⟪x i - x j, V025 x⟫ = ⟪x i - x 1, V025 x⟫ - ⟪x j - x 1, V025 x⟫ := by
  rw [← inner_sub_left]; congr 1; abel

/-- `Den * h_i` in foot coordinates. -/
theorem den_h (F : S0xFac 9 s0x_S24 x) (hDn : Den025 x ≠ 0) (i : Fin 7) :
    Den025 x * h025 x i =
      ((Yf x i 0 + Yf x i 1) * ⟪x 0 - x 1, V025 x⟫ + Yf x i 2 * ⟪x 6 - x 1, V025 x⟫) -
      ((Yf x 5 0 + Yf x 5 1) * ⟪x 0 - x 1, V025 x⟫ + Yf x 5 2 * ⟪x 6 - x 1, V025 x⟫) := by
  have hh : ∀ j, ⟪x j - x 5, V025 x⟫ = Den025 x * h025 x j := fun j => by unfold h025; field_simp
  have h2 := (h025_502 F hDn).2.2
  have hden : Den025 x = ⟪x 0 - x 1, V025 x⟫ - ⟪x 5 - x 1, V025 x⟫ := by rw [Den025, sub_V]
  have e2 := hh 2; rw [h2, mul_one, sub_V] at e2
  have hb2 : ⟪x 2 - x 1, V025 x⟫ = ⟪x 0 - x 1, V025 x⟫ := by linarith
  have i5 := a586_inner_Yf F 5
  have ii := a586_inner_Yf F i
  rw [← hh, sub_V, ii, i5, hb2]; ring

theorem den_eq (F : S0xFac 9 s0x_S24 x) (hDn : Den025 x ≠ 0) :
    Den025 x = ⟪x 0 - x 1, V025 x⟫ -
      ((Yf x 5 0 + Yf x 5 1) * ⟪x 0 - x 1, V025 x⟫ + Yf x 5 2 * ⟪x 6 - x 1, V025 x⟫) := by
  have h2 := (h025_502 F hDn).2.2
  have hh : ⟪x 2 - x 5, V025 x⟫ = Den025 x * h025 x 2 := by unfold h025; field_simp
  have hden : Den025 x = ⟪x 0 - x 1, V025 x⟫ - ⟪x 5 - x 1, V025 x⟫ := by rw [Den025, sub_V]
  have e2 := hh; rw [h2, mul_one, sub_V] at e2
  have hb2 : ⟪x 2 - x 1, V025 x⟫ = ⟪x 0 - x 1, V025 x⟫ := by linarith
  have i5 := a586_inner_Yf F 5
  rw [hden, i5, hb2]; ring

theorem lt_of_den {D u v : ℝ} (hD : 0 < D) (h : D * u < D * v) : u < v := lt_of_mul_lt_mul_left h hD.le

theorem h6_coords {s t : ℝ} (H : Facts (Yf x) s t) : Yf x 6 0 = 0 ∧ Yf x 6 1 = 0 ∧ Yf x 6 2 = 1 := by
  have h := H.hY6
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun h 0; simpa using this
  · have := congrFun h 1; simpa using this
  · have := congrFun h 2; simpa using this

theorem h4_lt_one {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1) :
    h025 x 4 < 1 := by
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  obtain ⟨-, -, hDen⟩ := v025_fixed_02 F hCR.1 H
  have hDn := hDen.ne'
  obtain ⟨-, hP2, -, -⟩ := core_facts hCR hr
  have hT := thm1 H.p42 hP2 (alpha_neg hCR hr) (gamma_M hCR)
  have e4 := den_h F hDn 4
  have e0 := den_eq F hDn
  apply lt_of_den hDen
  rw [mul_one]
  nlinarith

theorem h4_lt_h6 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1)
    (hc : 1 ≤ Yf x 4 2) : h025 x 4 < h025 x 6 := by
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  obtain ⟨-, -, hDen⟩ := v025_fixed_02 F hCR.1 H
  have hDn := hDen.ne'
  obtain ⟨hM0, hP2, -, -⟩ := core_facts hCR hr
  have hT := thm1b (a := Yf x 4 0) (b := Yf x 4 1) hc hM0 hP2 (alpha_neg hCR hr) (gamma_M hCR)
  have e4 := den_h F hDn 4
  have e6 := den_h F hDn 6
  obtain ⟨z0, z1, z2⟩ := h6_coords H
  rw [z0, z1, z2] at e6
  apply lt_of_den hDen
  nlinarith

/-- `γ ≥ 0`, `c ≤ 1` also gives `h4 < h6`. -/
theorem h4_lt_h6_of_gamma {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : Yf x 3 2 ≤ 1) (hc : Yf x 4 2 ≤ 1) (hg : 0 ≤ ⟪x 6 - x 1, V025 x⟫) : h025 x 4 < h025 x 6 := by
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  obtain ⟨-, -, hDen⟩ := v025_fixed_02 F hCR.1 H
  have hDn := hDen.ne'
  have hα := alpha_neg hCR hr
  have e4 := den_h F hDn 4
  have e6 := den_h F hDn 6
  obtain ⟨z0, z1, z2⟩ := h6_coords H
  rw [z0, z1, z2] at e6
  apply lt_of_den hDen
  nlinarith [mul_nonneg (sub_nonneg.2 hc) hg, mul_pos (add_pos H.p40 H.p41) (neg_pos.2 hα)]

theorem boxL1_gram (F : S0xFac 9 s0x_S24 x) (hb : 0 < Yf x 4 1) (h : ⟪F.N 4, V012 x⟫ ≤ 0) :
    A025 x ≤ omega4 x * B025 x := by
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have ev44 := fac_eval_Yf F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev44
  have hf42 : Yf x 4 1 * ⟪F.N 4, x 2 - x 1⟫ = (1 - Yf x 4 0 - Yf x 4 2) * (-F.f 4 (x 1)) := by
    rw [F.inner_sub]; linear_combination -ev44
  have hV : Yf x 4 1 * ⟪F.N 4, V012 x⟫ =
      (-F.f 4 (x 1)) * (Yf x 4 1 * A025 x - (Yf x 4 0 + Yf x 4 2 - 1) * B025 x) := by
    rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 4 0 1, F.zero 4 0 (by decide), zero_sub]
    unfold A025 B025
    linear_combination (Gm x 0 0 - Gm x 0 1) * hf42
  have h1 : Yf x 4 1 * ⟪F.N 4, V012 x⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le h
  rw [hV] at h1
  have h2 : Yf x 4 1 * A025 x - (Yf x 4 0 + Yf x 4 2 - 1) * B025 x ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith [mul_pos hk4 hc]
  rw [omega4_yf F, div_mul_eq_mul_div, le_div_iff₀ hb]; nlinarith

theorem n4_gram (F : S0xFac 9 s0x_S24 x) (hb : 0 < Yf x 4 1) (hn4 : 0 < ⟪F.N 4, V126 x⟫) :
    omega4 x * A126 x < B126 x := by
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have ev44 := fac_eval_Yf F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev44
  have hf42 : Yf x 4 1 * ⟪F.N 4, x 2 - x 1⟫ = (1 - Yf x 4 0 - Yf x 4 2) * (-F.f 4 (x 1)) := by
    rw [F.inner_sub]; linear_combination -ev44
  have hev4 : Yf x 4 1 * ⟪F.N 4, V126 x⟫ =
      (-F.f 4 (x 1)) * ((1 - Yf x 4 0 - Yf x 4 2) * A126 x + Yf x 4 1 * B126 x) := by
    unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 4 6 1, F.zero 4 6 (by decide), zero_sub]
    linear_combination A126 x * hf42
  have hn4' : 0 < (1 - Yf x 4 0 - Yf x 4 2) * A126 x + Yf x 4 1 * B126 x := by
    have h := mul_pos hb hn4; rw [hev4] at h; exact (pos_iff_pos_of_mul_pos h).1 hk4
  rw [omega4_yf F, div_mul_eq_mul_div, div_lt_iff₀ hb]; nlinarith

theorem bd_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1)
    (hn4 : 0 < ⟪F.N 4, V126 x⟫) : 0 < B025 x + delta012 x := by
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have hC := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  obtain ⟨-, -, -, hbox⟩ := core_facts hCR hr
  have hA := boxL1_gram F H.p41 hbox.1
  have hN := n4_gram F H.p41 hn4
  obtain ⟨g0, g1, g2, g01, g02, g12, hpd⟩ := gram_facts F hCR.1
  have := thm2 (G00 := Gm x 0 0) (G11 := Gm x 1 1) (G22 := Gm x 2 2) (h01 := -Gm x 0 1) (h02 := -Gm x 0 2)
    (h12 := -Gm x 1 2) (o4 := omega4 x) g0 g1 (by linarith) (by linarith) hC.2.1
    (by unfold A025 B025 at hA; linarith)
    (by unfold A126 B126 at hN; linarith) (by nlinarith)
  unfold B025 delta012; linarith

/-! ### Assembly -/

/-- **The remainder** (SAMPLED, see report): `c < 1`, `γ < 0` and the guard.  Everything else of
`OpenA583Rest` is proved above from `A8.pkg2`. -/
def Rem590 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  Yf x 4 2 < 1 → ⟪x 6 - x 1, V025 x⟫ < 0 →
    ((0 ≤ ⟪F.N 6, V025 x⟫ ∨ 0 ≤ ⟪F.N 8, V025 x⟫ → h025 x 4 ≤ h025 x 6) ∧
      (0 ≤ ⟪F.N 8, V025 x⟫ → h025 x 4 ≠ h025 x 6))

theorem openRest_of_rem {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : Yf x 3 2 ≤ 1) (hn4 : 0 < ⟪F.N 4, V126 x⟫) (hRem : Rem590 x F) : OpenA583Rest x F := by
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  obtain ⟨-, -, hDen⟩ := v025_fixed_02 F hCR.1 H
  have hα := alpha_neg hCR hr
  refine ⟨fun hg => ⟨?_, fact3 F hDen.ne' hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
    (h4_lt_one hCR hr).le⟩, fun h8 heq => ⟨hα, ?_, bd_pos hCR hr hn4⟩⟩
  · by_cases hc : 1 ≤ Yf x 4 2
    · exact (h4_lt_h6 hCR hr hc).le
    · push Not at hc
      by_cases hgm : 0 ≤ ⟪x 6 - x 1, V025 x⟫
      · exact (h4_lt_h6_of_gamma hCR hr hc.le hgm).le
      · exact (hRem hc (not_le.1 hgm)).1 hg
  · by_contra hc
    push Not at hc
    by_cases hgm : 0 ≤ ⟪x 6 - x 1, V025 x⟫
    · exact (h4_lt_h6_of_gamma hCR hr hc hgm).ne heq
    · rcases hc.lt_or_eq with hc' | hc'
      · exact (hRem hc' (not_le.1 hgm)).2 h8 heq
      · exact (h4_lt_h6 hCR hr hc'.ge).ne heq

/-- `R13` is empty on `CoreRestDomain`, with only the SAMPLED remainder `Rem590`. -/
theorem r13_false'' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x) (hG : RegionA583 x)
    (hRem : Rem590 x F)
    (hR13 : R13 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 5)) : False :=
  r13_false' hCR ha hd hR hG (openRest_of_rem hCR hG.2.1 hR13.2.2.1 hRem) hR13

/-- `R14` via the mirror, as `A583.r14_false`. -/
theorem r14_false'' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf (x ∘ pi24) 4 0 ≤ 1) (hd : Yf (x ∘ pi24) 5 0 ≤ 1) (hR : HoleRows (x ∘ pi24))
    (hG : RegionA583 (x ∘ pi24)) (hRem : Rem590 (x ∘ pi24) (sym24 F))
    (hR14 : R14 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 4)) : False := by
  have hCR' := Minimality.G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hn4 : 0 < ⟪(sym24 F).N 4, V126 (x ∘ pi24)⟫ := by
    rw [Minimality.MirrorSym.lc126_atoms]; exact hR14.1
  refine v025_kill' hCR' ha hd hR hG (openRest_of_rem hCR' hG.2.1 hn4 hRem) ?_ ?_ hn4
  · rw [Minimality.MirrorSym.lc126_atoms]; exact hR14.2.2.1.le
  · rw [Minimality.MirrorSym.lc126_atoms]; exact hR14.2.1

end Minimality.A590
