module

public import Minimality.B17S5
public import Minimality.Cell2CrownA
public import Minimality.BoxV012
public import Minimality.B17P012
public import Minimality.A11

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.V025N7 Minimality.B17P012 Minimality.C2E36

namespace Minimality.B17

variable {x : Fin 7 → ℝ³}

/-- `1 < s + t` from strict `236` support (facet 7 contains 3; 0, 4, 5 are strictly inside). -/
theorem hst_of_fac (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) : 1 < s + t := by
  have e := congrArg (fun y => ⟪F.N 7, y⟫) hx3
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at e
  have z3 := F.zero 7 3 (by decide)
  have n0 := F.neg 7 0 (by decide)
  have n4 := F.neg 7 4 (by decide)
  have n5 := F.neg 7 5 (by decide)
  rw [z3] at e
  by_contra h
  push Not at h
  linarith only [mul_nonneg (sub_nonneg.2 h) (neg_nonneg.2 n0.le), mul_pos hs (neg_pos.2 n4),
    mul_pos ht (neg_pos.2 n5), e, h, n0, hs, n4, ht, n5]

private theorem f2_x6 (F : S0xFac 9 s0x_S24 x) : F.f 2 (x 6) = (o5_of x + 1) * F.f 2 (x 1) := by
  have e5 := b17_frep F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e5
  obtain ⟨y0, y1, y2⟩ := yf_obl F 5
  rw [← y0, ← y1, ← y2] at e5
  have ho := yf52_mul_o5 F
  have hk : Yf x 5 2 ≠ 0 := (yf52_pos' F).ne'
  apply mul_left_cancel₀ hk
  linear_combination (-1 : ℝ) * e5 + (-F.f 2 (x 1)) * ho

/-- crown `h2`: `p + q < m (r - 1)`. -/
theorem m_r_gt (F : S0xFac 9 s0x_S24 x) (h2 : 0 < ⟪F.N 2, x 6 - x 3⟫) :
    Yf x 3 0 + Yf x 3 1 < o5_of x * (Yf x 3 2 - 1) := by
  have e := b17_frep F 2 3
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), f2_x6 F] at e
  obtain ⟨y0, y1, y2⟩ := yf_obl F 3
  rw [F.inner_sub] at h2
  have hk : 0 < -F.f 2 (x 1) := by linarith [F.neg 2 1 (by decide)]
  have h2' : 0 < F.f 2 (x 6) - F.f 2 (x 3) := h2
  rw [f2_x6 F] at h2'
  have : F.f 2 (x 3) = F.f 2 (x 1) + oblX0 x 3 * (0 - F.f 2 (x 1)) + oblX2 x 3 * (0 - F.f 2 (x 1)) +
      oblX6 x 3 * ((o5_of x + 1) * F.f 2 (x 1) - F.f 2 (x 1)) := by linarith
  rw [this] at h2'
  rw [y0, y1, y2]
  by_contra hc
  push Not at hc
  linarith only [mul_nonneg hk.le (sub_nonneg.2 hc), h2', hk, hc]

theorem N_lt_Q (F : S0xFac 9 s0x_S24 x) : N17 x < Q17 x := by
  have hM := Minimality.C2CrownA.M_neg F
  obtain ⟨a0, a1, a2⟩ := yf_obl F 3
  obtain ⟨b0, b1, b2⟩ := yf_obl F 4
  have hr := yf32_pos' F
  have hc := yf42_pos' F
  rw [← a0, ← a1, ← a2, ← b0, ← b1, ← b2] at hM
  unfold N17 Q17
  rw [div_lt_div_iff₀ hc hr]
  linarith

theorem Q1_pos (F : S0xFac 9 s0x_S24 x) (hr : 1 < Yf x 3 2) : 0 < Q17 x + 1 := by
  have T := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  obtain ⟨a0, a1, a2⟩ := yf_obl F 3
  have : Q17 x + 1 = (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 2 := by
    unfold Q17; field_simp; ring
  rw [this]
  apply div_pos _ (by linarith)
  rw [a0, a1]; linarith

/-- **h36** at `Wn`. -/
theorem h36_of (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : 1 < Yf x 3 2)
    (hm2 : Yf x 3 0 + Yf x 3 1 < o5_of x * (Yf x 3 2 - 1)) (hR : 0 < R17 x)
    (hup : (rho17 x - N17 x) * P17 x < R17 x) : ⟪x 6, Wn x⟫ < ⟪x 3, Wn x⟫ := by
  obtain ⟨hA, hB, hM, -⟩ := v012_pos_of_ob1 F hO
  obtain ⟨d0, d2, d6, d3, d4, d5⟩ := depth_all F hO
  have hA0 : 0 < A025 x := by unfold A025; exact hA
  have hB0 : 0 < B025 x := by unfold B025; exact hB
  have hZ : 0 < Z17 x := div_pos hM hA0
  have hT : 0 < T17 x := div_pos hB0 hA0
  have hrq : Yf x 3 2 * Q17 x = Yf x 3 0 + Yf x 3 1 - 1 := by
    unfold Q17; field_simp
  have hNQ := N_lt_Q F
  have hQ1 := Q1_pos F hr
  have hdiff : ⟪x 3, Wn x⟫ - ⟪x 6, Wn x⟫ =
      (Yf x 3 2 - 1) * R17 x + (Yf x 3 0 + Yf x 3 1 - (Yf x 3 2 - 1) * rho17 x) * P17 x := by
    have e1 : ⟪x 3, Wn x⟫ - ⟪x 6, Wn x⟫ = ⟪x 3 - x 0, Wn x⟫ - ⟪x 6 - x 1, Wn x⟫ + ⟪x 0 - x 1, Wn x⟫ := by
      simp only [inner_sub_left]; ring
    rw [e1, d3, d6, d0]
    simp only [S17]
    linear_combination (P17 x * 1) * hrq + (P17 x * 0) * hrq
  have hP : P17 x = (o5_of x - rho17 x) * (Z17 x / (1 + T17 x)) := by unfold P17; ring
  have hzt : 0 < Z17 x / (1 + T17 x) := div_pos hZ (by linarith)
  have hr1 : 0 < Yf x 3 2 - 1 := by linarith
  suffices 0 < ⟪x 3, Wn x⟫ - ⟪x 6, Wn x⟫ by linarith
  rw [hdiff]
  rcases le_or_gt 0 (P17 x) with hP0 | hP0
  · have k : 0 ≤ Yf x 3 0 + Yf x 3 1 - (Yf x 3 2 - 1) * N17 x := by
      linarith only [mul_pos hr1 (sub_pos.2 hNQ), hrq, hQ1, hr1, hNQ]
    linarith only [mul_nonneg k hP0, mul_pos hr1 (sub_pos.2 hup), k, hP0, hr1, hup]
  · have hmr : o5_of x < rho17 x := by
      by_contra hc
      push Not at hc
      have := mul_nonneg (sub_nonneg.2 hc) hzt.le
      rw [hP] at hP0; linarith
    have c : Yf x 3 0 + Yf x 3 1 - (Yf x 3 2 - 1) * rho17 x < 0 := by
      linarith only [mul_pos hr1 (sub_pos.2 hmr), hm2, hr1, hmr]
    linarith only [mul_pos hr1 hR, mul_pos_of_neg_of_neg c hP0, hr1, hR, c, hP0]


/-! ## h86 -/

theorem h86_alg (A B C p q r a b c w m I J : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 1 < r) (ha : 0 < a) (hb : 0 < b)
    (hAB : 0 < A + B) (hw : w * p = q + r - 1)
    (hH : 0 < -w * (A * m + C) + (B * m - C) + (A + B)) (hmr : p + q < m * (r - 1))
    (hJ : J < 1) (e1 : p * I + q * J + r = 1) (e2 : a * I + b * J + c = 1)
    (hX : 0 < w * a - b - c + 1) (hS : 0 ≤ (A * m + C) * I + (B * m - C) * J + (A + B)) :
    1 < c ∧ a + b < m * (c - 1) := by
  have hw0 : 0 < w := by
    by_contra h
    push Not at h
    linarith only [mul_nonneg (neg_nonneg.2 h) hp.le, hq, hr, hw, h, hp]
  have bp : 0 < (m + 1) * (r - 1) - p * (1 + w) := by
    have : (m + 1) * (r - 1) - p * (1 + w) = m * (r - 1) - (p + q) := by linear_combination (-1 : ℝ) * hw
    rw [this]; linarith
  have T1 : p * ((m + 1) * I + (w * m - 1) * J + 1 + w) = -((m + 1) * (r - 1) - p * (1 + w)) * (1 - J) := by
    linear_combination (m + 1) * e1 + (m + 1) * J * hw
  have hneg : (m + 1) * I + (w * m - 1) * J + 1 + w < 0 := by
    have h1 : p * ((m + 1) * I + (w * m - 1) * J + 1 + w) < 0 := by
      rw [T1]; linarith only [mul_pos bp (sub_pos.2 hJ), bp, hJ]
    by_contra h
    push Not at h
    linarith only [mul_nonneg hp.le h, h1, hp, h]
  have key : (1 + w) * ((A * m + C) * I + (B * m - C) * J + (A + B)) =
      (A + B) * ((m + 1) * I + (w * m - 1) * J + 1 + w) +
        (-w * (A * m + C) + (B * m - C) + (A + B)) * (J - I) := by ring
  have hJI : 0 < J - I := by
    by_contra h
    push Not at h
    linarith only [mul_nonneg hH.le (neg_nonneg.2 h),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + w) hS, mul_pos hAB (neg_pos.2 hneg), hw0, hH, h,
      hS, hAB, hneg]
  have D1 : (a * q - b * p) * (1 - J) = p * (w * a - b - c + 1) := by
    linear_combination (-a) * hw - a * e1 + p * e2
  have D2 : (a * q - b * p) * (J - I) = (p + q) * (c - 1) - (a + b) * (r - 1) := by
    linear_combination (a + b) * e1 - (p + q) * e2
  have hD : 0 < a * q - b * p := by
    have h1 : 0 < (a * q - b * p) * (1 - J) := by rw [D1]; exact mul_pos hp hX
    by_contra h
    push Not at h
    linarith only [mul_nonneg (neg_nonneg.2 h) (sub_pos.2 hJ).le, h1, h, hJ]
  have h2 : 0 < (p + q) * (c - 1) - (a + b) * (r - 1) := by rw [← D2]; exact mul_pos hD hJI
  have hc : 1 < c := by
    by_contra h
    push Not at h
    linarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ p + q) (sub_nonneg.2 h),
      mul_pos (by linarith : (0 : ℝ) < a + b)
      (sub_pos.2 hr), hp, hq, ha, hb, h2, h, hr]
  refine ⟨hc, ?_⟩
  by_contra h
  push Not at h
  linarith only [mul_nonneg (sub_pos.2 hr).le (sub_nonneg.2 h),
    mul_pos (sub_pos.2 hc) (sub_pos.2 hmr), h2, hr, h, hc, hmr]


/-- `n8 . Wn >= 0` gives `1 < c` and `m (c - 1) > a + b` (A17 (86)). -/
theorem c_m_of_n8 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : 1 < Yf x 3 2)
    (hmr : Yf x 3 0 + Yf x 3 1 < o5_of x * (Yf x 3 2 - 1)) (hH : 0 < H025 x)
    (h8 : 0 ≤ ⟪F.N 8, Wn x⟫) : 1 < Yf x 4 2 ∧ Yf x 4 0 + Yf x 4 1 < o5_of x * (Yf x 4 2 - 1) := by
  obtain ⟨hA, hB, hM, -⟩ := v012_pos_of_ob1 F hO
  have T := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  obtain ⟨a0, a1, a2⟩ := yf_obl F 3
  obtain ⟨b0, b1, b2⟩ := yf_obl F 4
  have hg : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  set g := -F.f 8 (x 1) with hgdef
  set u0 := F.f 8 (x 0) - F.f 8 (x 1) with hu0
  set u2 := F.f 8 (x 2) - F.f 8 (x 1) with hu2
  have hJ : u2 / g < 1 := by
    rw [div_lt_one hg]; have := F.neg 8 2 (by decide); linarith
  have e3 := b17_frep F 8 3
  have e4 := b17_frep F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  have e1 : oblX0 x 3 * (u0 / g) + oblX2 x 3 * (u2 / g) + oblX6 x 3 = 1 := by
    field_simp
    linear_combination (-1 : ℝ) * e3
  have e2 : oblX0 x 4 * (u0 / g) + oblX2 x 4 * (u2 / g) + oblX6 x 4 = 1 := by
    field_simp
    linear_combination (-1 : ℝ) * e4
  have hk : 0 < Yf x 5 2 := yf52_pos' F
  have hA0 : 0 < A025 x := by unfold A025; exact hA
  have hB0 : 0 < B025 x := by unfold B025; exact hB
  have hAB : 0 < A025 x + B025 x := by linarith
  have hS : 0 ≤ (A025 x * o5_of x + delta012 x) * (u0 / g) + (B025 x * o5_of x - delta012 x) * (u2 / g) +
      (A025 x + B025 x) := by
    have hinner : ⟪F.N 8, Wn x⟫ = (Yf x 5 2 * (A025 x + B025 x))⁻¹ * (Yf x 5 2 * g *
        ((A025 x * o5_of x + delta012 x) * (u0 / g) + (B025 x * o5_of x - delta012 x) * (u2 / g) +
          (A025 x + B025 x))) := by
      rw [Wn, real_inner_smul_right, inner_neg_right, inner_N_V025 F 8, F.zero 8 6 (by decide)]
      field_simp
      ring
    rw [hinner] at h8
    have hc : 0 < (Yf x 5 2 * (A025 x + B025 x))⁻¹ * (Yf x 5 2 * g) :=
      mul_pos (inv_pos.2 (mul_pos hk hAB)) (mul_pos hk hg)
    by_contra hn
    push Not at hn
    linarith only [mul_neg_of_pos_of_neg hc hn, h8, hc, hn]
  have hH' : 0 < -omega3 x * (A025 x * o5_of x + delta012 x) + (B025 x * o5_of x - delta012 x) +
      (A025 x + B025 x) := by rw [← H025_eq]; exact hH
  have hX := wd4_pos F
  have hwp := omega3_mul_X0 F
  have hmr' : oblX0 x 3 + oblX2 x 3 < o5_of x * (oblX6 x 3 - 1) := by rw [a0, a1, a2] at hmr; exact hmr
  have hr' : 1 < oblX6 x 3 := by rw [← a2]; exact hr
  have := h86_alg (A025 x) (B025 x) (delta012 x) (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4)
    (oblX6 x 4) (omega3 x) (o5_of x) (u0 / g) (u2 / g) hp hq hr' ha hb hAB hwp hH' hmr' hJ e1 e2 hX hS
  rw [b0, b1, b2]
  exact this

theorem h86_of (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : 1 < Yf x 3 2)
    (hmr : Yf x 3 0 + Yf x 3 1 < o5_of x * (Yf x 3 2 - 1)) (hH : 0 < H025 x) (hR : 0 < R17 x)
    (hup : (rho17 x - N17 x) * P17 x < R17 x) :
    0 ≤ ⟪F.N 8, Wn x⟫ → ⟪x 6, Wn x⟫ < ⟪x 4, Wn x⟫ := by
  intro h8
  obtain ⟨hc1, hmc⟩ := c_m_of_n8 F hO hr hmr hH h8
  obtain ⟨hA, hB, hM, -⟩ := v012_pos_of_ob1 F hO
  obtain ⟨d0, d2, d6, d3, d4, d5⟩ := depth_all F hO
  have T := M4.type24OfFac F
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  obtain ⟨b0, b1, b2⟩ := yf_obl F 4
  have ha' : 0 < Yf x 4 0 := by rw [b0]; exact ha
  have hb' : 0 < Yf x 4 1 := by rw [b1]; exact hb
  have hA0 : 0 < A025 x := by unfold A025; exact hA
  have hB0 : 0 < B025 x := by unfold B025; exact hB
  have hZ : 0 < Z17 x := div_pos hM hA0
  have hT : 0 < T17 x := div_pos hB0 hA0
  have hcn : Yf x 4 2 * N17 x = Yf x 4 0 + Yf x 4 1 - 1 := by
    have := (yf42_pos' F).ne'
    unfold N17; field_simp
  have hdiff : ⟪x 4, Wn x⟫ - ⟪x 6, Wn x⟫ =
      (Yf x 4 2 - 1) * R17 x + (Yf x 4 0 + Yf x 4 1 - (Yf x 4 2 - 1) * rho17 x) * P17 x := by
    have e1 : ⟪x 4, Wn x⟫ - ⟪x 6, Wn x⟫ = ⟪x 4 - x 0, Wn x⟫ - ⟪x 6 - x 1, Wn x⟫ + ⟪x 0 - x 1, Wn x⟫ := by
      simp only [inner_sub_left]; ring
    rw [e1, d4, d6, d0]
    simp only [S17]
    linear_combination (P17 x * 1) * hcn
  have hP : P17 x = (o5_of x - rho17 x) * (Z17 x / (1 + T17 x)) := by unfold P17; ring
  have hzt : 0 < Z17 x / (1 + T17 x) := div_pos hZ (by linarith)
  have hr1 : 0 < Yf x 4 2 - 1 := by linarith
  suffices 0 < ⟪x 4, Wn x⟫ - ⟪x 6, Wn x⟫ by linarith
  rw [hdiff]
  rcases le_or_gt 0 (P17 x) with hP0 | hP0
  · have k : 0 ≤ Yf x 4 0 + Yf x 4 1 - (Yf x 4 2 - 1) * N17 x := by
      have h1 : Yf x 4 2 * (Yf x 4 0 + Yf x 4 1 - (Yf x 4 2 - 1) * N17 x) =
          Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1 := by linear_combination (-(Yf x 4 2 - 1)) * hcn
      have h2 : 0 < Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1 := by linarith
      by_contra hn
      push Not at hn
      linarith only [mul_neg_of_pos_of_neg (by linarith : 0 < Yf x 4 2) hn, hc1, ha, hb, b0,
        b1, h1, hn]
    linarith only [mul_nonneg k hP0, mul_pos hr1 (sub_pos.2 hup), k, hP0, hr1, hup]
  · have hmr2 : o5_of x < rho17 x := by
      by_contra hc
      push Not at hc
      have := mul_nonneg (sub_nonneg.2 hc) hzt.le
      rw [hP] at hP0; linarith
    have c : Yf x 4 0 + Yf x 4 1 - (Yf x 4 2 - 1) * rho17 x < 0 := by
      have := mul_lt_mul_of_pos_left hmr2 hr1
      linarith
    have := mul_pos_of_neg_of_neg c hP0
    have := mul_pos hr1 hR
    linarith

/-- **Wfour from the BoxL2 context.** -/
theorem wfour_of_ctx {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hCR : CoreRestDomain x F s t)
    (hbox : ChainAssembly.BoxL2 x F) (hr : 1 < Yf x 3 2) (h2 : 0 < ⟪F.N 2, x 6 - x 3⟫)
    (hm : 0 < o5_of x * A025 x + delta012 x) (hup : (rho17 x - N17 x) * P17 x < R17 x) :
    Gen.LexAny F := by
  have hO : OB1 x := hCR.1
  have hS3 := s3_of_ctx F hCR hbox hm
  have hR := R17_pos F hO
  have hmr := m_r_gt F h2
  have hH : 0 < H025 x := by
    have := hS3.1
    rw [inner_neg_right, inner_N7_V025 F] at this
    have h71 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
    have hk := yf52_pos' F
    by_contra hn
    push Not at hn
    linarith only [mul_nonneg (mul_nonneg h71.le hk.le) (neg_nonneg.2 hn), this, h71, hk, hn]
  exact wfour_closer F hO hCR.2.2.2.2.2.2.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1
    (hst_of_fac F hCR.2.2.2.2.2.2.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1) hS3 hR hup
    (h36_of F hO hr hmr hR hup) (h86_of F hO hr hmr hH hR hup)

end Minimality.B17
