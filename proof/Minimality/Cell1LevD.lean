import Minimality.Cell1Lev
import Minimality.Cell1Wire
import Minimality.M4bType24

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T Minimality.Cell1E5T6 Minimality.Cell1E9EP Minimality.Cell1Lev

namespace Minimality.Cell1LevD

variable {x : Fin 7 → ℝ³}

theorem eps_mul (F : S0xFac 9 s0x_S24 x) : eps x * G22 x = h12 x - h02 x := by
  have := (G22_pos F).ne'
  rw [eps]; field_simp

theorem G00_pos (F : S0xFac 9 s0x_S24 x) : 0 < G00 x := by
  have := pd_Q F 1 0 0 (by simp)
  simp only [Cell1Leaves.Q] at this
  linarith

/-- (1) `zrow 0 1 > 0` on every PD metric (with `h01, h02 ≥ 0`, `h02 < h12`). -/
theorem row2 (F : S0xFac 9 s0x_S24 x) (h01n : 0 ≤ h01 x) (h02n : 0 ≤ h02 x) (hM3 : h02 x < h12 x) :
    0 < zrow x 0 1 := by
  have hG := G22_pos F
  have h := pd_Q F 0 (G22 x) (h12 x) (by intro hh; exact hG.ne' hh.2.1)
  simp only [Cell1Leaves.Q] at h
  have h1 : 0 < G11 x * G22 x - h12 x ^ 2 := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hG.le (neg_nonneg.2 (sub_nonpos.2 hc)) ]
  unfold zrow
  nlinarith [mul_nonneg h01n hG.le, mul_nonneg h02n (h02n.trans hM3.le)]

/-- (2) the x0-hiding row, core (pure real). -/
theorem row5_core (g00 g22 h01 h02 h12 d e f o3 o5 : ℝ) (hg00 : 0 < g00) (hd : d ≤ 1)
    (he : 0 < e) (hf : 0 < f) (ho3 : 0 < o3) (ho5 : 0 < o5) (hfo : o5 * f = d + e - 1)
    (h01n : 0 ≤ h01) (h02n : 0 ≤ h02)
    (hs : d < 1 ∨ 0 < h01 ∨ 0 < h02)
    (F1b : 0 ≤ (d - 1) * g00 + f * o3 * g22 - e * h01 - ((d - 1) * o3 + f) * h02 - e * o3 * h12) :
    0 < f * g22 - e * (h12 - h02) := by
  have key : o3 * (f * g22 - e * (h12 - h02)) =
      ((d - 1) * g00 + f * o3 * g22 - e * h01 - ((d - 1) * o3 + f) * h02 - e * o3 * h12) +
        (1 - d) * g00 + e * h01 + f * (o3 * o5 + 1) * h02 := by
    linear_combination (-(o3 * h02)) * hfo
  have hpos : 0 < o3 * (f * g22 - e * (h12 - h02)) := by
    rw [key]
    have a1 : 0 ≤ (1 - d) * g00 := mul_nonneg (by linarith) hg00.le
    have a2 : 0 ≤ e * h01 := mul_nonneg he.le h01n
    have a3 : 0 ≤ f * (o3 * o5 + 1) * h02 :=
      mul_nonneg (mul_nonneg hf.le (by positivity)) h02n
    rcases hs with h | h | h
    · have : 0 < (1 - d) * g00 := mul_pos (by linarith) hg00
      linarith
    · have : 0 < e * h01 := mul_pos he h
      linarith
    · have : 0 < f * (o3 * o5 + 1) * h02 := mul_pos (mul_pos hf (by positivity)) h
      linarith
  exact pos_of_mul_pos_right hpos ho3.le

theorem row5 (F : S0xFac 9 s0x_S24 x) (hC : T24.CbarIn x)
    (h01n : 0 ≤ h01 x) (h02n : 0 ≤ h02 x) (hd : oblX0 x 5 ≤ 1)
    (hs : oblX0 x 5 < 1 ∨ 0 < h01 x ∨ 0 < h02 x) (h9a : Rows9a x) :
    0 < oblX6 x 5 * G22 x - oblX2 x 5 * (h12 x - h02 x) := by
  have T := T24.M4.type24OfFac F
  have he : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hfo : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by unfold omega5; field_simp
  obtain ⟨-, h2, -, -⟩ := h9a
  exact row5_core (G00 x) (G22 x) (h01 x) (h02 x) (h12 x) (oblX0 x 5) (oblX2 x 5) (oblX6 x 5)
    (omega3 x) (omega5 x) (G00_pos F) hd he hf hC.1 hC.2.2.1 hfo h01n h02n hs h2

/-- `eps`-form of (2): `e * eps < f`. -/
theorem eps_lt (F : S0xFac 9 s0x_S24 x) (hr5 : 0 < oblX6 x 5 * G22 x - oblX2 x 5 * (h12 x - h02 x)) :
    oblX2 x 5 * eps x < oblX6 x 5 := by
  have hG := G22_pos F
  have h : (oblX6 x 5 - oblX2 x 5 * eps x) * G22 x > 0 := by
    have : (oblX6 x 5 - oblX2 x 5 * eps x) * G22 x =
        oblX6 x 5 * G22 x - oblX2 x 5 * (h12 x - h02 x) := by rw [← eps_mul F]; ring
    linarith
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hG.le (sub_nonneg.2 hc)]

/-- (7) arch row. -/
theorem arch (F : S0xFac 9 s0x_S24 x) (hr5 : 0 < oblX6 x 5 * G22 x - oblX2 x 5 * (h12 x - h02 x))
    (hcond : oblX6 x 5 * oblX0 x 3 ≤ oblX2 x 5 * (1 - oblX6 x 3)) :
    0 < (1 - oblX6 x 3) * G22 x - oblX0 x 3 * (h12 x - h02 x) := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have he : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have h1 : 0 < oblX0 x 3 * (oblX6 x 5 * G22 x - oblX2 x 5 * (h12 x - h02 x)) := mul_pos hp hr5
  have h2 : 0 < oblX2 x 5 * ((1 - oblX6 x 3) * G22 x - oblX0 x 3 * (h12 x - h02 x)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hcond) (G22_pos F).le]
  exact pos_of_mul_pos_right h2 he.le

/-- (3) facet `046`. -/
theorem n4 (F : S0xFac 9 s0x_S24 x) (hE : oblX2 x 5 * eps x < oblX6 x 5)
    (hab : 1 ≤ oblX0 x 4 + oblX2 x 4) : ⟪F.N 4, uV x⟫ < 0 := by
  have T := T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have he : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hD := T24.A7.d45_pos F
  simp only [T24.A7.D45] at hD
  have rel := T24.WallFoot126.f4_rel F
  have hw4 : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4; exact div_mul_cancel₀ _ hb.ne'
  have hs : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have v : ⟪F.N 4, uV x⟫ = F.f 4 (x 1) * (1 + omega4 x - eps x) := by
    rw [uV, fN_cap, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
    linear_combination rel
  have k : oblX2 x 4 * (1 + omega4 x - eps x) =
      oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 - oblX2 x 4 * eps x := by linear_combination hw4
  have h1 : 0 < oblX2 x 5 * (oblX2 x 4 * (1 + omega4 x - eps x)) := by
    rw [k]
    nlinarith [mul_pos hb (sub_pos.2 hE), mul_nonneg he.le (sub_nonneg.2 hab)]
  have h2 : 0 < 1 + omega4 x - eps x := by
    have := pos_of_mul_pos_right h1 he.le
    exact pos_of_mul_pos_right this hb.le
  rw [v]; exact mul_neg_of_neg_of_pos hs h2

/-- (4) facet `0345`. -/
theorem n3 (F : S0xFac 9 s0x_S24 x) (hC : T24.CbarIn x) (hε : 0 < eps x)
    (hE : oblX2 x 5 * eps x < oblX6 x 5) : ⟪F.N 3, uV x⟫ < 0 := by
  have T := T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have he : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hD := T24.A7.d45_pos F
  simp only [T24.A7.D45] at hD
  have ho5 : 0 < omega5 x := hC.2.2.1
  have hfo : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by unfold omega5; field_simp
  have hde : 0 < oblX0 x 5 + oblX2 x 5 - 1 := by rw [← hfo]; exact mul_pos ho5 hf
  have hs : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have hB : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have e4 := T24.M4.fac_eval F 3 4
  have e5 := T24.M4.fac_eval F 3 5
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
  set a := oblX0 x 4; set b := oblX2 x 4; set c := oblX6 x 4
  set d := oblX0 x 5; set e := oblX2 x 5; set f := oblX6 x 5
  set s := F.f 3 (x 1); set B := F.f 3 (x 2); set C := F.f 3 (x 6)
  have E4 : b * B + c * C = s * (a + b + c - 1) := by linear_combination -e4
  have E5 : e * B + f * C = s * (d + e + f - 1) := by linear_combination -e5
  have C0 : ℝ := 0
  -- C0 := (c e - b f) + c (d - 1) - f (a - 1)
  have hB' : (e * c - b * f) * B = s * ((c * e - b * f) + c * (d - 1) - f * (a - 1)) := by
    linear_combination (-f) * E4 + c * E5
  have hC0 : 0 < (c * e - b * f) + c * (d - 1) - f * (a - 1) := by
    by_contra hc; push Not at hc
    have : 0 ≤ s * ((c * e - b * f) + c * (d - 1) - f * (a - 1)) := mul_nonneg_of_nonpos_of_nonpos hs.le hc
    nlinarith [mul_neg_of_pos_of_neg hD hB]
  have v : (e * c - b * f) * ⟪F.N 3, uV x⟫ = s * (((c * e - b * f) + c * (d - 1) - f * (a - 1)) -
      eps x * (e * (1 - a) - b * (1 - d))) := by
    rw [uV, fN_cap, F.zero 3 0 (by decide)]
    linear_combination (-f) * E4 + c * E5 + eps x * (e * E4 - b * E5)
  have hpos : 0 < ((c * e - b * f) + c * (d - 1) - f * (a - 1)) -
      eps x * (e * (1 - a) - b * (1 - d)) := by
    rcases le_or_gt (e * (1 - a) - b * (1 - d)) 0 with hm | hm
    · nlinarith [mul_nonneg hε.le (neg_nonneg.2 hm)]
    · have i : e * ((c * e - b * f) + c * (d - 1) - f * (a - 1)) - f * (e * (1 - a) - b * (1 - d)) =
          (c * e - b * f) * (d + e - 1) := by ring
      have h1 : 0 < e * (((c * e - b * f) + c * (d - 1) - f * (a - 1)) -
          eps x * (e * (1 - a) - b * (1 - d))) := by
        nlinarith [mul_pos hD hde, mul_pos hm (sub_pos.2 hE)]
      exact pos_of_mul_pos_right h1 he.le
  have h3 : (e * c - b * f) * ⟪F.N 3, uV x⟫ < 0 := by
    rw [v]; exact mul_neg_of_neg_of_pos hs hpos
  have hD' : 0 < e * c - b * f := by linarith
  by_contra hcn; push Not at hcn
  nlinarith [mul_nonneg hD'.le hcn]

/-- the positive constant `C_235` -/
theorem C235_pos (F : S0xFac 9 s0x_S24 x) :
    0 < oblX6 x 3 * (oblX0 x 5 + oblX2 x 5 - 1) -
      oblX6 x 5 * (oblX0 x 3 + oblX2 x 3 - 1) := by
  have T := T24.M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hfo : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by unfold omega5; field_simp
  have ev := T24.M4.fac_eval F 2 3
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), f2rel F] at ev
  have h2 : F.f 2 (x 3) < 0 := F.neg 2 3 (by decide)
  have h1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have k : 0 < 1 - oblX0 x 3 - oblX2 x 3 + oblX6 x 3 * omega5 x := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h1.le hc]
  have : oblX6 x 3 * (oblX0 x 5 + oblX2 x 5 - 1) - oblX6 x 5 * (oblX0 x 3 + oblX2 x 3 - 1) =
      oblX6 x 5 * (1 - oblX0 x 3 - oblX2 x 3 + oblX6 x 3 * omega5 x) := by
    rw [← hfo]; ring
  nlinarith [mul_pos hf k]

/-- (5) facet `235`. -/
theorem n6 (F : S0xFac 9 s0x_S24 x) (hε : 0 < eps x)
    (hE : oblX2 x 5 * eps x < oblX6 x 5)
    (hc : oblX0 x 3 * (1 - oblX2 x 5) - oblX0 x 5 * (1 - oblX2 x 3) ≤ 0 ∨
      oblX6 x 5 * (oblX0 x 3 * (1 - oblX2 x 5) - oblX0 x 5 * (1 - oblX2 x 3)) ≤
        oblX2 x 5 * (oblX6 x 3 * (oblX0 x 5 + oblX2 x 5 - 1) -
          oblX6 x 5 * (oblX0 x 3 + oblX2 x 3 - 1))) :
    0 < ⟪F.N 6, uV x⟫ := by
  have T := T24.M4.type24OfFac F
  have he : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hK := C235_pos F
  have hs : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
  have hA : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have e3 := T24.M4.fac_eval F 6 3
  have e5 := T24.M4.fac_eval F 6 5
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e3
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e5
  set p := oblX0 x 3; set q := oblX2 x 3; set r := oblX6 x 3
  set d := oblX0 x 5; set e := oblX2 x 5; set f := oblX6 x 5
  set s := F.f 6 (x 1); set A := F.f 6 (x 0); set C := F.f 6 (x 6)
  have E3 : p * A + r * C = s * (p + q + r - 1) := by linear_combination -e3
  have E5 : d * A + f * C = s * (d + e + f - 1) := by linear_combination -e5
  have hA' : (d * r - p * f) * A = s * (r * (d + e - 1) - f * (p + q - 1)) := by
    linear_combination r * E5 - f * E3
  have hK' : 0 < r * (d + e - 1) - f * (p + q - 1) := by linarith
  have hD6 : 0 < d * r - p * f := by
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hh hA.le, mul_neg_of_neg_of_pos hs hK']
  have v : (d * r - p * f) * ⟪F.N 6, uV x⟫ = (-s) * ((r * (d + e - 1) - f * (p + q - 1)) -
      eps x * (p * (1 - e) - d * (1 - q))) := by
    rw [uV, fN_cap, F.zero 6 2 (by decide)]
    linear_combination (f) * E3 - r * E5 + eps x * (d * E3 - p * E5)
  have hpos : 0 < (r * (d + e - 1) - f * (p + q - 1)) - eps x * (p * (1 - e) - d * (1 - q)) := by
    rcases hc with hm | hm
    · nlinarith [mul_nonneg hε.le (neg_nonneg.2 (show p * (1 - e) - d * (1 - q) ≤ 0 by linarith))]
    · rcases le_or_gt (p * (1 - e) - d * (1 - q)) 0 with hm' | hm'
      · nlinarith [mul_nonneg hε.le (neg_nonneg.2 hm')]
      · have h1 : 0 < e * ((r * (d + e - 1) - f * (p + q - 1)) -
            eps x * (p * (1 - e) - d * (1 - q))) := by
          nlinarith [mul_pos hm' (sub_pos.2 hE)]
        exact pos_of_mul_pos_right h1 he.le
  have h3 : 0 < (d * r - p * f) * ⟪F.N 6, uV x⟫ := by
    rw [v]; exact mul_pos (neg_pos.2 hs) hpos
  exact pos_of_mul_pos_right h3 hD6.le

set_option maxHeartbeats 1000000 in
/-- (6) facet `346`. -/
theorem n8 (F : S0xFac 9 s0x_S24 x) (hE : oblX2 x 5 * eps x < oblX6 x 5)
    (hR : oblX6 x 5 * (oblX0 x 4 * oblX2 x 3 - oblX2 x 4 * oblX0 x 3) ≤
      oblX2 x 5 * ((oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) -
        (oblX0 x 4 + oblX2 x 4) * (1 - oblX6 x 3))) : ⟪F.N 8, uV x⟫ < 0 := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have he : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hs : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have h0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have e3 := T24.M4.fac_eval F 8 3
  have e4 := T24.M4.fac_eval F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  have f43 := F.neg 4 3 (by decide)
  have s4 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have ev := T24.M4.fac_eval F 4 3
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev
  have rel := T24.WallFoot126.f4_rel F
  have hw4 : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4; exact div_mul_cancel₀ _ hb.ne'
  have hv : ⟪F.N 8, uV x⟫ = F.f 8 (x 2) - F.f 8 (x 0) + eps x * (0 - F.f 8 (x 1)) := by
    rw [uV, fN_cap, F.zero 8 6 (by decide)]
  rw [hv]
  set p := oblX0 x 3; set q := oblX2 x 3; set r := oblX6 x 3
  set a := oblX0 x 4; set b := oblX2 x 4; set c := oblX6 x 4
  set d := oblX0 x 5; set e := oblX2 x 5; set f := oblX6 x 5
  set s := F.f 8 (x 1); set f0 := F.f 8 (x 0); set f2 := F.f 8 (x 2)
  have hm : 0 < -s := by linarith
  have E1 : p * (f0 - s) + q * (f2 - s) = (1 - r) * (-s) := by linear_combination -e3
  have E2 : a * (f0 - s) + b * (f2 - s) = (1 - c) * (-s) := by linear_combination -e4
  have hK : 0 < b * (1 - p - r) + q * (a + c - 1) := by
    have h1 : 0 < 1 - p - r + q * omega4 x := by
      have : F.f 4 (x 1) * (1 - p - r + q * omega4 x) < 0 := by
        have := ev; rw [rel] at *; nlinarith
      by_contra hcon; push Not at hcon; nlinarith
    have := mul_pos hb h1
    nlinarith
  have hΔ : 0 < a * q - b * p := by
    by_contra hcon; push Not at hcon
    have i0 : (a * q - b * p) * (f0 - s) = (-s) * (q * (1 - c) - b * (1 - r)) := by
      linear_combination q * E2 - b * E1
    have : (a * q - b * p) * ((-s) - (f0 - s)) ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg hcon; linarith
    nlinarith [mul_pos hm hK]
  have iD : (a * q - b * p) * ((f0 - s) - (f2 - s)) =
      (-s) * ((p + q) * (1 - c) - (a + b) * (1 - r)) := by
    linear_combination q * E2 - b * E1 - (a * E1 - p * E2)
  have key : (a * q - b * p) * (f2 - f0 + eps x * (0 - s)) =
      -((-s) * (((p + q) * (1 - c) - (a + b) * (1 - r)) - eps x * (a * q - b * p))) := by
    linear_combination -iD
  have hpos : 0 < ((p + q) * (1 - c) - (a + b) * (1 - r)) - eps x * (a * q - b * p) := by
    have h1 : 0 < e * (((p + q) * (1 - c) - (a + b) * (1 - r)) - eps x * (a * q - b * p)) := by
      nlinarith [mul_pos hΔ (sub_pos.2 hE)]
    exact pos_of_mul_pos_right h1 he.le
  have h3 : (a * q - b * p) * (f2 - f0 + eps x * (0 - s)) < 0 := by
    rw [key]; exact neg_neg_of_pos (mul_pos hm hpos)
  by_contra hcn; push Not at hcn
  nlinarith [mul_nonneg hΔ.le hcn]

/-- **Corollary.**  Under the shape hypotheses, `lev16_fail` leaves only `z3` and `z5`. -/
theorem lev16_fail_M3 (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hM3 : h02 x < h12 x)
    (h01n : 0 ≤ h01 x) (h02n : 0 ≤ h02 x) (hd : oblX0 x 5 ≤ 1)
    (hs : oblX0 x 5 < 1 ∨ 0 < h01 x ∨ 0 < h02 x) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4)
    (h9a : Rows9a x)
    (harch : oblX6 x 5 * oblX0 x 3 ≤ oblX2 x 5 * (1 - oblX6 x 3))
    (h346 : oblX6 x 5 * (oblX0 x 4 * oblX2 x 3 - oblX2 x 4 * oblX0 x 3) ≤
      oblX2 x 5 * ((oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) -
        (oblX0 x 4 + oblX2 x 4) * (1 - oblX6 x 3)))
    (h235 : oblX0 x 3 * (1 - oblX2 x 5) - oblX0 x 5 * (1 - oblX2 x 3) ≤ 0 ∨
      oblX6 x 5 * (oblX0 x 3 * (1 - oblX2 x 5) - oblX0 x 5 * (1 - oblX2 x 3)) ≤
        oblX2 x 5 * (oblX6 x 3 * (oblX0 x 5 + oblX2 x 5 - 1) -
          oblX6 x 5 * (oblX0 x 3 + oblX2 x 3 - 1))) :
    zrow x (oblX0 x 3) (oblX2 x 3) ≤ 0 ∨ zrow x (oblX0 x 5) (oblX2 x 5) ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hz3, hz5⟩ := hcon
  have hC : T24.CbarIn x := h.1
  have hε := eps_pos F hM3
  have r5 := row5 F hC h01n h02n hd hs h9a
  have hE := eps_lt F r5
  have r2 := row2 F h01n h02n hM3
  have ar := arch F r5 harch
  have k3 := n3 F hC hε hE
  have k4 := n4 F hE hab
  have k6 := n6 F hε hE h235
  have k8 := n8 F hE h346
  rcases lev16_fail F h hM3 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> linarith

end Minimality.Cell1LevD
