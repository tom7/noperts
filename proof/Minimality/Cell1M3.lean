import Minimality.Cell1LevD
import Minimality.SideAWire

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T Minimality.Cell1E5T6 Minimality.Cell1E9EP Minimality.Cell1Lev Minimality.Cell1LevD
  Minimality.SideAWire

namespace Minimality.Cell1M3

variable {x : Fin 7 → ℝ³}

/-- Step 1 (generic, no division): from `F1a'` get `K h12 <= b o g_A` for any `K` below both
`c o` and `b (o o4 + 1)`.  Needs `a <= 1` and `hA <= h12` (case 2). -/
theorem step1 {g00 gA hA hB h12 a b c o o4 K : ℝ} (hc : 0 < c)
    (hg00 : 0 ≤ g00) (ha : a ≤ 1) (hAn : 0 ≤ hA) (hBn : 0 ≤ hB) (hAh : hA ≤ h12)
    (ho4 : b * o4 = a + c - 1) (hK1 : K ≤ c * o) (hK2 : K ≤ b * (o * o4 + 1))
    (F : 0 ≤ (a - 1) * g00 + b * o * gA + ((1 - a) * o - b) * hA - c * hB - c * o * h12) :
    K * h12 ≤ b * o * gA := by
  have h12n : 0 ≤ h12 := hAn.trans hAh
  have t1 : 0 ≤ (1 - a) * g00 := mul_nonneg (by linarith) hg00
  have t2 : 0 ≤ c * hB := mul_nonneg hc.le hBn
  rcases le_or_gt ((1 - a) * o) b with hcase | hcase
  · have t3 : 0 ≤ (b - (1 - a) * o) * hA := mul_nonneg (by linarith) hAn
    have : c * o * h12 ≤ b * o * gA := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hK1 h12n]
  · have t3 : 0 ≤ ((1 - a) * o - b) * (h12 - hA) := mul_nonneg (by linarith) (by linarith)
    have key : b * (o * o4 + 1) * h12 ≤ b * o * gA := by
      have e : b * (o * o4 + 1) = (a + c - 1) * o + b := by linear_combination o * ho4
      rw [e]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hK2 h12n]

/-- Step 3 (pure): bound of the cofactor rows from the cut and the two `h12` bounds. -/
theorem step3 {g00 g11 g22 h01 h02 h12 o3 z X Y rA rB : ℝ}
    (hg11 : 0 < g11) (hg22 : 0 < g22) (h01n : 0 ≤ h01) (h02n : 0 ≤ h02) (hM : h02 < h12)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hA0 : 0 ≤ Y - X * (o3 - z))
    (hrA : 0 ≤ rA) (h1 : h12 ≤ rA * g11) (h2 : h12 ≤ rB * g22)
    (cut : 0 ≤ -(g00 + h01) + (o3 - z) * (g11 + h01)) :
    g11 * g22 * ((Y - X * (o3 - z)) - (Y + X / 4) * (rA * rB)) ≤
      g22 * (Y * (g11 + h01) - X * (g00 + h01)) - (X * h02 + Y * h12) * (h12 - h02) := by
  have h12n : 0 ≤ h12 := h02n.trans hM.le
  have sq : h12 * h12 ≤ (rA * g11) * (rB * g22) := mul_le_mul h1 h2 h12n (by positivity)
  have sq' : h12 ^ 2 ≤ (rA * rB) * (g11 * g22) := by nlinarith
  have q1 : (X * h02 + Y * h12) * (h12 - h02) ≤ (Y + X / 4) * h12 ^ 2 := by
    nlinarith [mul_nonneg hY (mul_nonneg h12n h02n), mul_nonneg hX (sq_nonneg (h12 / 2 - h02))]
  have q2 : (Y + X / 4) * h12 ^ 2 ≤ (Y + X / 4) * ((rA * rB) * (g11 * g22)) :=
    mul_le_mul_of_nonneg_left sq' (by positivity)
  have l1 : g22 * ((Y - X * (o3 - z)) * (g11 + h01)) ≤
      g22 * (Y * (g11 + h01) - X * (g00 + h01)) := by
    have : X * (g00 + h01) ≤ X * ((o3 - z) * (g11 + h01)) := mul_le_mul_of_nonneg_left (by linarith) hX
    have : (Y - X * (o3 - z)) * (g11 + h01) ≤ Y * (g11 + h01) - X * (g00 + h01) := by nlinarith
    exact mul_le_mul_of_nonneg_left this hg22.le
  have l2 : g22 * ((Y - X * (o3 - z)) * g11) ≤ g22 * ((Y - X * (o3 - z)) * (g11 + h01)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hA0 h01n]) hg22.le
  nlinarith

/-- CUT_M3 from `cutRow >= 0` (needs `z >= 0`, `h02 <= h12`). -/
theorem cut_M3 {x : Fin 7 → ℝ³} {z : ℝ} (hz : 0 ≤ z) (hM : h02 x ≤ h12 x) (hc : 0 ≤ cutRow x z) :
    0 ≤ -(G00 x + h01 x) + (omega3 x - z) * (G11 x + h01 x) := by
  unfold cutRow at hc
  nlinarith [mul_nonneg hz (sub_nonneg.2 hM)]

theorem G11_pos' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < G11 x := by
  have := pd_Q F 0 1 0 (by simp)
  simp only [Cell1Leaves.Q] at this
  linarith

/-- **M3 closure.**  `lev16_fail_M3`'s hypotheses plus `h01 <= h12`, `a <= 1`, `0 <= z`,
the cut, two floors `KA`, `KB`, and the two strict shape inequalities give `False`. -/
theorem m3_close (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hM3 : h02 x < h12 x)
    (hM3' : h01 x ≤ h12 x)
    (h01n : 0 ≤ h01 x) (h02n : 0 ≤ h02 x) (hd : oblX0 x 5 ≤ 1) (ha : oblX0 x 4 ≤ 1)
    (hs : oblX0 x 5 < 1 ∨ 0 < h01 x ∨ 0 < h02 x) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4)
    (h9pa : Rows9pa x) (h9a : Rows9a x)
    (harch : oblX6 x 5 * oblX0 x 3 ≤ oblX2 x 5 * (1 - oblX6 x 3))
    (h346 : oblX6 x 5 * (oblX0 x 4 * oblX2 x 3 - oblX2 x 4 * oblX0 x 3) ≤
      oblX2 x 5 * ((oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) -
        (oblX0 x 4 + oblX2 x 4) * (1 - oblX6 x 3)))
    (h235 : oblX0 x 3 * (1 - oblX2 x 5) - oblX0 x 5 * (1 - oblX2 x 3) ≤ 0 ∨
      oblX6 x 5 * (oblX0 x 3 * (1 - oblX2 x 5) - oblX0 x 5 * (1 - oblX2 x 3)) ≤
        oblX2 x 5 * (oblX6 x 3 * (oblX0 x 5 + oblX2 x 5 - 1) -
          oblX6 x 5 * (oblX0 x 3 + oblX2 x 3 - 1)))
    {z KA KB : ℝ} (hz : 0 ≤ z) (hcut : 0 ≤ cutRow x z)
    (hKA : 0 < KA) (hKA1 : KA ≤ oblX6 x 4 * omega3 x)
    (hKA2 : KA ≤ oblX2 x 4 * (omega3 x * omega4 x + 1))
    (hKB : 0 < KB) (hKB1 : KB ≤ oblX2 x 5 * omega3 x)
    (hKB2 : KB ≤ oblX6 x 5 * (omega3 x * omega5 x + 1))
    (s3 : (oblX2 x 3 + oblX0 x 3 / 4 ) * ((oblX2 x 4 * omega3 x / KA) * (oblX6 x 5 * omega3 x / KB)) <
      (1 - oblX6 x 3) + oblX0 x 3 * z)
    (s5 : (oblX2 x 5 + oblX0 x 5 / 4) * ((oblX2 x 4 * omega3 x / KA) * (oblX6 x 5 * omega3 x / KB)) <
      oblX2 x 5 - oblX0 x 5 * (omega3 x - z)) : False := by
  have T := T24.M4.type24OfFac F
  have hC : T24.CbarIn x := h.1
  obtain ⟨ho3, ho4, ho5, -⟩ := hC
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hd0 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have he : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hg00 := G00_pos F
  have hg11 := G11_pos' F
  have hg22 := G22_pos F
  have ho3r : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have ho4r : oblX2 x 4 * omega4 x = oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4; field_simp
  have ho5r : oblX6 x 5 * omega5 x = oblX0 x 5 + oblX2 x 5 - 1 := by
    unfold omega5; field_simp
  obtain ⟨-, F1p, -, -⟩ := h9pa
  obtain ⟨-, F1b, -, -⟩ := id h9a
  have S1 := step1 (g00 := G00 x) (gA := G11 x) (hA := h01 x) (hB := h02 x) (h12 := h12 x)
    hc hg00.le ha h01n h02n hM3' ho4r hKA1 hKA2 (by linarith [F1p])
  have S2 := step1 (g00 := G00 x) (gA := G22 x) (hA := h02 x) (hB := h01 x) (h12 := h12 x)
    (a := oblX0 x 5) (b := oblX6 x 5) (c := oblX2 x 5) (o4 := omega5 x)
    he hg00.le hd h02n h01n hM3.le ho5r hKB1 hKB2 (by linarith [F1b])
  have rA0 : 0 ≤ oblX2 x 4 * omega3 x / KA := by positivity
  have rB0 : 0 ≤ oblX6 x 5 * omega3 x / KB := by positivity
  have R1 : h12 x ≤ (oblX2 x 4 * omega3 x / KA) * G11 x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hKA]; linarith [S1]
  have R2 : h12 x ≤ (oblX6 x 5 * omega3 x / KB) * G22 x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hKB]; linarith [S2]
  have cut := cut_M3 hz hM3.le hcut
  have A3 : oblX2 x 3 - oblX0 x 3 * (omega3 x - z) = (1 - oblX6 x 3) + oblX0 x 3 * z := by
    linear_combination (-1) * ho3r
  have R0 : 0 ≤ (oblX2 x 4 * omega3 x / KA) * (oblX6 x 5 * omega3 x / KB) := mul_nonneg rA0 rB0
  have c3 : 0 ≤ (oblX2 x 3 + oblX0 x 3 / 4) * ((oblX2 x 4 * omega3 x / KA) * (oblX6 x 5 * omega3 x / KB)) :=
    mul_nonneg (by positivity) R0
  have c5 : 0 ≤ (oblX2 x 5 + oblX0 x 5 / 4) * ((oblX2 x 4 * omega3 x / KA) * (oblX6 x 5 * omega3 x / KB)) :=
    mul_nonneg (by positivity) R0
  have B3 := step3 (X := oblX0 x 3) (Y := oblX2 x 3) hg11 hg22 h01n h02n hM3 hp.le hq.le
    (by rw [A3]; linarith) rA0 R1 R2 cut
  have B5 := step3 (X := oblX0 x 5) (Y := oblX2 x 5) hg11 hg22 h01n h02n hM3 hd0.le he.le
    (by linarith) rA0 R1 R2 cut
  rw [A3] at B3
  have P3 : 0 < zrow x (oblX0 x 3) (oblX2 x 3) := by
    unfold zrow
    have := mul_pos hg11 hg22
    linarith [mul_pos this (sub_pos.2 s3)]
  have P5 : 0 < zrow x (oblX0 x 5) (oblX2 x 5) := by
    unfold zrow
    have := mul_pos hg11 hg22
    linarith [mul_pos this (sub_pos.2 s5)]
  rcases lev16_fail_M3 F h hM3 h01n h02n hd hs hab h9a harch h346 h235 with h1 | h1 <;> linarith

end Minimality.Cell1M3
