import Minimality.Cell1LevD
import Minimality.SideA

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24
  Minimality.Cell1Wire Minimality.Cell1E5T Minimality.Cell1E5T6 Minimality.Cell1E9EP
  Minimality.Cell1Lev Minimality.Cell1LevD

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

end Minimality.Cell1M3
