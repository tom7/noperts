module

public import Minimality.U36

@[expose] public section

/-!
# a595t: `U36` without `S2`, `n8row` and `U36Shape` for `z1 < z6`

Carbon A595: at the tie, `⟪x6 - x1, x3 - x2⟫ = r G22 - (p + q - 1) h02 > 0` from PD, `hole4` (as `h7`), `OB1` and
`q ≤ 1` alone.  The shape sign `S2` is not needed (and is false at an exact point of the pre-slice, closed there by
`L235:35>2`).  For `z5 < z3` the LP certificate can take `l2 = 0` (no `n8row`); the remaining named hypothesis is
`Z53Cert` (`l1, l4` only).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.H24K.SAT
  Minimality.T24.Kenobi Minimality.Split

namespace Minimality.U36b

variable {x : Fin 7 → ℝ³}

/-- **`z1 < z6` core (Carbon A595 Thm 1)**: `0 < r G22 - (p + q - 1) h02`. -/
theorem z61_uncond {G00 G22 h02 p q r o3 : ℝ}
    (hG22 : 0 < G22) (hh : 0 ≤ h02) (hp : 0 < p) (hq1 : q ≤ 1) (hr : 0 < r)
    (hpqr : 0 < p + q + r - 1) (ho3 : p * o3 = q + r - 1)
    (hpd : h02 ^ 2 ≤ G00 * G22)
    (h4 : G00 + h02 < o3 * (G22 + h02)) :
    0 < r * G22 - (p + q - 1) * h02 := by
  have s1 : h02 < o3 * G22 := by
    by_contra hc
    rw [not_lt] at hc
    have h1 : G00 * G22 < (o3 * G22 + (o3 - 1) * h02) * G22 := mul_lt_mul_of_pos_right (by linarith) hG22
    nlinarith [mul_nonneg (by linarith : 0 ≤ h02 + G22) (by linarith : 0 ≤ h02 - o3 * G22)]
  have s2 : (p + q - 1) * o3 ≤ r := by
    have e : p * (r - (p + q - 1) * o3) = (1 - q) * (p + q + r - 1) := by
      linear_combination (-(p + q - 1)) * ho3
    have : 0 ≤ p * (r - (p + q - 1) * o3) := by rw [e]; exact mul_nonneg (by linarith) hpqr.le
    have := nonneg_of_mul_nonneg_right this hp
    linarith
  rcases le_or_gt (p + q - 1) 0 with hc | hc
  · nlinarith [mul_nonneg (neg_nonneg.2 hc) hh, mul_pos hr hG22]
  · have : (p + q - 1) * h02 < (p + q - 1) * (o3 * G22) := mul_lt_mul_of_pos_left s1 hc
    nlinarith [mul_le_mul_of_nonneg_right s2 hG22.le]

/-- An instance of `z61_uncond` (`G00 = 0`, `G22 = 1`, `h02 = 0`, `p = q = r = 1`, `o3 = 1`). -/
example : (0 : ℝ) < 1 * 1 - (1 + 1 - 1) * 0 :=
  z61_uncond (G00 := 0) (G22 := 1) (h02 := 0) (p := 1) (q := 1) (r := 1) (o3 := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **`z5 < z3` core with `l2 = 0`** (no `n8row`): `⟪x3 - x5, x3 - x2⟫ > 0` from `h7`, `hole4` and `OB1`. -/
theorem z53_core0 {G00 G11 G22 G01 G02 p q r d e f o3 l1 l4 : ℝ}
    (hG00 : 0 < G00) (hG11 : 0 ≤ G11) (hG22 : 0 ≤ G22) (h01 : G01 ≤ 0) (h02 : G02 ≤ 0)
    (h7 : G00 - G02 < o3 * (G22 - G02))
    (hole4 : 0 ≤ (d - 1) * G00 + f * o3 * G22 - e * -G01 - ((d - 1) * o3 + f) * -G02 - e * o3 * -G02)
    (hl1 : 0 ≤ l1) (hl4 : 0 ≤ l4)
    (c00 : 0 < p * (p - d) + l1 + l4 * (1 - d))
    (c11 : 0 ≤ (q - e) * (q - 1))
    (c22 : 0 ≤ r * (r - f) - l1 * o3 - l4 * f * o3)
    (c01 : 0 ≤ l4 * e - ((p - d) * (q - 1) + (q - e) * p))
    (c02 : 0 ≤ -((p - d) * r + (r - f) * p + (q - e) * r + (r - f) * (q - 1)) + l1 * (1 - o3) +
      l4 * ((d - 1) * o3 + f + e * o3)) :
    0 < (p - d) * p * G00 + ((p - d) * (q - 1) + (q - e) * p) * G01 + (q - e) * (q - 1) * G11 +
      ((p - d) * r + (r - f) * p) * G02 + ((q - e) * r + (r - f) * (q - 1)) * G02 + (r - f) * r * G22 := by
  have key : (p - d) * p * G00 + ((p - d) * (q - 1) + (q - e) * p) * G01 + (q - e) * (q - 1) * G11 +
      ((p - d) * r + (r - f) * p) * G02 + ((q - e) * r + (r - f) * (q - 1)) * G02 + (r - f) * r * G22 =
      l1 * (o3 * (G22 - G02) - (G00 - G02)) +
      l4 * ((d - 1) * G00 + f * o3 * G22 - e * -G01 - ((d - 1) * o3 + f) * -G02 - e * o3 * -G02) +
      (p * (p - d) + l1 + l4 * (1 - d)) * G00 + ((q - e) * (q - 1)) * G11 +
      (r * (r - f) - l1 * o3 - l4 * f * o3) * G22 +
      (l4 * e - ((p - d) * (q - 1) + (q - e) * p)) * (-G01) +
      (-((p - d) * r + (r - f) * p + (q - e) * r + (r - f) * (q - 1)) + l1 * (1 - o3) +
        l4 * ((d - 1) * o3 + f + e * o3)) * (-G02) := by ring
  rw [key]
  have t1 : 0 ≤ l1 * (o3 * (G22 - G02) - (G00 - G02)) := mul_nonneg hl1 (by linarith)
  have t3 := mul_nonneg hl4 hole4
  have t4 := mul_pos c00 hG00
  have t5 := mul_nonneg c11 hG11
  have t6 := mul_nonneg c22 hG22
  have t7 := mul_nonneg c01 (neg_nonneg.2 h01)
  have t8 := mul_nonneg c02 (neg_nonneg.2 h02)
  linarith

/-- An instance of `z53_core0` (`G` = identity, `p = r = 1`, `q = d = f = 1/2`, `e = 2`, `ω3 = 2`, `l = 0`). -/
example : (0 : ℝ) < (1 - 1/2) * 1 * 1 + ((1 - 1/2) * (1/2 - 1) + (1/2 - 2) * 1) * 0 + (1/2 - 2) * (1/2 - 1) * 1 +
    ((1 - 1/2) * 1 + (1 - 1/2) * 1) * 0 + ((1/2 - 2) * 1 + (1 - 1/2) * (1/2 - 1)) * 0 + (1 - 1/2) * 1 * 1 :=
  z53_core0 (G00 := 1) (G11 := 1) (G22 := 1) (G01 := 0) (G02 := 0) (p := 1) (q := 1/2) (r := 1)
    (d := 1/2) (e := 2) (f := 1/2) (o3 := 2) (l1 := 0) (l4 := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The remaining named shape sign for `z5 < z3` (`p q r = X(3)`, `d e f = X(5)`, `o3 = ω3`): an LP certificate
`(l1, l4)` with `l2 = 0`.  SAMPLED (exact BigRat, w727/a595t/a595.cc): holds on all 159 distinct exact slice points of
w727/s6cov/all.txt with `l1 = p (d - p)^+ + 10^-6` and `l4` the least feasible value (Carbon A595 Section 3). -/
def Z53Cert (p q r d e f o3 : ℝ) : Prop :=
  0 ≤ (q - e) * (q - 1) ∧
  ∃ l1 l4 : ℝ, 0 ≤ l1 ∧ 0 ≤ l4 ∧
    0 < p * (p - d) + l1 + l4 * (1 - d) ∧
    0 ≤ r * (r - f) - l1 * o3 - l4 * f * o3 ∧
    0 ≤ l4 * e - ((p - d) * (q - 1) + (q - e) * p) ∧
    0 ≤ -((p - d) * r + (r - f) * p + (q - e) * r + (r - f) * (q - 1)) + l1 * (1 - o3) +
      l4 * ((d - 1) * o3 + f + e * o3)

private theorem hv7_of (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x) :
    ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ <
      omega3 x * (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫) := by
  have hV : Cell2LC.Vv x = ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [Cell2LC.Vv, show x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) by abel, inner_sub_right]
  have hU : Cell2LC.Uu x = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [Cell2LC.Uu, show x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) by abel, inner_sub_right,
      real_inner_comm (x 0 - x 1) (x 6 - x 1)]
  rw [hV, hU] at h7; linarith

end Minimality.U36b
