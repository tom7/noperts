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

/-- `Z53Cert` at `x`. SAMPLED (named hypothesis). -/
def Z53Shape (x : Fin 7 → ℝ³) : Prop :=
  Z53Cert (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) (omega3 x)

private theorem hv7_of (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x) :
    ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ <
      omega3 x * (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫) := by
  have hV : Cell2LC.Vv x = ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [Cell2LC.Vv, show x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) by abel, inner_sub_right]
  have hU : Cell2LC.Uu x = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [Cell2LC.Uu, show x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) by abel, inner_sub_right,
      real_inner_comm (x 0 - x 1) (x 6 - x 1)]
  rw [hV, hU] at h7; linarith

/-- **`z1 < z6` at `b = x3 - x2`**, unconditionally on the R16 tie (no `n8row`, no shape sign). -/
theorem z16_b (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫) (hq : oblX2 x 3 ≤ 1)
    (hpr : 1 ≤ oblX0 x 3 + oblX6 x 3) (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x) :
    ⟪x 1, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ := by
  have T := T24.M4.type24OfFac F
  have hr : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq0 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hG22 : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (hx.ne (show (6 : Fin 7) ≠ 1 by decide)))
  have h3 := Minimality.Cell2LC.hrep x F 3
  set e0 := x 0 - x 1; set e2 := x 2 - x 1; set e6 := x 6 - x 1
  have eb : x 3 - x 2 = oblX0 x 3 • e0 + (oblX2 x 3 - 1) • e2 + oblX6 x 3 • e6 := by
    rw [show x 3 - x 2 = (x 3 - x 1) - e2 by simp only [e2]; abel, h3]; module
  have ho3 : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have key := z61_uncond (G00 := ⟪e0, e0⟫) (G22 := ⟪e6, e6⟫) (h02 := -⟪e0, e6⟫) hG22
    (neg_nonneg.2 hO.2.1) hp hq hr (by linarith) ho3 (by nlinarith [real_inner_mul_inner_self_le e0 e6])
    (by have := hv7_of h7; linarith)
  have e : ⟪e6, x 3 - x 2⟫ = oblX0 x 3 * ⟪e0, e6⟫ + (oblX2 x 3 - 1) * ⟪e2, e6⟫ + oblX6 x 3 * ⟪e6, e6⟫ := by
    rw [eb]
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm e0 e6, real_inner_comm e2 e6]
  have : ⟪x 6 - x 1, x 3 - x 2⟫ = ⟪x 6, x 3 - x 2⟫ - ⟪x 1, x 3 - x 2⟫ := inner_sub_left _ _ _
  rw [← htie] at e
  nlinarith

/-- **`z5 < z3` at `b = x3 - x2`** on the R16 tie (`h7`, `hole4`, `Z53Shape`; no `n8row`). -/
theorem z53_b (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫)
    (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x) (hS : Z53Shape x) :
    ⟪x 5, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by
  obtain ⟨-, hG00, hG11, hG22, h01, h02⟩ := A585.slice_data F hO
  obtain ⟨c11, l1, l4, hl1, hl4, c00, c22, c01, c02⟩ := hS
  have hv7 := hv7_of h7
  have h3 := Minimality.Cell2LC.hrep x F 3
  have h5 := Minimality.Cell2LC.hrep x F 5
  set e0 := x 0 - x 1; set e2 := x 2 - x 1; set e6 := x 6 - x 1
  set p := oblX0 x 3; set q := oblX2 x 3; set r := oblX6 x 3
  set d := oblX0 x 5; set e := oblX2 x 5; set f := oblX6 x 5
  have eb : x 3 - x 2 = p • e0 + (q - 1) • e2 + r • e6 := by
    rw [show x 3 - x 2 = (x 3 - x 1) - e2 by simp only [e2]; abel, h3]; module
  have e35 : x 3 - x 5 = (p - d) • e0 + (q - e) • e2 + (r - f) • e6 := by
    rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, h3, h5]; module
  have hv7' : ⟪e0, e0⟫ - ⟪e0, e6⟫ < omega3 x * (⟪e6, e6⟫ - ⟪e0, e6⟫) := hv7
  have key := z53_core0 (p := p) (q := q) (r := r) (d := d) (e := e) (f := f) (G02 := ⟪e0, e6⟫) hG00 hG11 hG22 h01
    (htie ▸ h02) hv7' (by have := A585.hole5_frame F hR; rw [htie] at this ⊢; exact this) hl1 hl4 c00 c11 c22 c01 c02
  have ip : ⟪x 3 - x 5, x 3 - x 2⟫ = (p - d) * p * ⟪e0, e0⟫ + ((p - d) * (q - 1) + (q - e) * p) * ⟪e0, e2⟫ +
      (q - e) * (q - 1) * ⟪e2, e2⟫ + ((p - d) * r + (r - f) * p) * ⟪e0, e6⟫ +
      ((q - e) * r + (r - f) * (q - 1)) * ⟪e2, e6⟫ + (r - f) * r * ⟪e6, e6⟫ := by
    rw [e35, eb]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm e0 e2, real_inner_comm e0 e6, real_inner_comm e2 e6]
    ring
  have : ⟪x 3 - x 5, x 3 - x 2⟫ = ⟪x 3, x 3 - x 2⟫ - ⟪x 5, x 3 - x 2⟫ := inner_sub_left _ _ _
  rw [← htie] at ip
  linarith

/-- **`slice_u36'`**: as `U36.slice_u36` with `S2`, `n8row` and the `z1 < z6` shape sign removed; the shape
hypothesis is only `Z53Shape` (for `z5 < z3`). -/
theorem slice_u36 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫)
    (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x) (hq : oblX2 x 3 ≤ 1) (hpr : 1 ≤ oblX0 x 3 + oblX6 x 3)
    (hS : Z53Shape x) (h05 : 0 < ⟪x 5 - x 0, x 3 - x 2⟫) : Gen.LexAny F := by
  rw [inner_sub_left] at h05
  exact U36.e23_lexAny F hq (by linarith) (z53_b F hO hR htie h7 hS) (z16_b F hO htie hq hpr h7)

/-- **`sig6neg_rupert6`**: `U36.sig6neg_rupert5` with `U36Shape` replaced by `Z53Shape`. -/
theorem sig6neg_rupert6 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : LC126Red.HoleRows x) (hq : TailK2Close.Yf x 3 1 ≤ 1) (hr : TailK2Close.Yf x 3 2 < 1)
    (hpr : 1 ≤ TailK2Close.Yf x 3 0 + TailK2Close.Yf x 3 2)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR16 : LC126Red.R16 ⟪F.N 2, FootView126.V126 x⟫ ⟪F.N 3, FootView126.V126 x⟫
      ⟪F.N 4, FootView126.V126 x⟫ ⟪F.N 6, FootView126.V126 x⟫ ⟪F.N 8, FootView126.V126 x⟫
      (FootView126.h126 x 5))
    (hσ : ⟪F.N 6, x 0 - x 6⟫ < 0) (ha : oblX0 x 4 < 1) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4)
    (h2 : Cell2LC.Uu x < omega5 x * Cell2LC.Vv x) (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x)
    (hS : A585.A585Shape x) (hS' : Z53Shape x)
    (hsplit : AxM.LC016Rows F ∨ 0 < ⟪x 5 - x 2, x 4 - x 0⟫ ∨ A589.L235Rows F ∨ A589.L235Rows5 F ∨
      0 < ⟪x 5 - x 0, x 3 - x 2⟫) :
    Gen.LexAny F ∨ Gen.SplitAny F ∨ LCTriAny F := by
  rcases hsplit with h | h | h | h | h05
  · exact A589.sig6neg_rupert4 F hs ht hx3 hO hC hR hq hr hpr htie hR16 hσ ha hab h2 h7 hS (Or.inl h)
  · exact A589.sig6neg_rupert4 F hs ht hx3 hO hC hR hq hr hpr htie hR16 hσ ha hab h2 h7 hS (Or.inr (Or.inl h))
  · exact A589.sig6neg_rupert4 F hs ht hx3 hO hC hR hq hr hpr htie hR16 hσ ha hab h2 h7 hS
      (Or.inr (Or.inr (Or.inl h)))
  · exact A589.sig6neg_rupert4 F hs ht hx3 hO hC hR hq hr hpr htie hR16 hσ ha hab h2 h7 hS
      (Or.inr (Or.inr (Or.inr h)))
  · have hy := TailK1aClose.yf_obl F 3
    have hq' : oblX2 x 3 ≤ 1 := by rw [← hy.2.1]; exact hq
    have hpr' : 1 ≤ oblX0 x 3 + oblX6 x 3 := by rw [← hy.1, ← hy.2.2]; exact hpr
    exact Or.inl (slice_u36 F hO hR htie h7 hq' hpr' hS' h05)

end Minimality.U36b
