module

public import Minimality.A584

/-!
# A585: `Ax.m` rows `#2` (`z5 < z6`) and `#3` (`z5 < z4`) at `u4 = x4 - x0` on the R16 tie slice (Carbon A585)

Carbon A585 Theorems 1 and 2: at the tie `h12 = h02`, subtracting `(1 - a) * hole5` cancels the `h01` term, and
the R16 facet sign `⟪N8, V126⟫ < 0` (in the form `(-w8)(G22 + h02) > (a q - b p)(G11 + h02)`) pays for the `G11` term.
What is left is a sum of nonnegative terms under five shape signs (`ShapeA585`, SAMPLED: they hold on every exact
slice point tested, see the report).

* `row2_core`, `row3_core` (pure): the two certificates (`linear_combination`).
* `aqbp_pos`: `a q - b p > 0` for every type-24 facet structure (copy of the argument in the non-module
  `Cell1E5T.f8_gap`).
* `z56_u4_pos`, `z54_u4_pos`: rows `#2`, `#3` on the slice from OB1, `HoleRows`, the tie, `⟪N8, V126⟫ < 0`,
  `a < 1` and `A585Shape`.
* `sig6neg_rupert'''`: `A584.sig6neg_rupert''` with `hsplit` reduced to `LC016Rows F ∨ z2(u4) < z5(u4)` (row `#1`),
  under the named shape hypothesis `A585Shape x`.

Status (exact BigRat, a585.cc): `A585Shape` holds on all 137 + 973 exact slice points (min S3' 0.092,
S3_h01 0.059); it FAILS at 4 exact points that pass every slice filter except `¬Res635` (S3' on all 4, S2' on 1;
rows #2/#3 still hold there).  The remainder `LC016Rows F ∨ z2(u4) < z5(u4)` is FALSE at 2 exact slice points
(a585t/h1fail.raw, e < 1; other LC letters L235/L236/L025 exist there), so `hsplit` is not dischargeable as is.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.A585

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.Split
open Minimality.T24.Kenobi Minimality.Cell2LC Minimality.H24K.SAT Minimality.AxM Minimality.A584

/-! ### Pure certificates -/

/-- **Row `#2` certificate (Carbon A585 Theorem 1).**  `G01 = -h01`, `G02 = -h02`, `G12 = -h12` are the signed
frame inner products, `g_i = ⟪e_i, x4 - x0⟫`, `Z = z6(u4) - z5(u4)`, `n1 = ⟪N8, x2 - x1⟫`, `k = -f8(x1)`,
`D = a q - b p`, `W = -w8 = p (1 - c) - a (1 - r)`. -/
theorem row2_core {a b c d e f o3 G00 G11 G22 G01 G02 G12 n1 k D W g0 g1 g2 Z : ℝ}
    (hk : 0 < k) (hD : 0 < D) (hnk : D * n1 = -W * k) (ha : a ≤ 1) (hb : 0 < b) (hd : 0 ≤ d) (he : 0 < e)
    (hG00 : 0 < G00) (hG22 : 0 ≤ G22) (h01 : G01 ≤ 0) (h02 : G02 ≤ 0) (htie : G02 = G12)
    (hole5 : 0 ≤ (d - 1) * G00 + f * o3 * G22 - e * -G01 - ((d - 1) * o3 + f) * -G02 - e * o3 * -G12)
    (hr16 : (G22 - G12) * n1 + (G11 - G12) * k < 0)
    (hS : b * e * W ≤ (c * (1 - f) - (1 - a) * f * o3) * D)
    (hH : 0 ≤ (c * (d + e) + (1 - f) * (1 - a - b) + (1 - a) * ((d + e - 1) * o3 + f)) * D + b * e * (D - W))
    (hg0 : g0 = (a - 1) * G00 + b * G01 + c * G02) (hg1 : g1 = a * G01 + b * G11 + c * G12 - G01)
    (hg2 : g2 = a * G02 + b * G12 + c * G22 - G02) (hZ : Z = g2 - (d * g0 + e * g1 + f * g2)) : 0 < Z := by
  rw [← htie] at hole5 hr16 hg1 hg2
  have key : k * D * Z =
      D * (1 - a) * k * ((d - 1) * G00 + f * o3 * G22 - e * -G01 - ((d - 1) * o3 + f) * -G02 - e * o3 * -G02) +
      b * e * D * (-((G22 - G02) * n1 + (G11 - G02) * k)) +
      D * (1 - a) * k * G00 + D * b * d * k * (-G01) +
      k * ((c * (1 - f) - (1 - a) * f * o3) * D - b * e * W) * G22 +
      k * ((c * (d + e) + (1 - f) * (1 - a - b) + (1 - a) * ((d + e - 1) * o3 + f)) * D + b * e * (D - W)) *
        (-G02) := by
    rw [hZ, hg0, hg1, hg2]; linear_combination (b * e * (G22 - G02)) * hnk
  have hDa : 0 ≤ D * (1 - a) * k := mul_nonneg (mul_nonneg hD.le (by linarith)) hk.le
  have t1 := mul_nonneg hDa hole5
  have t2 : 0 < b * e * D * (-((G22 - G02) * n1 + (G11 - G02) * k)) :=
    mul_pos (mul_pos (mul_pos hb he) hD) (by linarith)
  have t3 : 0 ≤ D * (1 - a) * k * G00 := mul_nonneg hDa hG00.le
  have t4 : 0 ≤ D * b * d * k * (-G01) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hD.le hb.le) hd) hk.le) (by linarith)
  have t5 : 0 ≤ k * ((c * (1 - f) - (1 - a) * f * o3) * D - b * e * W) * G22 :=
    mul_nonneg (mul_nonneg hk.le (by linarith)) hG22
  have t6 : 0 ≤ k * ((c * (d + e) + (1 - f) * (1 - a - b) + (1 - a) * ((d + e - 1) * o3 + f)) * D +
      b * e * (D - W)) * (-G02) := mul_nonneg (mul_nonneg hk.le hH) (by linarith)
  have : 0 < k * D * Z := by rw [key]; linarith
  exact pos_of_mul_pos_right this (mul_pos hk hD).le

/-- **Row `#3` certificate (Carbon A585 Theorem 2)**, with `μ ≥ max(0, b (e - b))`; `Z = z4(u4) - z5(u4)`. -/
theorem row3_core {a b c d e f o3 G00 G11 G22 G01 G02 G12 n1 k D W g0 g1 g2 Z μ : ℝ}
    (hk : 0 < k) (hD : 0 < D) (hnk : D * n1 = -W * k) (ha : a < 1) (hb : 0 ≤ b)
    (hG00 : 0 < G00) (hG11 : 0 ≤ G11) (hG22 : 0 ≤ G22) (h01 : G01 ≤ 0) (h02 : G02 ≤ 0) (htie : G02 = G12)
    (hμ0 : 0 ≤ μ) (hμ : b * (e - b) ≤ μ)
    (hole5 : 0 ≤ (d - 1) * G00 + f * o3 * G22 - e * -G01 - ((d - 1) * o3 + f) * -G02 - e * o3 * -G12)
    (hr16 : (G22 - G12) * n1 + (G11 - G12) * k < 0)
    (hh01 : 2 * a ≤ 1 + d)
    (hS : μ * W ≤ (c * (c - f) - (1 - a) * f * o3) * D)
    (hH : 0 ≤ (c * (d + e - a - b) - (c - f) * (a + b - 1) + (1 - a) * ((d + e - 1) * o3 + f)) * D +
      μ * (D - W))
    (hg0 : g0 = (a - 1) * G00 + b * G01 + c * G02) (hg1 : g1 = a * G01 + b * G11 + c * G12 - G01)
    (hg2 : g2 = a * G02 + b * G12 + c * G22 - G02) (hZ : Z = (a - d) * g0 + (b - e) * g1 + (c - f) * g2) :
    0 < Z := by
  rw [← htie] at hole5 hr16 hg1 hg2
  have key : k * D * Z =
      D * (1 - a) * k * ((d - 1) * G00 + f * o3 * G22 - e * -G01 - ((d - 1) * o3 + f) * -G02 - e * o3 * -G02) +
      μ * D * (-((G22 - G02) * n1 + (G11 - G02) * k)) +
      D * (1 - a) ^ 2 * k * G00 + D * b * (1 + d - 2 * a) * k * (-G01) +
      k * ((c * (c - f) - (1 - a) * f * o3) * D - μ * W) * G22 +
      k * ((c * (d + e - a - b) - (c - f) * (a + b - 1) + (1 - a) * ((d + e - 1) * o3 + f)) * D +
        μ * (D - W)) * (-G02) +
      D * (μ - b * (e - b)) * k * G11 := by
    rw [hZ, hg0, hg1, hg2]; linear_combination (μ * (G22 - G02)) * hnk
  have hDa : 0 ≤ D * (1 - a) * k := mul_nonneg (mul_nonneg hD.le (by linarith)) hk.le
  have t1 := mul_nonneg hDa hole5
  have t2 : 0 ≤ μ * D * (-((G22 - G02) * n1 + (G11 - G02) * k)) :=
    mul_nonneg (mul_nonneg hμ0 hD.le) (by linarith)
  have t3 : 0 < D * (1 - a) ^ 2 * k * G00 :=
    mul_pos (mul_pos (mul_pos hD (pow_pos (by linarith) 2)) hk) hG00
  have t4 : 0 ≤ D * b * (1 + d - 2 * a) * k * (-G01) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hD.le hb) (by linarith)) hk.le) (by linarith)
  have t5 : 0 ≤ k * ((c * (c - f) - (1 - a) * f * o3) * D - μ * W) * G22 :=
    mul_nonneg (mul_nonneg hk.le (by linarith)) hG22
  have t6 : 0 ≤ k * ((c * (d + e - a - b) - (c - f) * (a + b - 1) + (1 - a) * ((d + e - 1) * o3 + f)) * D +
      μ * (D - W)) * (-G02) := mul_nonneg (mul_nonneg hk.le hH) (by linarith)
  have t7 : 0 ≤ D * (μ - b * (e - b)) * k * G11 :=
    mul_nonneg (mul_nonneg (mul_nonneg hD.le (by linarith)) hk.le) hG11
  have : 0 < k * D * Z := by rw [key]; linarith
  exact pos_of_mul_pos_right this (mul_pos hk hD).le

/-- A satisfying instance of `row2_core` (`a = 1/2, b = 1/10, c = 9/10, d = 9/10, e = 1/2, f = 1/5, ω3 = 1`,
`G00 = G11 = G22 = 1`, `G01 = G02 = G12 = 0`, `n1 = -2`, `k = 1`, `D = 1`, `W = 2`). -/
example : (0 : ℝ) < 9/10 - ((9/10) * (-1/2) + (1/2) * (1/10) + (1/5) * (9/10)) :=
  row2_core (a := 1/2) (b := 1/10) (c := 9/10) (d := 9/10) (e := 1/2) (f := 1/5) (o3 := 1) (G00 := 1) (G11 := 1)
    (G22 := 1) (G01 := 0) (G02 := 0) (G12 := 0) (n1 := -2) (k := 1) (D := 1) (W := 2) (g0 := -1/2) (g1 := 1/10)
    (g2 := 9/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl

/-- A satisfying instance of `row3_core` (the same data, `μ = b (e - b) = 1/25`). -/
example : (0 : ℝ) < (1/2 - 9/10) * (-1/2) + (1/10 - 1/2) * (1/10) + (9/10 - 1/5) * (9/10) :=
  row3_core (a := 1/2) (b := 1/10) (c := 9/10) (d := 9/10) (e := 1/2) (f := 1/5) (o3 := 1) (G00 := 1) (G11 := 1)
    (G22 := 1) (G01 := 0) (G02 := 0) (G12 := 0) (n1 := -2) (k := 1) (D := 1) (W := 2) (μ := 1/25) (g0 := -1/2)
    (g1 := 1/10) (g2 := 9/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rfl

/-! ### The shape signs -/

/-- Carbon A585's five shape signs `(S2')`, `(H2_02)`, `(S3_h01)`, `(S3')`, `(H3_02)`, multiplied out by
`D = a q - b p > 0` (`W = -w8 = p (1 - c) - a (1 - r)`, `μ = max(0, b (e - b))`). -/
def ShapeA585 (p q r a b c d e f o3 : ℝ) : Prop :=
  b * e * (p * (1 - c) - a * (1 - r)) ≤ (c * (1 - f) - (1 - a) * f * o3) * (a * q - b * p) ∧
  0 ≤ (c * (d + e) + (1 - f) * (1 - a - b) + (1 - a) * ((d + e - 1) * o3 + f)) * (a * q - b * p) +
    b * e * ((a * q - b * p) - (p * (1 - c) - a * (1 - r))) ∧
  2 * a ≤ 1 + d ∧
  max 0 (b * (e - b)) * (p * (1 - c) - a * (1 - r)) ≤ (c * (c - f) - (1 - a) * f * o3) * (a * q - b * p) ∧
  0 ≤ (c * (d + e - a - b) - (c - f) * (a + b - 1) + (1 - a) * ((d + e - 1) * o3 + f)) * (a * q - b * p) +
    max 0 (b * (e - b)) * ((a * q - b * p) - (p * (1 - c) - a * (1 - r)))

variable {x : Fin 7 → ℝ³}

/-- The shape signs at `x` (`p, q, r = Y3`, `a, b, c = Y4`, `d, e, f = Y5`, `o3 = ω3`).  SAMPLED (named
hypothesis). -/
def A585Shape (x : Fin 7 → ℝ³) : Prop :=
  ShapeA585 (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) (oblX0 x 5) (oblX2 x 5)
    (oblX6 x 5) (omega3 x)

/-! ### Bridges -/

/-- `a q - b p > 0` for every type-24 facet structure (facet `346` at `x0`, facet `046` at `x3`); the argument of
`Cell1E5T.f8_gap`. -/
theorem aqbp_pos (F : S0xFac 9 s0x_S24 x) : 0 < oblX0 x 4 * oblX2 x 3 - oblX2 x 4 * oblX0 x 3 := by
  have T := T24.M4.type24OfFac F
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hs : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have h0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have e3 := T24.M4.fac_eval F 8 3
  have e4 := T24.M4.fac_eval F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  have ev := T24.M4.fac_eval F 4 3
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev
  have f43 := F.neg 4 3 (by decide)
  have rel := T24.WallFoot126.f4_rel F
  have hw4 : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4; exact div_mul_cancel₀ _ hb.ne'
  set p := oblX0 x 3; set q := oblX2 x 3; set r := oblX6 x 3
  set a := oblX0 x 4; set b := oblX2 x 4; set c := oblX6 x 4
  set s := F.f 8 (x 1); set f0 := F.f 8 (x 0); set f2 := F.f 8 (x 2)
  have hm : 0 < -s := by linarith
  have E1 : p * (f0 - s) + q * (f2 - s) = (1 - r) * (-s) := by linear_combination -e3
  have E2 : a * (f0 - s) + b * (f2 - s) = (1 - c) * (-s) := by linear_combination -e4
  have hK : 0 < b * (1 - p - r) + q * (a + c - 1) := by
    have h1 : 0 < 1 - p - r + q * omega4 x := by
      have : F.f 4 (x 1) * (1 - p - r + q * omega4 x) < 0 := by
        have := ev; rw [rel] at *; nlinarith
      by_contra hcon; push Not at hcon; nlinarith [F.neg 4 1 (by decide)]
    have := mul_pos hb h1
    nlinarith
  by_contra hcon; push Not at hcon
  have i0 : (a * q - b * p) * (f0 - s) = (-s) * (q * (1 - c) - b * (1 - r)) := by
    linear_combination q * E2 - b * E1
  have : (a * q - b * p) * ((-s) - (f0 - s)) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg hcon; linarith
  nlinarith [mul_pos hm hK]

/-- Facet `346` on the `x2 - x1` axis: `(a q - b p) n1 = w8 k` (`n1 = ⟪N8, x2 - x1⟫`, `k = -f8(x1)`). -/
theorem nk_id (F : S0xFac 9 s0x_S24 x) :
    (oblX0 x 4 * oblX2 x 3 - oblX2 x 4 * oblX0 x 3) * ⟪F.N 8, x 2 - x 1⟫ =
      -(oblX0 x 3 * (1 - oblX6 x 4) - oblX0 x 4 * (1 - oblX6 x 3)) * (-F.f 8 (x 1)) := by
  have e3 := R16Lex.fac_rep F 8 3
  have e4 := R16Lex.fac_rep F 8 4
  rw [F.inner_sub 8 3 1, F.inner_sub 8 6 1, F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.inner_sub 8 4 1, F.inner_sub 8 6 1, F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  linear_combination (-oblX0 x 4) * e3 + oblX0 x 3 * e4

/-- R16's facet `346` sign at `V126` in frame form. -/
theorem r16_frame (F : S0xFac 9 s0x_S24 x) (h8 : ⟪F.N 8, FootView126.V126 x⟫ < 0) :
    (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫) * ⟪F.N 8, x 2 - x 1⟫ +
      (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫) * (-F.f 8 (x 1)) < 0 := by
  rw [R16Lex.inner_V126 F 8, F.inner_sub 8 6 1, F.zero 8 6 (by decide)] at h8
  simp only [FootView126.A126, FootView126.B126, TailK2Close.Gm, CoverOB1.frameGram, Matrix.of_apply] at h8
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h8
  linear_combination h8

/-- `hole5` (`HoleRows.2.2.2`) in inner-product form. -/
theorem hole5_frame (F : S0xFac 9 s0x_S24 x) (hR : LC126Red.HoleRows x) :
    0 ≤ (oblX0 x 5 - 1) * ⟪x 0 - x 1, x 0 - x 1⟫ + oblX6 x 5 * omega3 x * ⟪x 6 - x 1, x 6 - x 1⟫ -
      oblX2 x 5 * -⟪x 0 - x 1, x 2 - x 1⟫ - ((oblX0 x 5 - 1) * omega3 x + oblX6 x 5) * -⟪x 0 - x 1, x 6 - x 1⟫ -
      oblX2 x 5 * omega3 x * -⟪x 2 - x 1, x 6 - x 1⟫ := by
  have h5 := hR.2.2.2
  obtain ⟨y0, y1, y2⟩ := TailK1aClose.yf_obl F 5
  simp only [TailK2Close.Yf] at y0 y1 y2
  simp only [TailK2Close.Gm, CoverOB1.frameGram, Matrix.of_apply, TailK2Close.Yf, y0, y1, y2] at h5
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h5
  linear_combination h5

/-- The frame columns at `u4 = x4 - x0`. -/
theorem g_u4 (F : S0xFac 9 s0x_S24 x) :
    ⟪x 0 - x 1, x 4 - x 0⟫ = (oblX0 x 4 - 1) * ⟪x 0 - x 1, x 0 - x 1⟫ + oblX2 x 4 * ⟪x 0 - x 1, x 2 - x 1⟫ +
      oblX6 x 4 * ⟪x 0 - x 1, x 6 - x 1⟫ ∧
    ⟪x 2 - x 1, x 4 - x 0⟫ = oblX0 x 4 * ⟪x 0 - x 1, x 2 - x 1⟫ + oblX2 x 4 * ⟪x 2 - x 1, x 2 - x 1⟫ +
      oblX6 x 4 * ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ ∧
    ⟪x 6 - x 1, x 4 - x 0⟫ = oblX0 x 4 * ⟪x 0 - x 1, x 6 - x 1⟫ + oblX2 x 4 * ⟪x 2 - x 1, x 6 - x 1⟫ +
      oblX6 x 4 * ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
  have hu : x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
  refine ⟨?_, ?_, ?_⟩
  · rw [hu, inner_sub_right, real_inner_comm (x 4 - x 1), T24.M4.inner_rep F 4,
      real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1)]; ring
  · rw [hu, inner_sub_right, real_inner_comm (x 4 - x 1), T24.M4.inner_rep F 4,
      real_inner_comm (x 2 - x 1) (x 6 - x 1), real_inner_comm (x 0 - x 1) (x 2 - x 1)]
  · rw [hu, inner_sub_right, real_inner_comm (x 4 - x 1), T24.M4.inner_rep F 4,
      real_inner_comm (x 0 - x 1) (x 6 - x 1)]

/-- `⟪x v - x w, u⟫` from oblique coordinates. -/
theorem z_diff (F : S0xFac 9 s0x_S24 x) (v w : Fin 7) (u : ℝ³) :
    ⟪x v - x w, u⟫ = (oblX0 x v - oblX0 x w) * ⟪x 0 - x 1, u⟫ + (oblX2 x v - oblX2 x w) * ⟪x 2 - x 1, u⟫ +
      (oblX6 x v - oblX6 x w) * ⟪x 6 - x 1, u⟫ := by
  rw [show x v - x w = (x v - x 1) - (x w - x 1) by abel, inner_sub_left, T24.M4.inner_rep F v,
    T24.M4.inner_rep F w]; ring

/-- Common slice data for rows `#2`, `#3`. -/
theorem slice_data (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    0 < -F.f 8 (x 1) ∧ 0 < ⟪x 0 - x 1, x 0 - x 1⟫ ∧ 0 ≤ ⟪x 2 - x 1, x 2 - x 1⟫ ∧
      0 ≤ ⟪x 6 - x 1, x 6 - x 1⟫ ∧ ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 ∧ ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0 := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  exact ⟨neg_pos.2 (F.neg 8 1 (by decide)),
    real_inner_self_pos.mpr (sub_ne_zero.mpr (hx.ne (show (0 : Fin 7) ≠ 1 by decide))),
    real_inner_self_nonneg, real_inner_self_nonneg, hO.1, hO.2.1⟩

/-- **Row `#2` (Carbon A585 Theorem 1): `z5(u4) < z6(u4)`** on the R16 tie, under `A585Shape`. -/
theorem z56_u4_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫) (h8 : ⟪F.N 8, FootView126.V126 x⟫ < 0)
    (ha : oblX0 x 4 ≤ 1) (hS : A585Shape x) : 0 < ⟪x 6 - x 5, x 4 - x 0⟫ := by
  have T := T24.M4.type24OfFac F
  obtain ⟨hk, hG00, -, hG22, h01, h02⟩ := slice_data F hO
  obtain ⟨g0, g1, g2⟩ := g_u4 F
  obtain ⟨-, -, -, -, -, -, -, -, -, o60, o62, o66⟩ := Minimality.Cell2LC.obl_valsC F
  have hZ := z_diff F 6 5 (x 4 - x 0)
  rw [o60, o62, o66] at hZ
  obtain ⟨S2, H2, -, -, -⟩ := hS
  exact row2_core hk (aqbp_pos F) (nk_id F) ha (T.X2_pos (v := 4) (by decide)) (T.X0_pos (v := 5) (by decide)).le
    (T.X2_pos (v := 5) (by decide)) hG00 hG22 h01 h02 htie (hole5_frame F hR) (r16_frame F h8) S2 H2 g0 g1 g2
    (by rw [hZ]; ring)

/-- **Row `#3` (Carbon A585 Theorem 2): `z5(u4) < z4(u4)`** on the R16 tie, under `A585Shape`. -/
theorem z54_u4_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫) (h8 : ⟪F.N 8, FootView126.V126 x⟫ < 0)
    (ha : oblX0 x 4 < 1) (hS : A585Shape x) : 0 < ⟪x 4 - x 5, x 4 - x 0⟫ := by
  have T := T24.M4.type24OfFac F
  obtain ⟨hk, hG00, hG11, hG22, h01, h02⟩ := slice_data F hO
  obtain ⟨g0, g1, g2⟩ := g_u4 F
  have hZ := z_diff F 4 5 (x 4 - x 0)
  obtain ⟨-, -, h3, S3, H3⟩ := hS
  exact row3_core hk (aqbp_pos F) (nk_id F) ha (T.X2_pos (v := 4) (by decide)).le hG00 hG11 hG22 h01 h02 htie
    (le_max_left _ _) (le_max_right _ _) (hole5_frame F hR) (r16_frame F h8) h3 S3 H3 g0 g1 g2 hZ

/-- **`sig6neg_rupert'''`**: `A584.sig6neg_rupert''` with rows `#2`, `#3` proved (under the named shape signs
`A585Shape`), so `hsplit` is reduced to `LC016Rows F ∨ z2(u4) < z5(u4)`. -/
theorem sig6neg_rupert''' (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : LC126Red.HoleRows x) (hq : TailK2Close.Yf x 3 1 ≤ 1) (hr : TailK2Close.Yf x 3 2 < 1)
    (hpr : 1 ≤ TailK2Close.Yf x 3 0 + TailK2Close.Yf x 3 2)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR16 : LC126Red.R16 ⟪F.N 2, FootView126.V126 x⟫ ⟪F.N 3, FootView126.V126 x⟫
      ⟪F.N 4, FootView126.V126 x⟫ ⟪F.N 6, FootView126.V126 x⟫ ⟪F.N 8, FootView126.V126 x⟫
      (FootView126.h126 x 5))
    (hσ : ⟪F.N 6, x 0 - x 6⟫ < 0) (ha : oblX0 x 4 < 1) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4)
    (h2 : Cell2LC.Uu x < omega5 x * Cell2LC.Vv x) (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x)
    (hS : A585Shape x) (hsplit : LC016Rows F ∨ 0 < ⟪x 5 - x 2, x 4 - x 0⟫) :
    Gen.LexAny F ∨ Gen.SplitAny F ∨ LCTriAny F := by
  refine sig6neg_rupert'' F hs ht hx3 hO hC hR hq hr hpr htie hR16 hσ ha hab h2 h7 ?_
  rcases hsplit with hL | h1
  · exact Or.inl hL
  · exact Or.inr ⟨h1, z56_u4_pos F hO hR htie hR16.2.2.2.2.1 ha.le hS,
      z54_u4_pos F hO hR htie hR16.2.2.2.2.1 ha hS⟩

end Minimality.A585
