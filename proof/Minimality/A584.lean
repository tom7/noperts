module

public import Minimality.AxM

/-!
# A584: `Q* > 0` on the R16 tie slice (Carbon A584 Theorem 1) and the `Ax.m` row reductions (A584 Part 2A)

* `qs_core` (pure): Lemma M (`p - 1 = s (a - 1) + t (d - 1)`, `q = s b + t e`, `r = s c + t f`), `t < 1`, facet `046`
  at `x5` (`d + f - ω4 e < 1`, `a + c - 1 = ω4 b`, `ω4 ≥ 0`), `q ≤ 1`, the tie depths `B p < A q`,
  `A (e - q) ≤ B (d - p)` (`z3 < 0 ≤ z5 - z3` at `x0 - x2`) and `σ6 < 0` in Carbon's form
  `(p + r)(1 - e) < (d + f)(1 - q)` give `Q* = (1 - a) e - b (1 - d) > 0`.
* `qs_pos`: the same from `S0xFac` (`σ6 = ⟪N6, x0 - x6⟫ < 0`; the facet `235` shape sign `p f - r d < 0` converts it).
* `z21_u4_pos`, `z10_u4_nonpos`, `z53_u4`: rows `#0` and `#4` of `AxmRows` follow from `#1`, `#3`.
* `sig6neg_rupert''`: `AxM.sig6neg_rupert` with `hQ` discharged and `hsplit` reduced to `LC016Rows F ∨ AxmRows3 x`.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.A584

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.Split
open Minimality.T24.Kenobi Minimality.Cell2LC Minimality.H24K.SAT Minimality.AxM

/-! ### Theorem 1, pure core -/

/-- Step 1: `Q* ≤ 0` forces `e ≤ q`. -/
theorem step1_core {p q a b d e s t A B : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) (hA : 0 < A) (hB : 0 < B)
    (hM0 : p - 1 = s * (a - 1) + t * (d - 1)) (hM1 : q = s * b + t * e)
    (hz3 : B * p < A * q) (hz53 : A * (e - q) ≤ B * (d - p))
    (hQ : (1 - a) * e - b * (1 - d) ≤ 0) : e ≤ q := by
  rcases lt_or_ge d p with h | h
  · have : A * (e - q) < 0 := lt_of_le_of_lt hz53 (mul_neg_of_pos_of_neg hB (by linarith))
    nlinarith
  · have k1 : B * p * (d - p) ≤ A * q * (d - p) := mul_le_mul_of_nonneg_right hz3.le (by linarith)
    have k2 : p * (A * (e - q)) ≤ p * (B * (d - p)) := mul_le_mul_of_nonneg_left hz53 hp
    have k3 : A * (p * e - q * d) ≤ 0 := by nlinarith
    have k4 : p * e - q * d ≤ 0 := by
      by_contra hn; push Not at hn; nlinarith [mul_pos hA hn]
    have k5 : s * ((1 - a) * e) ≤ s * (b * (1 - d)) := mul_le_mul_of_nonneg_left (by linarith) hs
    have k6 : e * (1 - p) ≤ q * (1 - d) := by
      have e1 : e * (1 - p) = s * ((1 - a) * e) + t * e * (1 - d) := by linear_combination (-e) * hM0
      have e2 : q * (1 - d) = s * (b * (1 - d)) + t * e * (1 - d) := by rw [hM1]; ring
      linarith
    nlinarith

/-- Step 2: `e ≤ q`, `t < 1` and facet `046` at `x5` give `p + r > d + f`. -/
theorem step2_core {p q r a b c d e f s t o4 : ℝ} (ht1 : t < 1) (ho4 : 0 ≤ o4)
    (he4 : a + c - 1 = o4 * b) (hw5 : d + f - o4 * e < 1)
    (hM0 : p - 1 = s * (a - 1) + t * (d - 1)) (hM1 : q = s * b + t * e) (hM2 : r = s * c + t * f)
    (heq : e ≤ q) : d + f < p + r := by
  have id : (p + r) - (d + f) = s * (a + c - 1) + (1 - t) * (1 - d - f) := by
    linear_combination hM0 + hM2
  have hsb : (1 - t) * e ≤ s * b := by linarith
  have k : o4 * ((1 - t) * e) ≤ o4 * (s * b) := mul_le_mul_of_nonneg_left hsb ho4
  have k2 : 0 < (1 - t) * (1 - d - f + o4 * e) := mul_pos (by linarith) (by linarith)
  rw [he4] at id
  nlinarith

/-- **Theorem 1 (Carbon A584), pure core.**  `Q* = (1 - a) e - b (1 - d) > 0`. -/
theorem qs_core {p q r a b c d e f s t o4 A B : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) (hA : 0 < A) (hB : 0 < B)
    (ht1 : t < 1) (ho4 : 0 ≤ o4) (he4 : a + c - 1 = o4 * b) (hw5 : d + f - o4 * e < 1)
    (hM0 : p - 1 = s * (a - 1) + t * (d - 1)) (hM1 : q = s * b + t * e) (hM2 : r = s * c + t * f)
    (hq : q ≤ 1) (hdf : 0 ≤ d + f) (hz3 : B * p < A * q) (hz53 : A * (e - q) ≤ B * (d - p))
    (hσ : (p + r) * (1 - e) < (d + f) * (1 - q)) : 0 < (1 - a) * e - b * (1 - d) := by
  by_contra hn; push Not at hn
  have h1 := step1_core hs hp hA hB hM0 hM1 hz3 hz53 hn
  have h2 := step2_core ht1 ho4 he4 hw5 hM0 hM1 hM2 h1
  have k1 : 0 ≤ (p + r) * (q - e) := mul_nonneg (by linarith) (by linarith)
  have k2 : 0 ≤ (p + r - (d + f)) * (1 - q) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- A satisfying instance of `qs_core` (`a = 1/2, b = 2/3, c = 9/10, d = 19/20, e = 3/2, f = 1/20, s = 1,
t = 1/5`, `A = 1`, `B = 3/2`). -/
example : 0 < (1 - (1/2 : ℝ)) * (3/2) - (2/3) * (1 - 19/20) :=
  qs_core (p := 49/100) (q := 29/30) (r := 91/100) (c := 9/10) (f := 1/20) (s := 1) (t := 1/5) (o4 := 3/5)
    (A := 1) (B := 3/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- The facet `235` shape sign `p f - r d < 0` (copy of the non-module `DomSigns.d6_alg`). -/
theorem d6_alg' {p q r d e f o3 o5 : ℝ} (hp : 0 < p) (hf : 0 < f) (h3 : 0 < 1 + o3) (h5 : 0 < 1 + o5)
    (e3 : q + r - o3 * p = 1) (e5 : d + e - o5 * f = 1)
    (l025 : p + q - o5 * r < 1) (l236 : e + f - o3 * d < 1) : p * f - r * d < 0 := by
  have i1 : (1 + o3) * p < (1 + o5) * r := by nlinarith
  have i2 : (1 + o5) * f < (1 + o3) * d := by nlinarith
  have key : ((1 + o3) * p) * ((1 + o5) * f) < ((1 + o5) * r) * ((1 + o3) * d) :=
    mul_lt_mul'' i1 i2 (mul_pos h3 hp).le (mul_pos h5 hf).le
  have : 0 < (1 + o3) * (1 + o5) * (r * d - p * f) := by nlinarith
  have := (mul_pos_iff_of_pos_left (mul_pos h3 h5)).mp this
  linarith

variable {x : Fin 7 → ℝ³}

/-- Lemma M, all three oblique components. -/
theorem lemM3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    oblX0 x 3 - 1 = s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) ∧
      oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 ∧ oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
  obtain ⟨m0, m1⟩ := lemM F hs ht hx3
  refine ⟨m0, m1, ?_⟩
  have H := T24.ResidueRows.facts_of_fac F hs ht hx3
  have h2 := congrFun H.hx3 2
  rw [H.hY0] at h2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
  obtain ⟨-, -, a32⟩ := TailK1aClose.yf_obl F 3
  obtain ⟨-, -, a42⟩ := TailK1aClose.yf_obl F 4
  obtain ⟨-, -, a52⟩ := TailK1aClose.yf_obl F 5
  simp only [TailK2Close.Yf] at a32 a42 a52
  rw [a32, a42, a52] at h2
  simpa using h2

/-- `σ6` in Carbon's form: `⟪N6, x0 - x6⟫ < 0 ⇒ (p + r)(1 - e) < (d + f)(1 - q)`. -/
theorem sig6_form (F : S0xFac 9 s0x_S24 x) (hC : T24.CbarIn x) (hσ : ⟪F.N 6, x 0 - x 6⟫ < 0) :
    (oblX0 x 3 + oblX6 x 3) * (1 - oblX2 x 5) < (oblX0 x 5 + oblX6 x 5) * (1 - oblX2 x 3) := by
  have T := T24.M4.type24OfFac F
  have hD : oblX0 x 3 * oblX6 x 5 - oblX6 x 3 * oblX0 x 5 < 0 :=
    d6_alg' (T.X0_pos (v := 3) (by decide)) (T.X6_pos (v := 5) (by decide)) (by linarith [hC.1])
      (by linarith [hC.2.2.1]) (T24.M4.eq3 F) (by linarith [T24.M4.eq5 F]) (T.lt025 (v := 3) (by decide))
      (T.lt236 (v := 5) (by decide))
  have e3 := T24.M4.fac_eval F 6 3
  have e5 := T24.M4.fac_eval F 6 5
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e3
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e5
  have h1 := F.neg 6 1 (by decide)
  rw [← F.hN] at hσ
  have key : (oblX0 x 3 * oblX6 x 5 - oblX6 x 3 * oblX0 x 5) * (F.f 6 (x 0) - F.f 6 (x 6)) =
      (-F.f 6 (x 1)) * ((oblX0 x 5 + oblX6 x 5) * (1 - oblX2 x 3) -
        (oblX0 x 3 + oblX6 x 3) * (1 - oblX2 x 5)) := by
    linear_combination (-(oblX0 x 5 + oblX6 x 5)) * e3 + (oblX0 x 3 + oblX6 x 3) * e5
  have hpos : 0 < (-F.f 6 (x 1)) * ((oblX0 x 5 + oblX6 x 5) * (1 - oblX2 x 3) -
      (oblX0 x 3 + oblX6 x 3) * (1 - oblX2 x 5)) := by
    rw [← key]; exact mul_pos_of_neg_of_neg hD hσ
  have := (mul_pos_iff_of_pos_left (neg_pos.2 h1)).mp hpos
  linarith

/-- Depths at the tie view `u = x0 - x2` in oblique coordinates (`h12 = h02`):
`⟪x v - x 1, u⟫ = B Y0 - A Y1` with `A = G11 + h01`, `B = G00 + h01`. -/
theorem z_tie (F : S0xFac 9 s0x_S24 x) (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫)
    (v : Fin 7) : ⟪x v - x 1, x 0 - x 2⟫ =
      (⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) * oblX0 x v -
        (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) * oblX2 x v := by
  have e : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have hs : ∀ y : ℝ³, ⟪y, (x 0 - x 1) - (x 2 - x 1)⟫ = ⟪y, x 0 - x 1⟫ - ⟪y, x 2 - x 1⟫ :=
    fun y => inner_sub_right _ _ _
  rw [T24.M4.inner_rep F v, e, hs, hs, hs]
  rw [real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1),
    real_inner_comm (x 2 - x 1) (x 6 - x 1), htie]
  ring

/-- `A = G11 + h01 > 0` and `B = G00 + h01 > 0` under `OB1`. -/
theorem tieAB_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    0 < ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ ∧
      0 < ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h21 := real_inner_self_pos.mpr (sub_ne_zero.mpr (hx.ne (show (2 : Fin 7) ≠ 1 by decide)))
  have h01 := real_inner_self_pos.mpr (sub_ne_zero.mpr (hx.ne (show (0 : Fin 7) ≠ 1 by decide)))
  exact ⟨by linarith [hO.1], by linarith [hO.1]⟩

/-- **Theorem 1 (Carbon A584): `Q* > 0` on the R16 tie slice.**  `CbarIn`, `OB1`, Lemma M, `q ≤ 1`, `a ≤ 1`,
`σ6 < 0`, the tie `h12 = h02`, `z3 < z6` and `z3 ≤ z5` at `x0 - x2`. -/
theorem qs_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hq : oblX2 x 3 ≤ 1) (ha : oblX0 x 4 ≤ 1) (hσ : ⟪F.N 6, x 0 - x 6⟫ < 0)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫)
    (hz36 : 0 < ⟪x 3 - x 6, x 2 - x 0⟫) (hz53 : 0 ≤ ⟪x 5 - x 3, x 0 - x 2⟫) : 0 < Qs x := by
  have T := T24.M4.type24OfFac F
  obtain ⟨m0, m1, m2⟩ := lemM3 F hs ht hx3
  have ht1 := t_lt_one F hs hx3 (n6_u4 F hC.2.1 ha hq hσ.le)
  obtain ⟨hA, hB⟩ := tieAB_pos F hO
  have z3 := z_tie F htie 3
  have z5 := z_tie F htie 5
  have z6 := z_tie F htie 6
  obtain ⟨-, -, -, -, -, -, -, -, -, o60, o62, -⟩ := Minimality.Cell2LC.obl_valsC F
  rw [o60, o62] at z6
  have e36 : ⟪x 3 - x 6, x 2 - x 0⟫ = -(⟪x 3 - x 1, x 0 - x 2⟫ - ⟪x 6 - x 1, x 0 - x 2⟫) := by
    rw [← inner_sub_left, ← inner_neg_right]; congr 1 <;> abel
  have e53 : ⟪x 5 - x 3, x 0 - x 2⟫ = ⟪x 5 - x 1, x 0 - x 2⟫ - ⟪x 3 - x 1, x 0 - x 2⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have hd := T.X0_pos (v := 5) (by decide)
  have hf := T.X6_pos (v := 5) (by decide)
  unfold Qs
  refine qs_core hs.le (T.X0_pos (v := 3) (by decide)).le hA hB ht1 hC.2.1.le (T24.M4.eq4 F)
    (T.lt046 (v := 5) (by decide)) m0 m1 m2 hq (by linarith) ?_ ?_ (sig6_form F hC hσ)
  · rw [e36, z3, z6] at hz36; linarith
  · rw [e53, z5, z3] at hz53; linarith

/-! ### Part 2A: rows `#0`, `#4` and `o1` of `AxmRows` -/

/-- `o3 · z2(u4) = hole1 + (1 - a) G00 + b h01 + c h02` (no tie needed), hence `z2(u4) > z1(u4)` when `a < 1`. -/
theorem z21_u4_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : T24.CbarIn x) (hR : LC126Red.HoleRows x)
    (ha : oblX0 x 4 < 1) : 0 < ⟪x 2 - x 1, x 4 - x 0⟫ := by
  have T := T24.M4.type24OfFac F
  have hb := T.X2_pos (v := 4) (by decide)
  have hc := T.X6_pos (v := 4) (by decide)
  have h1 := hR.2.1
  obtain ⟨y0, y1, y2⟩ := TailK1aClose.yf_obl F 4
  simp only [TailK2Close.Yf] at y0 y1 y2
  simp only [TailK2Close.Gm, CoverOB1.frameGram, Matrix.of_apply, TailK2Close.Yf, y0, y1, y2] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h1
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h00 := real_inner_self_pos.mpr (sub_ne_zero.mpr (hx.ne (show (0 : Fin 7) ≠ 1 by decide)))
  have e : ⟪x 2 - x 1, x 4 - x 0⟫ = ⟪x 4 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by
    rw [real_inner_comm, ← inner_sub_left]; congr 1; abel
  rw [e, T24.M4.inner_rep F 4]
  rw [real_inner_comm (x 2 - x 1) (x 6 - x 1)]
  have key : omega3 x * (oblX0 x 4 * ⟪x 0 - x 1, x 2 - x 1⟫ + oblX2 x 4 * ⟪x 2 - x 1, x 2 - x 1⟫ +
      oblX6 x 4 * ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) =
      ((oblX0 x 4 - 1) * ⟪x 0 - x 1, x 0 - x 1⟫ + oblX2 x 4 * omega3 x * ⟪x 2 - x 1, x 2 - x 1⟫ +
        ((1 - oblX0 x 4) * omega3 x - oblX2 x 4) * -⟪x 0 - x 1, x 2 - x 1⟫ -
        oblX6 x 4 * -⟪x 0 - x 1, x 6 - x 1⟫ - oblX6 x 4 * omega3 x * -⟪x 2 - x 1, x 6 - x 1⟫) +
      (1 - oblX0 x 4) * ⟪x 0 - x 1, x 0 - x 1⟫ + oblX2 x 4 * (-⟪x 0 - x 1, x 2 - x 1⟫) +
      oblX6 x 4 * (-⟪x 0 - x 1, x 6 - x 1⟫) := by ring
  have hpos : 0 < omega3 x * (oblX0 x 4 * ⟪x 0 - x 1, x 2 - x 1⟫ + oblX2 x 4 * ⟪x 2 - x 1, x 2 - x 1⟫ +
      oblX6 x 4 * ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) := by
    rw [key]
    nlinarith [mul_pos (sub_pos.2 ha) h00, mul_nonneg hb.le (neg_nonneg.2 hO.1),
      mul_nonneg hc.le (neg_nonneg.2 hO.2.1)]
  have := (mul_pos_iff_of_pos_left hC.1).mp hpos
  linarith

/-- `z0(u4) ≤ z1(u4)`: `⟪x0 - x1, x4 - x0⟫ = (a - 1) G00 - b h01 - c h02 ≤ 0`. -/
theorem z10_u4_nonpos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (ha : oblX0 x 4 ≤ 1) :
    ⟪x 0 - x 1, x 4 - x 0⟫ ≤ 0 := by
  have T := T24.M4.type24OfFac F
  have hb := T.X2_pos (v := 4) (by decide)
  have hc := T.X6_pos (v := 4) (by decide)
  have e : ⟪x 0 - x 1, x 4 - x 0⟫ = ⟪x 4 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 0 - x 1⟫ := by
    rw [real_inner_comm, ← inner_sub_left]; congr 1; abel
  rw [e, T24.M4.inner_rep F 4, real_inner_comm (x 0 - x 1) (x 2 - x 1),
    real_inner_comm (x 0 - x 1) (x 6 - x 1)]
  have h00 : 0 ≤ ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_nonneg
  nlinarith [mul_nonneg (sub_nonneg.2 ha) h00, mul_nonneg hb.le (neg_nonneg.2 hO.1),
    mul_nonneg hc.le (neg_nonneg.2 hO.2.1)]

/-- Quad depth identity (Lemma M): `z3 - z5 = s (z4 - z5) + (s + t - 1)(z5 - z0)` at any view. -/
theorem quad_depth_u {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (u : ℝ³) :
    ⟪x 3 - x 5, u⟫ = s * ⟪x 4 - x 5, u⟫ + (s + t - 1) * ⟪x 5 - x 0, u⟫ := by
  have e : x 3 - x 5 = s • (x 4 - x 5) + (s + t - 1) • (x 5 - x 0) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hx3]; module
  rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left]

/-- The three `Ax.m` depth rows left open on the slice: `#1` `z2 < z5`, `#2` `z5 < z6`, `#3` `z5 < z4` at `u4`. -/
def AxmRows3 (x : Fin 7 → ℝ³) : Prop :=
  0 < ⟪x 5 - x 2, x 4 - x 0⟫ ∧ 0 < ⟪x 6 - x 5, x 4 - x 0⟫ ∧ 0 < ⟪x 4 - x 5, x 4 - x 0⟫

/-- `AxmRows3` + `Q* > 0` + `a + b ≥ 1` (`BoxL1a`) ⇒ `AxmRows`. -/
theorem axmRows_of_three (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : LC126Red.HoleRows x) (ha : oblX0 x 4 < 1) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4) (hQ : 0 < Qs x)
    (h3 : AxmRows3 x) : AxmRows x := by
  obtain ⟨z25, z56, z54⟩ := h3
  have H := T24.ResidueRows.facts_of_fac F hs ht hx3
  have hst := H.hst
  have z21 := z21_u4_pos F hO hC hR ha
  have z10 := z10_u4_nonpos F hO ha.le
  have z15 : 0 < ⟪x 5 - x 1, x 4 - x 0⟫ := by
    have : ⟪x 5 - x 1, x 4 - x 0⟫ = ⟪x 5 - x 2, x 4 - x 0⟫ + ⟪x 2 - x 1, x 4 - x 0⟫ := by
      rw [← inner_add_left]; congr 1; abel
    linarith
  have z50 : 0 < ⟪x 5 - x 0, x 4 - x 0⟫ := by
    have : ⟪x 5 - x 0, x 4 - x 0⟫ = ⟪x 5 - x 1, x 4 - x 0⟫ - ⟪x 0 - x 1, x 4 - x 0⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    linarith
  refine ⟨o1_of_Qs hQ hab, z15, z25, z56, z54, ?_⟩
  rw [quad_depth_u hx3]
  nlinarith [mul_pos hs z54, mul_pos hst z50]

/-! ### The slice theorem with `hQ` discharged -/

/-- **`sig6neg_rupert''`**: `AxM.sig6neg_rupert` without `hQ` (proved: `qs_pos`), with the tie `h12 = h02`
(`htie`, replacing `h12 ≤ h02`), `a + b ≥ 1` (`hab`, `BoxL1a`) and `hsplit` reduced to `LC016Rows ∨ AxmRows3`. -/
theorem sig6neg_rupert'' (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : LC126Red.HoleRows x) (hq : TailK2Close.Yf x 3 1 ≤ 1) (hr : TailK2Close.Yf x 3 2 < 1)
    (hpr : 1 ≤ TailK2Close.Yf x 3 0 + TailK2Close.Yf x 3 2)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR16 : LC126Red.R16 ⟪F.N 2, FootView126.V126 x⟫ ⟪F.N 3, FootView126.V126 x⟫
      ⟪F.N 4, FootView126.V126 x⟫ ⟪F.N 6, FootView126.V126 x⟫ ⟪F.N 8, FootView126.V126 x⟫
      (FootView126.h126 x 5))
    (hσ : ⟪F.N 6, x 0 - x 6⟫ < 0) (ha : oblX0 x 4 < 1) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4)
    (h2 : Cell2LC.Uu x < omega5 x * Cell2LC.Vv x) (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x)
    (hsplit : LC016Rows F ∨ AxmRows3 x) :
    Gen.LexAny F ∨ Gen.SplitAny F ∨ LCTriAny F := by
  by_cases hz : ⟪x 5 - x 2, x 0 - x 2⟫ < 0 ∨ ⟪x 5 - x 3, x 0 - x 2⟫ < 0
  · exact Or.inl (R16Gap.r16_lexAny_tie F hs ht hx3 hO hC hR hq hr hpr htie.le hz hR16)
  · push Not at hz
    have hz36 := R16Gap.l3a1_pos F hs ht hx3 hO hC hR hq hr hpr
    have hq' : oblX2 x 3 ≤ 1 := by
      obtain ⟨-, a31, -⟩ := TailK1aClose.yf_obl F 3
      simp only [TailK2Close.Yf] at a31 hq; rwa [a31] at hq
    have hQ := qs_pos F hs ht hx3 hO hC hq' ha.le hσ htie hz36 hz.2
    refine AxM.sig6neg_rupert F hs ht hx3 hO hC hR hq hr hpr htie.le hR16 hσ ha h2 h7 hQ ?_
    rcases hsplit with hL | h3
    · exact Or.inl hL
    · exact Or.inr (axmRows_of_three F hs ht hx3 hO hC hR ha hab hQ h3)

end Minimality.A584
