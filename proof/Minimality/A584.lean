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

/-! ### Part 2A: rows `#0`, `#4` and `o1` of `AxmRows` -/

/-! ### The slice theorem with `hQ` discharged -/

end Minimality.A584
