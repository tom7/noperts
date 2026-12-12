module

public import Minimality.OffBandT2Res4
public import Minimality.OffBandT2G0
public import Minimality.OffBandT2Assemble

@[expose] public section

/-!
# s619: cell C1 of the 9-row T2 certificate (closed form, s618)

On the tie `tie = det(x4-x3, x6-x3, x2-x5) = 0` (`= -sigma542`) the four rows `D1, Lab, P4, N5`
combine to the rank-one form `hd5 * L * <e0, x3 - x4>_G`, with `L = c X` (`gam > 0`, label L8)
or `L = lsel5 = F1c gam + c bep X` (`gam ≤ 0`, label L5).  Its Gram coefficients are
`(hd5 L (p-a), 0, 0, hd5 L (q-b), hd5 L (r-c), 0)`, so `ObDualOK` needs only `p < a`,
`q ≥ b`, `r ≥ c` and `hd5 L > 0`.

* `vec_id` : `hd5 (x3-x4) + T1 (x6-x3) + B4 (x5-x2) = tie (x3-x2)` (no hypotheses).
* `mOf_C1` : on the tie, `mOf (t2S9 x) (t2R9 x) (lamC1 x) = hd5 L cfG(e0, x3-x4)`.
* `certOK9_C1` : sign facts + `p < a` + `0 < L` + tie give `CertOK9 x (lamC1 x)`.
* `certOK9_C1_Y` : the same from `Facts` (frame `Y`), `sigB = 0`, `tauB ≥ 0`; only `p < a`
  and `0 < L` remain as hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandT2C1

open Minimality Minimality.OffBandT2Cert Minimality.OffBandT2Res4 Minimality.OffBandT2G0
  Minimality.OffBandT2Assemble Minimality.T24.ResidueRows Minimality.OffBandT2Rows

/-! ## (1) Definitions -/

/-- `hd5 = det(x3-x2, x6-x2, x5-x2)`. -/
def hd5 (x : Sh) : ℝ := x.d * (x.q + x.r - 1) - x.p * (x.e + x.f - 1)

/-- `B4 = det(x3-x2, x6-x2, x4-x2)`. -/
def B4 (x : Sh) : ℝ := x.a * (x.q + x.r - 1) - x.p * (x.b + x.c - 1)

/-- `T1 = det(x4-x3, x2-x3, x5-x2)` (`= (s+t-1) a2`). -/
def T1 (x : Sh) : ℝ :=
  (x.a - x.p) * ((1 - x.q) * x.f + x.r * (x.e - 1)) -
    (x.b - x.q) * (-x.p * x.f + x.r * x.d) + (x.c - x.r) * (-x.p * (x.e - 1) - (1 - x.q) * x.d)

/-- The tie `det(x4-x3, x6-x3, x2-x5)` (`= -sigma542`). -/
def tie (x : Sh) : ℝ :=
  (x.a - x.p) * (-x.q * (-x.f) - (1 - x.r) * (1 - x.e)) -
    (x.b - x.q) * (-x.p * (-x.f) - (1 - x.r) * (-x.d)) +
      (x.c - x.r) * (-x.p * (1 - x.e) - (-x.q) * (-x.d))

/-- `F1c = c(e-1) - b f`. -/
def F1c (x : Sh) : ℝ := x.c * (x.e - 1) - x.b * x.f

/-- `X = (e-1)(a+c-1) - b(d+f)`. -/
def Xs (x : Sh) : ℝ := (x.e - 1) * (x.a + x.c - 1) - x.b * (x.d + x.f)

/-- The C1 selector on `gam ≤ 0`. -/
def lsel5 (x : Sh) : ℝ := F1c x * gam x + x.c * bepG x * Xs x

/-- The scalar `L` of the rank-one combination. -/
noncomputable def Lc1 (x : Sh) : ℝ := if gam x ≤ 0 then lsel5 x else x.c * Xs x

/-- C1 multipliers on `gam ≤ 0` (indices `A0 D1 D4 M4 L2 L5 L8 P4 N5`). -/
def lamC1N (x : Sh) : Fin 9 → ℝ :=
  ![0, x.b * x.f * bepG x * T1 x, 0, 0, 0, x.b * F1c x * hd5 x, 0, x.b * bepG x * x.c * hd5 x,
    x.b * x.f * bepG x * B4 x]

/-- C1 multipliers on `gam > 0`. -/
def lamC1P (x : Sh) : Fin 9 → ℝ :=
  ![0, x.f * x.b * T1 x, 0, 0, 0, 0, F1c x * hd5 x, x.b * x.c * hd5 x, x.f * x.b * B4 x]

/-- The C1 certificate. -/
noncomputable def lamC1 (x : Sh) : Fin 9 → ℝ := if gam x ≤ 0 then lamC1N x else lamC1P x

/-! ## (2) The vector identity -/

/-- `hd5 (x3-x4) + T1 (x6-x3) + B4 (x5-x2) = tie (x3-x2)`, componentwise. -/
theorem vec_id (x : Sh) :
    hd5 x * (x.p - x.a) + T1 x * (0 - x.p) + B4 x * (x.d - 0) = tie x * (x.p - 0) ∧
    hd5 x * (x.q - x.b) + T1 x * (0 - x.q) + B4 x * (x.e - 1) = tie x * (x.q - 1) ∧
    hd5 x * (x.r - x.c) + T1 x * (1 - x.r) + B4 x * (x.f - 0) = tie x * (x.r - 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [hd5, T1, B4, tie] <;> ring

/-! ## (3) The Gram coefficients on the tie -/

set_option hygiene false in
macro "mexp" : tactic => `(tactic| (
  simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  simp only [mOf, Fin.sum_univ_succ, Fin.sum_univ_zero, t2S9, t2R9, lamC1N, lamC1P, cfG,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
    Matrix.head_cons, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  simp only [hd5, T1, B4, tie, F1c, Xs, lsel5, bepG, gam] at htie ⊢))

set_option maxRecDepth 20000

theorem mOf_C1N (x : Sh) (htie : tie x = 0) :
    mOf (t2S9 x) (t2R9 x) (lamC1N x) =
      fun k => hd5 x * lsel5 x * cfG ![1, 0, 0] ![x.p - x.a, x.q - x.b, x.r - x.c] k := by
  funext k
  fin_cases k
  · mexp
    linear_combination (x.b * x.f * (x.r * (x.e - 1) - x.f * (x.q - 1)) * ((1 - x.a) * x.p)) * htie
  · mexp
    linear_combination (x.b * x.f * (x.r * (x.e - 1) - x.f * (x.q - 1)) * (-x.b * (x.q - 1))) * htie
  · mexp
    linear_combination (x.b * x.f * (x.r * (x.e - 1) - x.f * (x.q - 1)) * (-x.c * x.r)) * htie
  · mexp
    linear_combination (x.b * x.f * (x.r * (x.e - 1) - x.f * (x.q - 1)) * ((1 - x.a) * (x.q - 1) - x.b * x.p)) * htie
  · mexp
    linear_combination (x.b * x.f * (x.r * (x.e - 1) - x.f * (x.q - 1)) * ((1 - x.a) * x.r - x.c * x.p)) * htie
  · mexp
    linear_combination (x.b * x.f * (x.r * (x.e - 1) - x.f * (x.q - 1)) * (-x.b * x.r - x.c * (x.q - 1))) * htie

theorem mOf_C1P (x : Sh) (htie : tie x = 0) :
    mOf (t2S9 x) (t2R9 x) (lamC1P x) =
      fun k => hd5 x * (x.c * Xs x) * cfG ![1, 0, 0] ![x.p - x.a, x.q - x.b, x.r - x.c] k := by
  funext k
  fin_cases k
  · mexp
    linear_combination (x.f * x.b * ((1 - x.a) * x.p)) * htie
  · mexp
    linear_combination (x.f * x.b * (-x.b * (x.q - 1))) * htie
  · mexp
    linear_combination (x.f * x.b * (-x.c * x.r)) * htie
  · mexp
    linear_combination (x.f * x.b * ((1 - x.a) * (x.q - 1) - x.b * x.p)) * htie
  · mexp
    linear_combination (x.f * x.b * ((1 - x.a) * x.r - x.c * x.p)) * htie
  · mexp
    linear_combination (x.f * x.b * (-x.b * x.r - x.c * (x.q - 1))) * htie

theorem mOf_C1 (x : Sh) (htie : tie x = 0) :
    mOf (t2S9 x) (t2R9 x) (lamC1 x) =
      fun k => hd5 x * Lc1 x * cfG ![1, 0, 0] ![x.p - x.a, x.q - x.b, x.r - x.c] k := by
  by_cases hg : gam x ≤ 0
  · simp only [lamC1, Lc1, hg, ↓reduceIte]; exact mOf_C1N x htie
  · simp only [lamC1, Lc1, hg, ↓reduceIte]; exact mOf_C1P x htie

/-! ## (4) The certificate -/

theorem cfG_e0 (u : Fin 3 → ℝ) : cfG ![1, 0, 0] u = ![u 0, 0, 0, u 1, u 2, 0] := by
  funext k; fin_cases k <;> simp [cfG]

/-- **Cell C1**: `CertOK9` from the sign facts, `p < a`, `0 < L` and the tie. -/
theorem certOK9_C1 (x : Sh) (hx : T2F x) (hc : 0 < x.c) (hf : 0 < x.f) (hpa : x.p < x.a)
    (hhd5 : 0 < hd5 x) (hB4 : 0 < B4 x) (hT1 : 0 < T1 x) (hF1 : 0 < F1c x) (hL : 0 < Lc1 x)
    (htie : tie x = 0) : CertOK9 x (lamC1 x) := by
  have hb := hx.hb
  have hK : 0 < hd5 x * Lc1 x := mul_pos hhd5 hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hg : gam x ≤ 0
    · have hbe := bep_pos x hx hg
      simp only [lamC1, hg, ↓reduceIte]
      fin_cases i <;> simp [lamC1N] <;> positivity
    · simp only [lamC1, hg, ↓reduceIte]
      fin_cases i <;> simp [lamC1P] <;> positivity
  · intro hg; simp [lamC1, hg, lamC1N]
  · intro hg; simp [lamC1, not_le.2 hg, lamC1P]
  · have h1 : hd5 x * Lc1 x * (x.p - x.a) < 0 := mul_neg_of_pos_of_neg hK (by linarith)
    have h2 : 0 ≤ hd5 x * Lc1 x * (x.q - x.b) := mul_nonneg hK.le (by linarith [hx.hbq])
    have h3 : 0 ≤ hd5 x * Lc1 x * (x.r - x.c) := mul_nonneg hK.le (by linarith [hx.hcr])
    rw [mOf_C1 x htie, cfG_e0]
    refine ⟨?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero] <;>
      linarith

/-- On `gam > 0` the scalar is `c X`. -/
theorem lc1_pos_of_gt (x : Sh) (hg : 0 < gam x) (hc : 0 < x.c) (hX : 0 < Xs x) : 0 < Lc1 x := by
  simp only [Lc1, not_le.2 hg, ↓reduceIte]; positivity

/-- On `gam ≤ 0` the scalar is the selector `lsel5`. -/
theorem lc1_pos_of_le (x : Sh) (hg : gam x ≤ 0) (hs : 0 < lsel5 x) : 0 < Lc1 x := by
  simp only [Lc1, hg, ↓reduceIte]; exact hs

/-! ## (5) Frame form: all sign facts from `Facts` -/

/-- `hd5, B4, T1 > 0`, `tie = -sigB`, `c, f > 0` from `Facts`. -/
theorem c1_facts {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    0 < hd5 (shY Y) ∧ 0 < B4 (shY Y) ∧ 0 < T1 (shY Y) ∧
      tie (shY Y) = -OffBandT2Wire.sigB Y s t := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have ed5 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det = hd5 (shY Y) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6, hd5, shY]
    simp; ring
  have ed4 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det = B4 (shY Y) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6, B4, shY]
    simp; ring
  have ea2 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det =
      Y 4 2 * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 4 0 + Y 4 1 - 1) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2]
    simp; ring
  have eT1 : T1 (shY Y) = (s + t - 1) * (Y 4 2 * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * (Y 4 0 + Y 4 1 - 1)) := by
    simp only [T1, shY]; rw [e30, e31, e32]; ring
  have a2 := H.a2
  rw [ea2] at a2
  refine ⟨ed5 ▸ H.d5, ed4 ▸ H.d4, ?_, ?_⟩
  · rw [eT1]; exact mul_pos H.hst a2
  · simp only [tie, shY, OffBandT2Wire.sigB]; rw [e30, e31, e32]; ring

/-- **Cell C1, frame form**: on T2 (`Facts`, `s > 1`, `q > 1`, `a + c > 1`, tail `g < 0`,
`sigma = 0`, `tau ≥ 0`), `p < a` and `0 < L` give the 9-row certificate. -/
theorem certOK9_C1_Y {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s)
    (hq1 : 1 < Y 3 1) (hA4 : 1 < Y 4 0 + Y 4 2)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hσ : OffBandT2Wire.sigB Y s t = 0) (hτ : 0 ≤ OffBandT2Wire.tauB Y s t)
    (hpa : Y 3 0 < Y 4 0) (hL : 0 < Lc1 (shY Y)) : CertOK9 (shY Y) (lamC1 (shY Y)) := by
  have hx := t2f_of_facts H hs1 hq1 hA4 hg
  obtain ⟨hhd5, hB4, hT1, htie⟩ := c1_facts H
  have hF1 : 0 < F1c (shY Y) := (f12_Y H hs1 hσ hτ hA4).2.1
  exact certOK9_C1 _ hx H.p42 H.p52 hpa hhd5 hB4 hT1 hF1 hL (by rw [htie, hσ, neg_zero])

/-! ## (6) The owed fact `X > 0` on `gam > 0`: true for `t ≤ 1`, false in general

Identity (no hypotheses): `d gam = a f (t-1) E - (c d s + f (t-1)) X + f (t-1) Y'` with
`E = d+e+f-1`, `Y' = (c-1)(d+e-1) - f(a+b)` (so `sigma = (s-1) X + t Y'`, `E = a2 - Y'`).  On
`X = 0` the tie forces `Y' = 0`, hence `d gam = a f (t-1) a2`: `gam > 0` needs `t > 1`.  The exact
T2-locus shape (sampled: gam > 0 forces t > 1 on all 3999 gam > 0 census shapes) `a = 93/100, b = 39153/92800, c = 1393/928, d = 116/125, e = 1421/1000, f = 1/2,
s = 773/200, t = 2423/1000` has `X = Y' = 0`, `gam > 0` (s619 report). -/

theorem gam_X_id (a b c d e f s t : ℝ) :
    d * (b * (d * (s * c + t * f) - f * (1 + s * (a - 1) + t * (d - 1))) +
      (a + c - 1) * ((s * c + t * f) * (1 - e) - f * (1 - (s * b + t * e)))) =
    a * f * (t - 1) * (d + e + f - 1) -
      (c * d * s + f * (t - 1)) * ((e - 1) * (a + c - 1) - b * (d + f)) +
      f * (t - 1) * ((c - 1) * (d + e - 1) - f * (a + b)) := by ring

end Minimality.OffBandT2C1
