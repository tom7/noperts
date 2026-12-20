module

public import Minimality.U36c

@[expose] public section

/-!
# a600t: `S22 > 0` from `d ≤ 1` (Carbon A600); `S22Pos` replaced by `d ≤ 1`
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.H24K.SAT
  Minimality.T24.Kenobi Minimality.Split

namespace Minimality.U36d

variable {x : Fin 7 → ℝ³}

theorem one_sub_p_pos {p a d s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ha : a < 1) (hd : d ≤ 1)
    (M1 : p - 1 = s * (a - 1) + t * (d - 1)) : 0 < 1 - p := by
  nlinarith [mul_pos hs (sub_pos.2 ha), mul_nonneg ht.le (sub_nonneg.2 hd)]

/-- Carbon A600 Lemma 1, first half: `o4 * D4 ≤ N4`. -/
theorem lem1a {p q r a b c d e f s t o4 : ℝ} (hs : 0 < s) (ht : 0 < t) (hb : 0 < b) (hq0 : 0 < q)
    (ha : a < 1) (hab : 1 ≤ a + b) (hd : d ≤ 1) (hqe : q < e) (hdp : p < d)
    (M1 : p - 1 = s * (a - 1) + t * (d - 1)) (M2 : q = s * b + t * e)
    (M3 : r = s * c + t * f) (ho4 : b * o4 = a + c - 1)
    (h1 : q * (d + f - 1) < e * (p + r - 1)) :
    0 < e * (1 - p) - q * (1 - d) ∧
    o4 * (e * (1 - p) - q * (1 - d)) ≤
      (p + r - 1) * (d + e - 1) - (p + q - 1) * (d + f - 1) := by
  have hp1 := one_sub_p_pos hs ht ha hd M1
  have hD4 : 0 < e * (1 - p) - q * (1 - d) := by
    nlinarith [mul_pos (sub_pos.2 hqe) hp1, mul_pos hq0 (sub_pos.2 hdp)]
  refine ⟨hD4, ?_⟩
  have key : s * (b * ((p + r - 1) * (d + e - 1) - (p + q - 1) * (d + f - 1)) -
      (a + c - 1) * (e * (1 - p) - q * (1 - d))) =
      (e * (p + r - 1) - q * (d + f - 1)) * (s * (a + b - 1)) := by
    have hp' : p = 1 + s * (a - 1) + t * (d - 1) := by linarith
    subst hp' M2 M3
    ring
  have hnn : 0 ≤ s * (b * ((p + r - 1) * (d + e - 1) - (p + q - 1) * (d + f - 1)) -
      (a + c - 1) * (e * (1 - p) - q * (1 - d))) := by
    rw [key]; exact mul_nonneg (by linarith) (mul_nonneg hs.le (by linarith))
  have h4 := (mul_nonneg_iff_of_pos_left hs).1 hnn
  have : b * (o4 * (e * (1 - p) - q * (1 - d))) = (a + c - 1) * (e * (1 - p) - q * (1 - d)) := by
    rw [← ho4]; ring
  have h5 : b * (o4 * (e * (1 - p) - q * (1 - d))) ≤
      b * ((p + r - 1) * (d + e - 1) - (p + q - 1) * (d + f - 1)) := by linarith
  exact le_of_mul_le_mul_left h5 hb

/-- Carbon A600 Lemma 1. -/
theorem lem1 {p q r a b c d e f s t o4 : ℝ} (hs : 0 < s) (ht : 0 < t) (hb : 0 < b) (hq0 : 0 < q)
    (ha : a < 1) (hab : 1 ≤ a + b) (hd : d ≤ 1) (hqe : q < e) (hdp : p < d)
    (hfd : p + r - d ≤ f) (hpr : 1 ≤ p + r) (hde : 0 < d + e - 1)
    (M1 : p - 1 = s * (a - 1) + t * (d - 1)) (M2 : q = s * b + t * e)
    (M3 : r = s * c + t * f) (ho4 : b * o4 = a + c - 1)
    (h1 : q * (d + f - 1) < e * (p + r - 1)) : o4 * (1 - p) ≤ p + r - 1 := by
  have hp1 := one_sub_p_pos hs ht ha hd M1
  obtain ⟨hD4, h4'⟩ := lem1a hs ht hb hq0 ha hab hd hqe hdp M1 M2 M3 ho4 h1
  have hC : 0 < p + q - 1 := by
    nlinarith [mul_nonneg hs.le (sub_nonneg.2 hab), mul_pos ht hde]
  have h5 : (p + r - 1) * (e * (1 - p) - q * (1 - d)) -
      (1 - p) * ((p + r - 1) * (d + e - 1) - (p + q - 1) * (d + f - 1)) =
      (p + q - 1) * ((1 - p) * (d + f - 1) - (p + r - 1) * (1 - d)) := by ring
  have h6 : 0 ≤ (1 - p) * (d + f - 1) - (p + r - 1) * (1 - d) := by
    nlinarith [mul_nonneg hp1.le (show 0 ≤ (d + f - 1) - (p + r - 1) by linarith),
      mul_nonneg (show 0 ≤ p + r - 1 by linarith) (sub_nonneg.2 hdp.le)]
  have h7 : (1 - p) * ((p + r - 1) * (d + e - 1) - (p + q - 1) * (d + f - 1)) ≤
      (p + r - 1) * (e * (1 - p) - q * (1 - d)) := by nlinarith [mul_nonneg hC.le h6]
  have h8 : o4 * (1 - p) * (e * (1 - p) - q * (1 - d)) ≤
      (p + r - 1) * (e * (1 - p) - q * (1 - d)) := by
    nlinarith [mul_le_mul_of_nonneg_left h4' hp1.le]
  exact le_of_mul_le_mul_right h8 hD4

theorem fin_aux {p X o S : ℝ} (hp : 0 < p) (hX : 0 ≤ X) (hS : 0 < S) (h13 : S < X * o)
    (h14 : p * o ≤ S) : p < X := by
  have c1 := mul_lt_mul_of_pos_left h13 hp
  have c2 := mul_le_mul_of_nonneg_left h14 hX
  have : (p - X) * S < 0 := by nlinarith
  by_contra h
  rw [not_lt] at h
  nlinarith [mul_nonneg (sub_nonneg.2 h) hS.le]

set_option maxHeartbeats 1000000 in
/-- Carbon A600 Lemma 2: `f < p + r - d` when `d > p`. -/
theorem lem2 {p q r a b c d e f s t o3 o4 o5 : ℝ} (hs : 0 < s) (ht : 0 < t) (hb : 0 < b)
    (hp : 0 < p) (hq0 : 0 < q) (hf : 0 < f) (ho3 : 0 < o3) (ho4 : 0 < o4) (ho5 : 0 < o5)
    (ha : a < 1) (hab : 1 ≤ a + b) (hd : d ≤ 1) (hq1 : q ≤ 1) (hr1 : r < 1) (hqe : q < e)
    (hdp : p < d) (hpr : 1 ≤ p + r)
    (M1 : p - 1 = s * (a - 1) + t * (d - 1)) (M2 : q = s * b + t * e)
    (M3 : r = s * c + t * f) (e3 : p * o3 = q + r - 1) (e4 : b * o4 = a + c - 1)
    (e5 : f * o5 = d + e - 1) (hΔ : 0 ≤ o3 * o4 * o5 - o3 - o4 - o5 - 2)
    (h236 : e + f - 1 < d * o3) (h1 : q * (d + f - 1) < e * (p + r - 1)) :
    f < p + r - d := by
  by_contra hn
  rw [not_lt] at hn
  have hp1 := one_sub_p_pos hs ht ha hd M1
  have hde : 0 < d + e - 1 := by rw [← e5]; positivity
  have L1 := lem1 hs ht hb hq0 ha hab hd hqe hdp hn hpr hde M1 M2 M3 e4 h1
  have hX : 0 < p + r - 1 := by linarith only [L1, mul_pos ho4 hp1]
  have h8 : (p + r - 1) * (o5 + 1) < o3 + 1 := by
    have a1 : f * (o5 + 1) = d + e + f - 1 := by linear_combination e5
    have a2 := mul_le_of_le_one_left (by positivity : 0 ≤ o3 + 1) hd
    have a3 : (p + r - 1) * (o5 + 1) ≤ f * (o5 + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith only [a1, a2, a3, h236]
  have h9 : 1 < o3 * o4 := omega_prod_gt_one ho3 ho4 ho5 hΔ
  have h10 : (o3 + 1) * (o4 + 1) ≤ (o3 * o4 - 1) * (o5 + 1) := by linarith only [hΔ]
  have A1 := mul_le_mul_of_nonneg_left h10 hX.le
  have A2 := mul_lt_mul_of_pos_left h8 (sub_pos.2 h9)
  have A3 : (o3 + 1) * ((p + r - 1) * (o4 + 1)) < (o3 + 1) * (o3 * o4 - 1) := by linarith only [A1, A2]
  have h11 := lt_of_mul_lt_mul_left A3 (by linarith)
  have h12 : 0 < o3 - (p + r - 1) := by
    by_contra h
    rw [not_lt] at h
    linarith only [h11, hX, mul_nonneg ho4.le (neg_nonneg.2 h)]
  have h13 : (1 - p) * (p + r) < (p + r - 1) * (o3 - (p + r - 1)) := by
    have b1 : p + r < o4 * (o3 - (p + r - 1)) := by linarith only [h11]
    have b2 := mul_lt_mul_of_pos_left b1 hp1
    have b3 := mul_le_mul_of_nonneg_right L1 h12.le
    have b4 : (1 - p) * (o4 * (o3 - (p + r - 1))) = o4 * (1 - p) * (o3 - (p + r - 1)) := by ring
    linarith only [b2, b3, b4]
  have h14 : p * (o3 - (p + r - 1)) ≤ (1 - p) * (p + r) := by
    have z : p * (o3 - (p + r - 1)) = (q + r - 1) - p * (p + r - 1) := by linear_combination e3
    have z2 : (1 - p) * (p + r) = r - p * (p + r - 1) := by ring
    linarith only [z, z2, hq1]
  have h17 := fin_aux hp hX.le (mul_pos hp1 (by linarith)) h13 h14
  linarith


/-- `o3 o4 o5` step: `o5 < o3` and `Δ24 ≥ 0` give `(o3 - 1) o4 > 2`. -/
theorem step2_o {o3 o4 o5 : ℝ} (h3 : 0 < o3) (h4 : 0 < o4) (h5 : 0 < o5)
    (hΔ : 0 ≤ o3 * o4 * o5 - o3 - o4 - o5 - 2) (h53 : o5 < o3) : 2 < (o3 - 1) * o4 := by
  have h9 : 1 < o3 * o4 := omega_prod_gt_one h3 h4 h5 hΔ
  have h10 : (o3 + 1) * (o4 + 1) ≤ (o3 * o4 - 1) * (o5 + 1) := by nlinarith [hΔ]
  have h11 : (o3 * o4 - 1) * (o5 + 1) < (o3 * o4 - 1) * (o3 + 1) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have h12 : (o3 + 1) * (o4 + 1) < (o3 + 1) * (o3 * o4 - 1) := by nlinarith
  have := lt_of_mul_lt_mul_left h12 (by linarith)
  nlinarith

/-- Abstract form of step 2: `o3 = A/p`, `o5 = B/f`, `o4 = N4/D4`. -/
theorem step2_abs {p f A B D4 N4 : ℝ} (hp : 0 < p) (hf : 0 < f) (hA : 0 < A) (hB : 0 < B)
    (hD : 0 < D4) (hN : 0 < N4) (hpB : p * B < f * A)
    (hDel : (f * A + p * B + 2 * p * f) * D4 ≤ (A * B - p * f) * N4) :
    2 * p * D4 < (A - p) * N4 := by
  have h53 : B / f < A / p := by rw [div_lt_div_iff₀ hf hp]; linarith
  have hΔ : 0 ≤ (A / p) * (N4 / D4) * (B / f) - A / p - N4 / D4 - B / f - 2 := by
    have e1 : ((A / p) * (N4 / D4) * (B / f) - A / p - N4 / D4 - B / f - 2) * (p * f * D4) =
        N4 * (A * B - p * f) - D4 * (f * A + p * B + 2 * p * f) := by
      field_simp; ring
    have h0 : 0 ≤ ((A / p) * (N4 / D4) * (B / f) - A / p - N4 / D4 - B / f - 2) * (p * f * D4) := by
      rw [e1]; linarith
    exact nonneg_of_mul_nonneg_left h0 (by positivity)
  have h := step2_o (div_pos hA hp) (div_pos hN hD) (div_pos hB hf) hΔ h53
  have e2 : (A / p - 1) * (N4 / D4) = (A - p) * N4 / (p * D4) := by field_simp
  rw [e2, lt_div_iff₀ (by positivity)] at h
  linarith

/-- Polynomial form of step 2 (A604): `N4 > 0` and `(A - p) N4 > 2 p D4` when `f A > p e`. -/
theorem step2_poly {p q r d e f : ℝ} (hp : 0 < p) (hf : 0 < f) (hu : p < d) (hd : d ≤ 1)
    (hqe : q < e) (hpq : 1 < p + q) (hqr : 1 < q + r)
    (hAB : p * f < (q + r - 1) * (d + e - 1))
    (hr0 : 0 < r) (hq0 : 0 < q)
    (hsub : p * e < f * (q + r - 1))
    (hDel : (f * (q + r - 1) + p * (d + e - 1) + 2 * p * f) * (e * (1 - p) - q * (1 - d)) ≤
      ((q + r - 1) * (d + e - 1) - p * f) *
        ((p + r - 1) * (d + e - 1) - (p + q - 1) * (d + f - 1))) :
    0 < (p + r - 1) * (d + e - 1) - (p + q - 1) * (d + f - 1) ∧
    2 * p * (e * (1 - p) - q * (1 - d)) <
      ((q + r - 1) - p) * ((p + r - 1) * (d + e - 1) - (p + q - 1) * (d + f - 1)) := by
  have hAp : 0 < q + r - 1 := by linarith
  have hBp : 0 < d + e - 1 := by
    by_contra h; rw [not_lt] at h
    nlinarith [mul_nonneg hr0.le (neg_nonneg.2 h), mul_pos hf (show 0 < p + q - 1 by linarith)]
  have hD : 0 < e * (1 - p) - q * (1 - d) := by
    have : 0 < 1 - p := by linarith
    nlinarith [mul_pos (sub_pos.2 hqe) this, mul_pos hq0 (sub_pos.2 hu)]
  have hL : 0 < f * (q + r - 1) + p * (d + e - 1) + 2 * p * f := by positivity
  have hN : 0 < (p + r - 1) * (d + e - 1) - (p + q - 1) * (d + f - 1) := by
    have h1 := lt_of_lt_of_le (mul_pos hL hD) hDel
    by_contra h; rw [not_lt] at h
    nlinarith [mul_nonneg (sub_pos.2 hAB).le (neg_nonneg.2 h)]
  have hpB : p * (d + e - 1) < f * (q + r - 1) := by nlinarith
  exact ⟨hN, step2_abs hp hf hAp hBp hD hN hpB hDel⟩

set_option maxHeartbeats 1000000 in
/-- Step 5 of A604, given the `key` inequality. -/
theorem b2_fin {p q r d e f : ℝ} (hp : 0 < p) (hf : 0 < f) (hu : p < d)
    (hqe : q < e) (hr : r < 1) (hpq : 1 < p + q) (hqr : 1 < q + r)
    (hfr : f < r) (hsub : p * e < f * (q + r - 1))
    (hAp : p < q + r - 1)
    (key : p * (p + q) * (d - p) < (q + r - 1 - p) * (p + q - 1) * (p + r - d - f)) :
    0 < p * e * r * (p + r - d - f) + (d - p) * (1 - q) * (p * e - f * (q + r - 1)) +
      p * f * (e - q) * (q + r - 1) := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have he : 0 < e := by linarith
  have hu' : 0 < q + r - 1 - p := by linarith
  have hm : 0 < p + q - 1 := by linarith
  have hk : 0 < d - p := by linarith
  have hg : 0 < f * (q + r - 1) - p * e := by linarith
  have hi : (1 - q) * (p + q - 1) ≤ p ^ 2 / 4 := by linarith only [sq_nonneg (p - 2 * (1 - q))]
  have hA1 : q + r - 1 < q := by linarith
  have hg2 : f * (q + r - 1) - p * e < r * e := by
    have hfe := (mul_lt_mul_of_pos_left hA1 hf).trans
      ((mul_lt_mul_of_pos_right hfr hq0).trans (mul_lt_mul_of_pos_left hqe hr0))
    linarith only [hfe, mul_pos hp he]
  have hug : (q + r - 1 - p) * (f * (q + r - 1) - p * e) < (p + q) * (r * e) :=
    mul_lt_mul'' (by linarith) hg2 hu'.le hg.le
  have hum : 0 < (q + r - 1 - p) * (p + q - 1) := mul_pos hu' hm
  -- (u m) * (k c g) < (u m) * (p e r w)
  have s1 : (q + r - 1 - p) * (p + q - 1) * ((d - p) * (1 - q) * (f * (q + r - 1) - p * e)) ≤
      p ^ 2 / 4 * ((q + r - 1 - p) * (f * (q + r - 1) - p * e)) * (d - p) := by
    linarith only [mul_le_mul_of_nonneg_right hi (mul_nonneg (mul_nonneg hu'.le hg.le) hk.le)]
  have s2 : p ^ 2 / 4 * ((q + r - 1 - p) * (f * (q + r - 1) - p * e)) * (d - p) <
      p ^ 2 / 4 * ((p + q) * (r * e)) * (d - p) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hug (by positivity)) hk
  have s3 : p ^ 2 / 4 * ((p + q) * (r * e)) * (d - p) < p * e * r * (p * (p + q) * (d - p)) := by
    have hpos : 0 < p ^ 2 * (e * r * (p + q) * (d - p)) := by positivity
    linarith only [hpos]
  have s4 : p * e * r * (p * (p + q) * (d - p)) <
      p * e * r * ((q + r - 1 - p) * (p + q - 1) * (p + r - d - f)) :=
    mul_lt_mul_of_pos_left key (by positivity)
  have s5 : (q + r - 1 - p) * (p + q - 1) * ((d - p) * (1 - q) * (f * (q + r - 1) - p * e)) <
      (q + r - 1 - p) * (p + q - 1) * (p * e * r * (p + r - d - f)) := by
    linarith only [s1, s2, s3, s4]
  have s6 := lt_of_mul_lt_mul_left s5 hum.le
  have t3 : 0 < p * f * (e - q) * (q + r - 1) := by
    have : 0 < q + r - 1 := by linarith
    positivity
  linarith only [s6, t3]

set_option maxHeartbeats 1000000 in
/-- Pure polynomial core of the B2 case (Carbon A604). -/
theorem b2_core {p q r d e f : ℝ} (hp : 0 < p) (hf : 0 < f) (hu : p < d) (hd : d ≤ 1)
    (hq1 : q ≤ 1) (hqe : q < e) (hr : r < 1) (hpr : 1 ≤ p + r) (hX : d + f < p + r)
    (hpq : 1 < p + q) (hqr : 1 < q + r)
    (hAB : p * f < (q + r - 1) * (d + e - 1))
    (hDel : (f * (q + r - 1) + p * (d + e - 1) + 2 * p * f) * (e * (1 - p) - q * (1 - d)) ≤
      ((q + r - 1) * (d + e - 1) - p * f) *
        ((p + r - 1) * (d + e - 1) - (p + q - 1) * (d + f - 1))) :
    0 < p * e * r * (p + r - d - f) + (d - p) * (1 - q) * (p * e - f * (q + r - 1)) +
      p * f * (e - q) * (q + r - 1) := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have hw : 0 < p + r - d - f := by linarith
  have hA : 0 < q + r - 1 := by linarith
  by_cases hs : f * (q + r - 1) ≤ p * e
  · have t1 : 0 < p * e * r * (p + r - d - f) := by
      have : 0 < e := by linarith
      positivity
    have t2 : 0 ≤ (d - p) * (1 - q) * (p * e - f * (q + r - 1)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have t3 : 0 < p * f * (e - q) * (q + r - 1) := by
      have : 0 < e - q := by linarith
      positivity
    linarith
  · rw [not_le] at hs
    obtain ⟨hN, h2⟩ := step2_poly hp hf hu hd hqe hpq hqr hAB hr0 hq0 hs hDel
    have hAp : p < q + r - 1 := by
      by_contra h; rw [not_lt] at h
      have hD : 0 < e * (1 - p) - q * (1 - d) := by
        have : 0 < 1 - p := by linarith
        nlinarith [mul_pos (sub_pos.2 hqe) this, mul_pos hq0 (sub_pos.2 hu)]
      nlinarith [mul_nonneg (sub_nonneg.2 h) hN.le, mul_pos hp hD]
    have hD4 : e * (1 - p) - q * (1 - d) = q * (d - p) + (1 - p) * (e - q) := by ring
    have hN4 : (p + r - 1) * (d + e - 1) - (p + q - 1) * (d + f - 1) =
        (p + r - 1) * ((d - p) + (e - q)) + (p + q - 1) * (p + r - d - f) := by ring
    have hf' : f < r := by linarith
    have key : p * (p + q) * (d - p) < (q + r - 1 - p) * (p + q - 1) * (p + r - d - f) := by
      rw [hD4] at h2; rw [hN4] at h2
      have u1 : (q + r - 1 - p) * (p + r - 1) < p * (q - p) := by
        nlinarith [mul_nonneg (show (0:ℝ) ≤ p + r - 1 by linarith) (show (0:ℝ) ≤ q - (q + r - 1) by linarith),
          mul_pos hp (show (0:ℝ) < q + r - 1 - p by linarith)]
      nlinarith [mul_pos (show (0:ℝ) < (d - p) + (e - q) by linarith) (show (0:ℝ) < p * (q - p) - (q + r - 1 - p) * (p + r - 1) by linarith),
        mul_pos (show 0 < p * (2 - p - q) by nlinarith) (show 0 < e - q by linarith)]
    exact b2_fin hp hf hu hqe hr hpq hqr hf' hs hAp key


/-! ### `S22 > 0`, pure -/

open U36c in
/-- Delta24 in polynomial form. -/
theorem del_poly {p q r d e f o3 o4 o5 : ℝ} (hp : 0 < p) (hf : 0 < f) (e3 : p * o3 = q + r - 1)
    (e5 : f * o5 = d + e - 1) (hΔ : 0 ≤ o3 * o4 * o5 - o3 - o4 - o5 - 2)
    (hD : 0 < e * (1 - p) - q * (1 - d)) (hAB : p * f < (q + r - 1) * (d + e - 1))
    (hoD : o4 * (e * (1 - p) - q * (1 - d)) ≤
      (p + r - 1) * (d + e - 1) - (p + q - 1) * (d + f - 1)) :
    (f * (q + r - 1) + p * (d + e - 1) + 2 * p * f) * (e * (1 - p) - q * (1 - d)) ≤
      ((q + r - 1) * (d + e - 1) - p * f) *
        ((p + r - 1) * (d + e - 1) - (p + q - 1) * (d + f - 1)) := by
  have k : o4 * ((q + r - 1) * (d + e - 1) - p * f) - (f * (q + r - 1) + p * (d + e - 1) + 2 * p * f) =
      p * f * (o3 * o4 * o5 - o3 - o4 - o5 - 2) := by
    have hq : q = p * o3 + 1 - r := by linarith
    have hd' : d = f * o5 + 1 - e := by linarith
    subst hq hd'; ring
  have h1 : f * (q + r - 1) + p * (d + e - 1) + 2 * p * f ≤
      o4 * ((q + r - 1) * (d + e - 1) - p * f) := by
    nlinarith [mul_nonneg (mul_pos hp hf).le hΔ]
  have h2 := mul_le_mul_of_nonneg_right h1 hD.le
  have h3 := mul_le_mul_of_nonneg_left hoD (sub_pos.2 hAB).le
  nlinarith

theorem s22_pick {l1 o3 f r L01 L02 : ℝ} (ha : 0 < r * (r - f) - (l1 + 0 * f) * o3)
    (hb : 0 < r * (r - f) - (l1 + L01 * f) * o3) (hc : 0 < r * (r - f) - (l1 + L02 * f) * o3) :
    0 < r * (r - f) - (l1 + max 0 (max L01 L02) * f) * o3 := by
  rcases max_choice L01 L02 with h | h
  · rw [h]; rcases max_choice 0 L01 with h' | h' <;> rw [h'] <;> assumption
  · rw [h]; rcases max_choice 0 L02 with h' | h' <;> rw [h'] <;> assumption


/-- Case lemmas, `l4` given by its defining equation. -/
theorem s22A1 {r f o3 : ℝ} (hr : 0 < r) (hfr : f < r) :
    0 < r * (r - f) - (0 + 0 * f) * o3 := by nlinarith [mul_pos hr (sub_pos.2 hfr)]

theorem s22L02 {p q r d e f o3 l1 l4 : ℝ} (hf : 0 < f)
    (e3 : p * o3 = q + r - 1) (hK : 0 < (d + e - 1) * o3 + f) (hfr : f < r)
    (hz : 0 ≤ r - o3 * (p + q - 1)) (hl4 : l4 * ((d + e - 1) * o3 + f) =
      (p - d) * r + (r - f) * p + (q - e) * r + (r - f) * (q - 1) + l1 * (o3 - 1))
    (hr : 0 < r) (hq1 : q ≤ 1) (hqe : q < e) (ho : 0 < o3)
    (hcase : (l1 = 0 ∧ f * (p + q - 1) < r * (d + e - 1)) ∨
      (l1 = p * (d - p) ∧ p < d ∧ f < p + r - d ∧ 0 < d + e - 1)) :
    0 < r * (r - f) - (l1 + l4 * f) * o3 := by
  have hq : q = p * o3 + 1 - r := by linarith
  rcases hcase with ⟨h1, h025⟩ | ⟨h1, hu, hw, hde⟩
  · have key : ((d + e - 1) * o3 + f) * (r * (r - f) - (l1 + l4 * f) * o3) =
        f * (r - f) * (r - o3 * (p + q - 1)) + o3 * r * (r * (d + e - 1) - f * (p + q - 1)) := by
      subst h1; subst hq; linear_combination (-(o3 * f)) * hl4
    have : 0 < ((d + e - 1) * o3 + f) * (r * (r - f) - (l1 + l4 * f) * o3) := by
      rw [key]
      have := mul_nonneg (mul_nonneg hf.le (sub_pos.2 hfr).le) hz
      have := mul_pos (mul_pos ho hr) (sub_pos.2 h025)
      linarith
    exact (mul_pos_iff_of_pos_left hK).1 this
  · have key : ((d + e - 1) * o3 + f) * (r * (r - f) - (l1 + l4 * f) * o3) =
        f * (r - f) * (r - o3 * (p + q - 1)) + o3 * (r * (p + r - d - f) * (d + e - 1) +
          (1 - q) * (d - p) * (d + e - 1) + f * r * (e - q) + f * (1 - q) * (d - p)) := by
      subst h1; subst hq; linear_combination (-(o3 * f)) * hl4
    have : 0 < ((d + e - 1) * o3 + f) * (r * (r - f) - (l1 + l4 * f) * o3) := by
      rw [key]
      have t1 := mul_nonneg (mul_nonneg hf.le (sub_pos.2 hfr).le) hz
      have t2 : 0 < r * (p + r - d - f) * (d + e - 1) := mul_pos (mul_pos hr (by linarith)) hde
      have t3 : 0 ≤ (1 - q) * (d - p) * (d + e - 1) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hde.le
      have t4 : 0 < f * r * (e - q) := mul_pos (mul_pos hf hr) (by linarith)
      have t5 : 0 ≤ f * (1 - q) * (d - p) := mul_nonneg (mul_nonneg hf.le (by linarith)) (by linarith)
      have := mul_pos ho (show 0 < r * (p + r - d - f) * (d + e - 1) + (1 - q) * (d - p) * (d + e - 1) +
        f * r * (e - q) + f * (1 - q) * (d - p) by linarith)
      linarith
    exact (mul_pos_iff_of_pos_left hK).1 this

theorem s22B1 {p q r d f o3 : ℝ} (hr : 0 < r) (e3 : p * o3 = q + r - 1) (hq1 : q ≤ 1)
    (hu : p < d) (hw : f < p + r - d) :
    0 < r * (r - f) - (p * (d - p) + 0 * f) * o3 := by
  have : r * (r - f) - (p * (d - p) + 0 * f) * o3 = r * (p + r - d - f) + (d - p) * (1 - q) := by
    have hq : q = p * o3 + 1 - r := by linarith
    subst hq; ring
  rw [this]
  nlinarith [mul_pos hr (sub_pos.2 hw), mul_nonneg (sub_pos.2 hu).le (sub_nonneg.2 hq1)]

theorem s22B2 {p q r d e f o3 l4 : ℝ} (hp : 0 < p) (he : 0 < e) (e3 : p * o3 = q + r - 1)
    (hl4 : l4 * e = (p - d) * (q - 1) + (q - e) * p)
    (hpos : 0 < p * e * r * (p + r - d - f) + (d - p) * (1 - q) * (p * e - f * (q + r - 1)) +
      p * f * (e - q) * (q + r - 1)) :
    0 < r * (r - f) - (p * (d - p) + l4 * f) * o3 := by
  have key : p * e * (r * (r - f) - (p * (d - p) + l4 * f) * o3) =
      p * e * r * (p + r - d - f) + (d - p) * (1 - q) * (p * e - f * (q + r - 1)) +
      p * f * (e - q) * (q + r - 1) := by
    have hq : q = p * o3 + 1 - r := by linarith
    subst hq; linear_combination (-(p * o3 * f)) * hl4
  rw [← key] at hpos
  exact (mul_pos_iff_of_pos_left (mul_pos hp he)).1 hpos


theorem s22A01 {p q r d e f o3 l4 : ℝ} (hp : 0 < p) (he : 0 < e) (hr : 0 < r) (hfr : f < r) (hf : 0 < f)
    (ho : 0 < o3) (hdp : d ≤ p) (hq1 : q ≤ 1) (hqe : q < e)
    (hl4 : l4 * e = (p - d) * (q - 1) + (q - e) * p) :
    0 < r * (r - f) - (0 + l4 * f) * o3 := by
  have h1 : l4 * e < 0 := by
    rw [hl4]; nlinarith [mul_nonneg (sub_nonneg.2 hdp) (sub_nonneg.2 hq1), mul_pos hp (sub_pos.2 hqe)]
  have h2 : l4 < 0 := by by_contra h; rw [not_lt] at h; nlinarith [mul_nonneg h he.le]
  nlinarith [mul_pos hr (sub_pos.2 hfr), mul_pos (mul_pos hf ho) (neg_pos.2 h2)]

set_option maxHeartbeats 4000000 in
/-- Carbon A600 / A604: `S22 > 0`, pure. -/
theorem s22_core {p q r a b c d e f s t o3 o4 o5 : ℝ} (hs : 0 < s) (ht : 0 < t) (hb : 0 < b)
    (hp : 0 < p) (hq0 : 0 < q) (hf : 0 < f) (ho3 : 0 < o3) (ho4 : 0 < o4) (ho5 : 0 < o5)
    (ha : a < 1) (hab : 1 ≤ a + b) (hd : d ≤ 1) (hq1 : q ≤ 1) (hr1 : r < 1) (hqe : q < e)
    (hpr : 1 ≤ p + r)
    (M1 : p - 1 = s * (a - 1) + t * (d - 1)) (M2 : q = s * b + t * e)
    (M3 : r = s * c + t * f) (e3 : p * o3 = q + r - 1) (e4 : b * o4 = a + c - 1)
    (e5 : f * o5 = d + e - 1) (hΔ : 0 ≤ o3 * o4 * o5 - o3 - o4 - o5 - 2)
    (h236 : e + f - 1 < d * o3) (hpf : p * f < r * d)
    (h025 : f * (p + q - 1) < r * (d + e - 1)) (h1 : q * (d + f - 1) < e * (p + r - 1)) :
    0 < U36c.S22 p q r d e f o3 := by
  have hde : 0 < d + e - 1 := by rw [← e5]; positivity
  have hpq : 1 < p + q := by
    nlinarith [mul_nonneg hs.le (sub_nonneg.2 hab), mul_pos ht hde]
  have hqr : 1 < q + r := by
    have := mul_pos hp ho3; linarith
  have hr0 : 0 < r := by linarith
  have he : 0 < e := by linarith
  have hK : 0 < (d + e - 1) * o3 + f := by positivity
  have hz : 0 ≤ r - o3 * (p + q - 1) := by
    have k : p * (r - o3 * (p + q - 1)) = (1 - q) * (p + q + r - 1) := by
      have hq : q = p * o3 + 1 - r := by linarith
      subst hq; ring
    by_contra h; rw [not_le] at h
    nlinarith [mul_pos hp (neg_pos.2 h), mul_nonneg (sub_nonneg.2 hq1) (show 0 ≤ p + q + r - 1 by linarith)]
  have hAB : p * f < (q + r - 1) * (d + e - 1) := by
    have := omega_prod_gt_one ho3 ho4 ho5 hΔ
    have h35 : 1 < o3 * o5 := by
      have := omega_prod_gt_one ho5 ho4 ho3 (by nlinarith [hΔ])
      nlinarith
    have e6 : (q + r - 1) * (d + e - 1) = p * f * (o3 * o5) := by rw [← e3, ← e5]; ring
    rw [e6]; nlinarith [mul_pos hp hf]
  unfold U36c.S22 U36c.l40 U36c.l10 U36c.K53
  by_cases hdp : d ≤ p
  · have hl1 : max 0 (p * (d - p)) = 0 := max_eq_left (by nlinarith [mul_nonneg hp.le (sub_nonneg.2 hdp)])
    have hfr : f < r := by
      have h := mul_le_mul_of_nonneg_left hdp hr0.le
      have : p * f < p * r := by linarith
      exact lt_of_mul_lt_mul_left this hp.le
    rw [hl1]
    refine s22_pick (s22A1 hr0 hfr) ?_ ?_
    · refine s22A01 hp he hr0 hfr hf ho3 hdp hq1 hqe ?_
      field_simp
    · refine s22L02 hf e3 hK hfr hz ?_ hr0 hq1 hqe ho3 (Or.inl ⟨rfl, h025⟩)
      exact div_mul_cancel₀ _ hK.ne'
  · rw [not_le] at hdp
    have hl1 : max 0 (p * (d - p)) = p * (d - p) :=
      max_eq_right (by nlinarith [mul_pos hp (sub_pos.2 hdp)])
    obtain ⟨hD4, hoD⟩ := lem1a hs ht hb hq0 ha hab hd hqe hdp M1 M2 M3 e4 h1
    have hw : f < p + r - d := lem2 hs ht hb hp hq0 hf ho3 ho4 ho5 ha hab hd hq1 hr1 hqe hdp hpr
      M1 M2 M3 e3 e4 e5 hΔ h236 h1
    have hfr : f < r := by linarith
    have hDel := del_poly hp hf e3 e5 hΔ hD4 hAB hoD
    have hpos := b2_core hp hf hdp hd hq1 hqe hr1 hpr (by linarith) hpq hqr hAB hDel
    rw [hl1]
    refine s22_pick (s22B1 hr0 e3 hq1 hdp hw) ?_ ?_
    · refine s22B2 hp he e3 ?_ hpos
      exact div_mul_cancel₀ _ he.ne'
    · exact s22L02 hf e3 hK hfr hz (div_mul_cancel₀ _ hK.ne') hr0 hq1 hqe ho3
        (Or.inr ⟨rfl, hdp, hw, hde⟩)


/-- `h1 : q (d + f - 1) < e (p + r - 1)` from `h43` (the first half of `U36c.q_lt_e_core`). -/
theorem s22_h1_core {p q r a b c d e f s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hp : p - 1 = s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (h43 : b * (p + r - 1) < q * (a + c - 1)) : q * (d + f - 1) < e * (p + r - 1) := by
  have i1 : s * (a + c - 1) = (p + r - 1) - t * (d + f - 1) := by
    have : p - 1 + r = s * (a + c - 1) + t * (d + f - 1) := by rw [hr]; linarith
    linarith
  have i2 : s * b = q - t * e := by linarith
  have h := mul_lt_mul_of_pos_left h43 hs
  have : s * (b * (p + r - 1)) = (q - t * e) * (p + r - 1) := by rw [← i2]; ring
  have h' : s * (q * (a + c - 1)) = q * ((p + r - 1) - t * (d + f - 1)) := by rw [← i1]; ring
  have : 0 < t * (e * (p + r - 1) - q * (d + f - 1)) := by nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **`S22 > 0` from `d ≤ 1`** (Carbon A600 / A604), bridge. -/
theorem s22_pos (F : S0xFac 9 s0x_S24 x) (hC : T24.CbarIn x)
    (hq : oblX2 x 3 ≤ 1) (hr : oblX6 x 3 < 1) (hpr : 1 ≤ oblX0 x 3 + oblX6 x 3)
    (hqe : oblX2 x 3 < oblX2 x 5)
    (ha : oblX0 x 4 < 1) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4) (hd : oblX0 x 5 ≤ 1) :
    0 < U36c.S22 (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) (omega3 x) := by
  have T := T24.M4.type24OfFac F
  obtain ⟨s, t, hs, ht, -, h0, h2, h6⟩ := T24.A7.lemmaM_coords F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hq0 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have g1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have g3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  have e3' := LCCell.lcFval F 4 3
  have e4' := LCCell.lcFval F 4 4
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e3' e4'
  rw [F.zero 4 4 (by decide)] at e4'
  have key : oblX2 x 4 * F.f 4 (x 3) = F.f 4 (x 1) *
      (oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1) - oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1)) := by
    linear_combination (oblX2 x 4) * e3' - (oblX2 x 3) * e4'
  have h43 : oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1) < oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1) := by
    by_contra hn
    rw [not_lt] at hn
    nlinarith [mul_pos hb (neg_pos.2 g3), mul_nonneg (neg_nonneg.2 g1.le) (sub_nonneg.2 hn)]
  have h1 := s22_h1_core hs ht h0 h2 h6 h43
  have e3 := T24.M4.eq3 F
  have e4 := T24.M4.eq4 F
  have e5 := T24.M4.eq5 F
  have l025 := T.lt025 (v := 3) (by decide)
  have l236 := T.lt236 (v := 5) (by decide)
  have hpf := A584.d6_alg' hp hf (by linarith [hC.1]) (by linarith [hC.2.2.1]) e3 (by linarith) l025 l236
  have h025 : oblX6 x 5 * (oblX0 x 3 + oblX2 x 3 - 1) < oblX6 x 3 * (oblX0 x 5 + oblX2 x 5 - 1) := by
    nlinarith [mul_lt_mul_of_pos_left l025 hf]
  have hΔ := hC.2.2.2
  unfold Delta24 at hΔ
  exact s22_core hs ht hb hp hq0 hf hC.1 hC.2.1 hC.2.2.1 ha hab hd hq hr hqe hpr h0 h2 h6
    (by linarith) (by linarith) (by linarith) hΔ (by nlinarith) (by linarith) h025 h1


/-- **`sig6neg_rupert8`**: `U36c.sig6neg_rupert7` with `hS' : S22Pos x` replaced by `hd : oblX0 x 5 ≤ 1`. -/
theorem sig6neg_rupert8 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hO : OB1 x) (hC : T24.CbarIn x)
    (hR : LC126Red.HoleRows x) (hq : TailK2Close.Yf x 3 1 ≤ 1) (hr : TailK2Close.Yf x 3 2 < 1)
    (hpr : 1 ≤ TailK2Close.Yf x 3 0 + TailK2Close.Yf x 3 2)
    (htie : ⟪x 0 - x 1, x 6 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR16 : LC126Red.R16 ⟪F.N 2, FootView126.V126 x⟫ ⟪F.N 3, FootView126.V126 x⟫
      ⟪F.N 4, FootView126.V126 x⟫ ⟪F.N 6, FootView126.V126 x⟫ ⟪F.N 8, FootView126.V126 x⟫
      (FootView126.h126 x 5))
    (hσ : ⟪F.N 6, x 0 - x 6⟫ < 0) (ha : oblX0 x 4 < 1) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4)
    (h2 : Cell2LC.Uu x < omega5 x * Cell2LC.Vv x) (h7 : Cell2LC.Vv x < Cell2LC.Uu x * omega3 x)
    (hS : A585.A585Shape x) (hd : oblX0 x 5 ≤ 1)
    (hsplit : AxM.LC016Rows F ∨ 0 < ⟪x 5 - x 2, x 4 - x 0⟫ ∨ A589.L235Rows F ∨ A589.L235Rows5 F ∨
      0 < ⟪x 5 - x 0, x 3 - x 2⟫) :
    Gen.LexAny F ∨ Gen.SplitAny F ∨ LCTriAny F := by
  have hy := TailK1aClose.yf_obl F 3
  have hq' : oblX2 x 3 ≤ 1 := by rw [← hy.2.1]; exact hq
  have hr' : oblX6 x 3 < 1 := by rw [← hy.2.2]; exact hr
  have hpr' : 1 ≤ oblX0 x 3 + oblX6 x 3 := by rw [← hy.1, ← hy.2.2]; exact hpr
  exact U36c.sig6neg_rupert7 F hs ht hx3 hO hC hR hq hr hpr htie hR16 hσ ha hab h2 h7 hS
    ⟨hd, s22_pos F hC hq' hr' hpr' (U36c.q_lt_e F hC hσ hq' hpr') ha hab hd⟩ hsplit

end Minimality.U36d
