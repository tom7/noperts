module

public import Minimality.Type29.G10Chain

@[expose] public section

set_option autoImplicit false

namespace G10.P_S7b

private theorem sq_le_of (a b : ℝ) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  nlinarith

/-- case (a): upper support t0, lower support t0 nu. -/
private theorem R_a (y l σ Bt : ℝ) (hy1 : 469 / 1000 < y) (hy2 : y < 1) (hl : 0 < l) (hly : l ≤ 101 / 1000 * y)
    (hσ0 : 0 ≤ σ) (hσ : σ ^ 2 * (1 + l) ^ 2 * y ≤ 1065 / 10000) (hBt0 : 0 ≤ Bt)
    (hBt : Bt ≤ 513 / 1000 * (1 + l)) : 10093 / 10000 * σ * Bt ≤ 543 / 1000 * y := by
  have hy0 : 0 < y := by linarith only [hl, hly]
  have h1 : (σ * Bt) ^ 2 ≤ σ ^ 2 * (513 / 1000 * (1 + l)) ^ 2 := by
    have h : σ * Bt ≤ σ * (513 / 1000 * (1 + l)) := mul_le_mul_of_nonneg_left hBt hσ0
    calc (σ * Bt) ^ 2 ≤ (σ * (513 / 1000 * (1 + l))) ^ 2 := pow_le_pow_left₀ (mul_nonneg hσ0 hBt0) h 2
      _ = _ := by ring
  have hy3 : (469 / 1000 : ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy1.le 3
  apply sq_le_of _ _ (by positivity)
  have key : y * ((10093 / 10000 * σ * Bt) ^ 2) ≤ y * ((543 / 1000 * y) ^ 2) := by
    have e : (10093 / 10000 * σ * Bt) ^ 2 = (10093 / 10000) ^ 2 * (σ * Bt) ^ 2 := by ring
    rw [e]
    nlinarith only [mul_le_mul_of_nonneg_left h1 hy0.le, hy2, hl, hly, hσ, hy3, h1, hy0]
  exact le_of_mul_le_mul_left key hy0

/-- case (b): upper support Yp+l+t0 Z.Y, lower t0 nu. `b` stands for `t0 w = Bt T`. -/
private theorem R_b (y l σ b : ℝ) (hy1 : 469 / 1000 < y) (hy2 : y < 1) (hl : 0 < l) (hly : l ≤ 101 / 1000 * y)
    (hσ0 : 0 ≤ σ) (hσ : σ ^ 2 * (1 + l) ^ 2 * y ≤ 1065 / 10000) (hb0 : 0 ≤ b)
    (hb : b ≤ 29 / 1000 * (1 + l)) : 1016 / 1000 * σ * (y + l + b) ≤ 543 / 1000 * y := by
  have hy0 : 0 < y := by linarith only [hl, hly]
  have hD : y + l + b ≤ (1004 / 1000 * y + 512 / 10000) * (1 + l) := by
    have c1 : (y + l) * (1 + 101 / 1000 * y) ≤ 1101 / 1000 * y * (1 + l) := by
      nlinarith only [mul_nonneg (sub_nonneg.2 hly) (sub_nonneg.2 hy2.le), hly, hy2]
    have c2 : 1101 / 1000 * y ≤ (1004 / 1000 * y + 222 / 10000) * (1 + 101 / 1000 * y) := by
      nlinarith only [sq_nonneg (y - 469 / 1000), hy1, hl, hly]
    have c3 : (y + l) * (1 + 101 / 1000 * y) ≤ (1004 / 1000 * y + 222 / 10000) * (1 + l) * (1 + 101 / 1000 * y) := by
      nlinarith only [hy1, c1, c2, hy2, hl, hly]
    have c4 : y + l ≤ (1004 / 1000 * y + 222 / 10000) * (1 + l) :=
      le_of_mul_le_mul_right c3 (by positivity)
    nlinarith only [hb, c4]
  set W : ℝ := 1004 / 1000 * y + 512 / 10000 with hW
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hS0 : 0 < 1 + l := by linarith
  have hσD : σ * (y + l + b) ≤ σ * (W * (1 + l)) := mul_le_mul_of_nonneg_left hD hσ0
  have hsq : (σ * (W * (1 + l))) ^ 2 * y ≤ 1065 / 10000 * W ^ 2 := by
    have : (σ * (W * (1 + l))) ^ 2 * y = (σ ^ 2 * (1 + l) ^ 2 * y) * W ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hσ (sq_nonneg W)
  have hf : 1065 / 10000 * W ^ 2 ≤ 26821 / 10000 * y ^ 3 * (1065 / 10000) := by
    have ht : 0 ≤ y - 469 / 1000 := by linarith
    rw [hW]
    nlinarith only [mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht, hy1, hl, hly, ht]
  apply sq_le_of _ _ (by positivity)
  have key : y * ((1016 / 1000 * σ * (y + l + b)) ^ 2) ≤ y * ((543 / 1000 * y) ^ 2) := by
    have h2 : (σ * (y + l + b)) ^ 2 ≤ (σ * (W * (1 + l))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hσ0 (by linarith only [hl, hly, hb0])) hσD 2
    have e : (1016 / 1000 * σ * (y + l + b)) ^ 2 = (1016 / 1000) ^ 2 * (σ * (y + l + b)) ^ 2 := by ring
    rw [e]
    nlinarith only [mul_le_mul_of_nonneg_left h2 hy0.le, hy1, hW, hsq, h2, hy0, hy2, hl, hly]
  exact le_of_mul_le_mul_left key hy0

/-- case (c): upper t0, lower the O value; `t1 <= .063` is replaced by the constant. -/
private theorem R_c (y Yp h σ : ℝ) (hy1 : 469 / 1000 < y) (hy2 : y < 1) (hYp : y - Yp ≤ 88 / 10000)
    (hYp1 : Yp ≤ y) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 4766 / 10000) (hh0 : 0 ≤ h) (hhσ : h * σ ≤ 36 / 100) :
    1016 / 1000 * σ * (h * (1 - Yp) + 63 / 1000) ≤ 543 / 1000 * y := by
  have h1 : σ * (h * (1 - Yp)) ≤ 36 / 100 * (1 - Yp) := by
    have : σ * (h * (1 - Yp)) = (h * σ) * (1 - Yp) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hhσ (by linarith only [hy2, hYp1])
  nlinarith only [mul_le_mul_of_nonneg_right hσ (show (0:ℝ) ≤ 63 / 1000 by norm_num), hy1, hy2,
    hYp, hσ, h1]

/-- case (d): upper Yp+l+t0 Z.Y, lower the O value; `B2 = y+l-.405`. -/
theorem R_d (y l Yp h σ : ℝ) (hy1 : 469 / 1000 < y) (hy2 : y < 1) (hl : 0 < l) (hly : l ≤ 101 / 1000 * y)
    (hYp : y - Yp ≤ 88 / 10000) (hYp1 : Yp ≤ y) (hσ0 : 0 ≤ σ) (hσS : σ * (1 + l) ≤ 4766 / 10000)
    (hh0 : 0 ≤ h) (hhσ : h * σ ≤ 36 / 100) :
    1016 / 1000 * σ * (h * (1 - Yp) + (y + l - 405 / 1000)) ≤ 543 / 1000 * y := by
  have h1 : σ * (h * (1 - Yp)) ≤ 36 / 100 * (1 - Yp) := by
    have : σ * (h * (1 - Yp)) = (h * σ) * (1 - Yp) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hhσ (by linarith only [hy2, hYp1])
  have hB2 : 0 ≤ y + l - 405 / 1000 := by linarith only [hy1, hl, hly]
  have c1 : (y + l - 405 / 1000) * (1 + 101 / 1000 * y) ≤ (1101 / 1000 * y - 405 / 1000) * (1 + l) := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hly) (show (0:ℝ) ≤ 1 - y + 405 / 1000 by linarith),
      hy2, hl, hly]
  have c2 : σ * (y + l - 405 / 1000) * (1 + 101 / 1000 * y) ≤ 4766 / 10000 * (1101 / 1000 * y - 405 / 1000) := by
    have := mul_le_mul_of_nonneg_left c1 hσ0
    have h3 : σ * ((1101 / 1000 * y - 405 / 1000) * (1 + l)) ≤ 4766 / 10000 * (1101 / 1000 * y - 405 / 1000) := by
      have : σ * ((1101 / 1000 * y - 405 / 1000) * (1 + l)) = (σ * (1 + l)) * (1101 / 1000 * y - 405 / 1000) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hσS (by linarith only [hy1, hl, hly])
    nlinarith only [this, h3]
  have hσB : 0 ≤ σ * (y + l - 405 / 1000) := mul_nonneg hσ0 hB2
  nlinarith only [mul_le_mul_of_nonneg_left (show (10473 / 10000 : ℝ) ≤ 1 + 101 / 1000 * y by linarith) hσB,
    hy1, hl, hly, hYp, h1, c2, hσB]


private theorem L_sig (r y l k : ℝ) (hr0 : 0 ≤ r) (hy : 469 / 1000 < y) (hl : 0 < l) (hly : l ≤ 101 / 1000 * y)
    (hk : 949 / 1000 < k) (hr : r ≤ l / (k * (1 + l) ^ 2 * y)) : r * (1 + l) ^ 2 ≤ 1065 / 10000 := by
  have hy0 : 0 < y := by linarith only [hl, hly]
  have hk0 : 0 < k := by linarith only [hk]
  have h1 : r * (k * (1 + l) ^ 2 * y) ≤ l := (le_div_iff₀ (by positivity)).1 hr
  by_contra hcon
  push Not at hcon
  have hu : 0 ≤ r * (1 + l) ^ 2 := by positivity
  have h2 : (1065 / 10000) * k < (r * (1 + l) ^ 2) * k := by nlinarith only [hcon, hk]
  have h3 : (r * (1 + l) ^ 2) * k * y ≤ l := by linarith only [h1]
  nlinarith only [mul_lt_mul_of_pos_right h2 hy0, hl, hly, hk, h1, h2, hy0, hy]

private theorem L_h (r y l h : ℝ) (hr0 : 0 ≤ r) (hy : 469 / 1000 < y) (hy1 : y < 1) (hl : 0 < l)
    (hly : l ≤ 101 / 1000 * y) (hr : r * (1 + l) ^ 2 ≤ 1065 / 10000) (h0 : 0 ≤ h) (h1 : h < 1)
    (hh : 1 / 2 ≤ h → h ^ 2 * r * (3 * (1 + l)) ≤ 4 * l) : h ^ 2 * (r / y) ≤ 1296 / 10000 := by
  have hy0 : 0 < y := by linarith
  rw [← mul_div_assoc, div_le_iff₀ hy0]
  by_cases hc : 1 / 2 ≤ h
  · have h2 := hh hc
    by_contra hcon
    push Not at hcon
    have hu : 0 ≤ h ^ 2 * r := by positivity
    have : 1296 / 10000 * y * (3 * (1 + l)) < h ^ 2 * r * (3 * (1 + l)) :=
      mul_lt_mul_of_pos_right hcon (by linarith only [hy1, hl, hly])
    nlinarith only [hl, hly, h2, this, hy]
  · push Not at hc
    have hr1 : r ≤ 1065 / 10000 := by nlinarith only [sq_nonneg l, hl, hr]
    have hh2 : h ^ 2 ≤ 1 / 4 := by nlinarith only [hc, hy1, hl, hly, h0]
    nlinarith only [mul_le_mul hh2 hr1 hr0 (by norm_num : (0:ℝ) ≤ 1 / 4), hy, hl, hly, hh2, hr1,
      hr0]

private theorem L_Bt (B0 δ f x w T ζ q k l z y t0 : ℝ) (hB0 : 0 < B0) (hδ : 0 < δ) (hBdef : B0 = 1 - δ + f)
    (hw : w = T * B0) (hx : x = ζ * w) (hζ1 : 1 ≤ ζ) (hζy : y * ζ ≤ 1) (hy : 469 / 1000 < y)
    (hf : f < k * w - q * x) (hq : 324 / 1000 < q) (hk : k < 1) (hT0 : 0 ≤ T) (hTz : T ≤ 564 / 1000 * z)
    (hz0 : 0 < z) (hz : z ≤ 1 / 10) (hlz : 36 / 100 * z ≤ l)
    (ht0 : t0 = (49 / 100) / (1 - 49 / 100 * x)) (hpos : 0 < 1 - 49 / 100 * x) :
    B0 * t0 ≤ 513 / 1000 * (1 + l) ∧ B0 * t0 ≤ 531 / 1000 := by
  have hζ0 : 0 ≤ ζ := by linarith only [hζ1, hz0, hz]
  have hζ : ζ ≤ 21323 / 10000 := by
    by_contra hc; push Not at hc; nlinarith only [hζy, hy, hz0, hz, hc, hζ1]
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hT1 : T ≤ 564 / 10000 := by linarith only [hTz, hz]
  have hx1 : x ≤ 21323 / 10000 * w := by rw [hx]; nlinarith only [hw0, hx, hy, hζy, hx0]
  have hD : B0 * (1 - 136 / 100 * T) ≤ 1 - 49 / 100 * x := by
    have h1 : (49 / 100 - q) * x ≤ 166 / 1000 * x := by nlinarith only [hq, hx0]
    have h2 : 166 / 1000 * x ≤ 166 / 1000 * (21323 / 10000 * w) := by nlinarith only [hx1]
    have h3 : k * w ≤ w := by nlinarith only [hk, hw0]
    have h4 : w * (1 + 354 / 1000 * 1) ≤ w * (136/100) := by nlinarith only [hw0]
    have h5 : w = T * B0 := hw
    nlinarith only [mul_nonneg hT0 hB0.le, hδ, hBdef, hw, hf, hw0, hx1, h1, h3]
  have hD2 : 0 < B0 * (1 - 136 / 100 * T) := by
    apply mul_pos hB0; nlinarith only [hTz, hz0, hz]
  rw [ht0, ← mul_div_assoc]
  constructor
  · rw [div_le_iff₀ hpos]
    have hS : (1 + 36 / 100 * z) * (1 - 76704 / 100000 * z) ≤ (1 + l) * (1 - 136 / 100 * T) := by
      have e1 : 1 - 76704 / 100000 * z ≤ 1 - 136 / 100 * T := by nlinarith only [hTz]
      have e2 : 0 ≤ 1 - 76704 / 100000 * z := by nlinarith only [hz0, hz]
      nlinarith only [hTz, hlz, hT0, hz]
    have hq2 : 49 / 100 ≤ 513 / 1000 * ((1 + 36 / 100 * z) * (1 - 76704 / 100000 * z)) := by
      nlinarith only [mul_nonneg hz0.le (sub_nonneg.2 hz), hz0, hz]
    have hq3 : 513 / 1000 * (1 + l) * (B0 * (1 - 136 / 100 * T)) ≤ 513 / 1000 * (1 + l) * (1 - 49 / 100 * x) := by
      apply mul_le_mul_of_nonneg_left hD (by linarith only [hz0, hz, hlz])
    nlinarith only [mul_le_mul_of_nonneg_right hS hB0.le, hq3, hS, hB0, hq2]
  · rw [div_le_iff₀ hpos]
    nlinarith only [mul_nonneg hT0 hB0.le, hB0, hD, hTz, hz]

private theorem L_delta (δ h τ B0 α l B1 y η p ζ : ℝ) (hτ : τ = δ / h) (h0 : 0 < h) (h1 : h < 1) (hδ : 0 < δ)
    (hB0 : 0 < B0) (hα : (1 + l) * τ / B0 ≤ α) (hup : α ≤ l * B1 - η * p * (1 + l * ζ)) (hη : 0 ≤ η)
    (hp : 0 ≤ p) (hlζ : 0 ≤ l * ζ) (hB1 : B1 * y = 1 - y) (hy : 469 / 1000 < y) (hy1 : y < 1) (hl : 0 < l)
    (hly : l ≤ 101 / 1000 * y) : δ ≤ 54 / 1000 * B0 := by
  have hτ0 : δ ≤ τ := by
    rw [hτ, le_div_iff₀ h0]; nlinarith only [h1, hδ]
  have hy0 : 0 < y := by linarith
  have e1 : 0 ≤ η * p * (1 + l * ζ) := by positivity
  have h2 : (1 + l) * τ ≤ B0 * (l * B1) := by
    have := (div_le_iff₀ hB0).1 (hα.trans hup)
    have h3 : (1 + l) * τ / B0 * B0 = (1 + l) * τ := by field_simp
    linarith only [(div_le_iff₀ hB0).1 (le_trans hα (by linarith : α ≤ l * B1)), hup, e1, hB0,
      hα]
  have hB1p : 0 ≤ B1 := by
    by_contra hc; push Not at hc; linarith only [mul_neg_of_neg_of_pos hc hy0, hB1, hy1, hc, hy0]
  have h4 : l * B1 ≤ 101 / 1000 * (1 - y) := by nlinarith only [h0, h1, hB1, hl, hy, hy1, hly]
  nlinarith only [mul_le_mul_of_nonneg_left h4 hB0.le, hδ, hτ0, h2, h4, hB0, hl, hy]

private theorem L_OY (B0 δ f x w T ζ h l t0 : ℝ) (hB0 : 0 < B0) (hδ : 0 < δ) (hf : 0 < f) (hBdef : B0 = 1 - δ + f)
    (hw : w = T * B0) (hx : x = ζ * w) (hT0 : 0 ≤ T) (hT : T ≤ 564 / 10000) (h0 : 0 < h) (h1 : h < 1)
    (hζ1 : 1 ≤ ζ) (hη : ζ - 1 ≤ 1133 / 1000) (hlζ : l * ζ ≤ 101 / 1000) (hlζ0 : 0 ≤ l * ζ)
    (hδB : δ ≤ 54 / 1000 * B0) (ht0 : 49 / 100 ≤ t0) (hBt : B0 * t0 ≤ 531 / 1000) :
    827 / 1000 ≤ (1 - δ + h * (w - x)) - (w + (l * x - f)) ∧
      t0 * (1 - (1 - δ + h * (w - x))) ≤ 63 / 1000 := by
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hη0 : 0 ≤ ζ - 1 := by linarith only [hζ1]
  have hhη : h * (ζ - 1) ≤ 1133 / 1000 := by nlinarith only [h1, h0, hη]
  have hhη0 : 0 ≤ h * (ζ - 1) := by positivity
  constructor
  · have e : (1 - δ + h * (w - x)) - (w + (l * x - f)) = B0 * (1 - T * (1 + h * (ζ - 1) + l * ζ)) := by
      rw [hx, hw]; linear_combination (-1 : ℝ) * hBdef
    rw [e]
    have hB : 948 / 1000 ≤ B0 := by nlinarith only [hδ, hf, hBdef, hδB]
    have h2 : T * (1 + h * (ζ - 1) + l * ζ) ≤ 564 / 10000 * (2234 / 1000) := by
      have : 1 + h * (ζ - 1) + l * ζ ≤ 2234 / 1000 := by linarith
      nlinarith only [hT, hT0, hlζ, hhη]
    nlinarith only [hδ, hf, hBdef, hδB, hB0, h2]
  · have e : t0 * (1 - (1 - δ + h * (w - x))) = t0 * δ + (B0 * t0) * (h * (ζ - 1) * T) := by
      rw [hx, hw]; ring
    rw [e]
    have e1 : t0 * δ ≤ t0 * (54 / 1000 * B0) := mul_le_mul_of_nonneg_left hδB (by linarith)
    have e2 : h * (ζ - 1) * T ≤ 1133 / 1000 * (564 / 10000) := by nlinarith only [hT, hT0, hhη]
    have e3 : (B0 * t0) * (h * (ζ - 1) * T) ≤ (B0 * t0) * (1133 / 1000 * (564 / 10000)) :=
      mul_le_mul_of_nonneg_left e2 (by nlinarith only [hδ, hδB, hB0, ht0])
    nlinarith only [h0, h1, hBt, e1, e3]


private theorem L_rYp (N M x w l r f J : ℝ) (hx : 0 < x) (hw : 0 < w) (hl : 0 < l) (hr : 0 < r) (hJ : 0 < J)
    (hNp : 0 < N - x ^ 2)
    (hXQ : r * (l + r) * N + (-r * (1 + f - J) + (l + r) * J) * x - J * (1 + f - J) ≤ 0)
    (hYQP : -(l + r) * M + (1 + f - J) * w ≤ 0) (hQZ : r * x + J ≤ w) : r * (N - x ^ 2) ≤ M - x * w := by
  have h1 : r * (l + r) * (N - x ^ 2) ≤ (r * x + J) * (1 + f - J - (l + r) * x) := by linarith only [hXQ]
  have hE : 0 < 1 + f - J - (l + r) * x := by
    by_contra hc
    push Not at hc
    have h3 : 0 < r * (l + r) * (N - x ^ 2) := by positivity
    linarith only [mul_nonneg (by positivity : (0:ℝ) ≤ r * x + J) (neg_nonneg.2 hc), hXQ, h3, hr,
      hx, hJ, hc]
  have h2 : w * (1 + f - J - (l + r) * x) ≤ (l + r) * (M - x * w) := by linarith only [hYQP]
  have h3 : (r * x + J) * (1 + f - J - (l + r) * x) ≤ w * (1 + f - J - (l + r) * x) :=
    mul_le_mul_of_nonneg_right hQZ hE.le
  have h4 : (l + r) * (r * (N - x ^ 2)) ≤ (l + r) * (M - x * w) := by linarith only [hXQ, hYQP, h3]
  exact le_of_mul_le_mul_left h4 (by positivity)

private theorem L_B0 (B0 δ f x w T ζ l : ℝ) (hB0 : 0 < B0) (hδ : 0 < δ) (hBdef : B0 = 1 - δ + f)
    (hw : w = T * B0) (hx : x = ζ * w) (hlζ : l * ζ ≤ 101 / 1000) (hlζ0 : 0 ≤ l * ζ) (hT0 : 0 ≤ T)
    (hT : T ≤ 564 / 10000) : B0 ≤ 10058 / 10000 * (1 - (l * x - f)) := by
  have h1 : l * ζ * T ≤ 57 / 10000 := by nlinarith only [hT, hlζ, hT0]
  have e : 1 - (l * x - f) = B0 + δ - (l * ζ * T) * B0 := by
    rw [hx, hw]; linear_combination (-1 : ℝ) * hBdef
  rw [e]
  nlinarith only [mul_le_mul_of_nonneg_right h1 hB0.le, hB0, hδ, h1]

private theorem L_Np (N Np p y w x : ℝ) (hNp : Np = N - x ^ 2) (hw2 : w ^ 2 = p * y * N) (hw : 0 < w) (hwx : w ≤ x)
    (hp : p < 325 / 10000) (hp0 : 0 < p) (hy : 469 / 1000 < y) (hN : 0 < N) :
    Np ≤ (10093 / 10000) ^ 2 * (1 - p) * N := by
  have h1 : w ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hw.le hwx 2
  have h2 : (1 - p * y) ≤ (10093 / 10000) ^ 2 * (1 - p) := by nlinarith only [hp, hp0, hy]
  nlinarith only [mul_le_mul_of_nonneg_right h2 hN.le, hNp, hw2, h1, h2, hN]

private theorem L_fin (B0 n1 σ Bnd y : ℝ) (hn1 : 0 < n1) (hσ0 : 0 ≤ σ) (hBnd : 0 ≤ Bnd)
    (hB : B0 ≤ 10058 / 10000 * n1) (hR : 1016 / 1000 * σ * Bnd ≤ 543 / 1000 * y) :
    10093 / 10000 * B0 * σ * Bnd ≤ 543 / 1000 * y * n1 := by
  have h0 : 0 ≤ σ * Bnd := mul_nonneg hσ0 hBnd
  have h1 : B0 * (σ * Bnd) ≤ 10058 / 10000 * n1 * (σ * Bnd) := mul_le_mul_of_nonneg_right hB h0
  nlinarith only [mul_le_mul_of_nonneg_right hR hn1.le, h1, hR, hn1, h0]


private theorem L_m (k th m : ℝ) (hm : m = k * th) (hk : 949 / 1000 < k) (hth : 38 / 100 < th) : 36 / 100 < m := by
  rw [hm]; nlinarith only [mul_lt_mul'' hk hth (by norm_num) (by norm_num), hk, hth]

private theorem L_q (m z q : ℝ) (hq : q = m * (1 - z)) (hm : 36 / 100 < m) (hz : z ≤ 1 / 10) : 324 / 1000 < q := by
  rw [hq]; nlinarith only [hm, hz]

private theorem L_Mx (M N x w : ℝ) (hx : 0 < x) (h1 : (M - x * w) * N ≤ M * (N - x ^ 2)) : M * x ≤ w * N := by
  by_contra hc
  push Not at hc
  nlinarith [mul_lt_mul_of_pos_left hc hx]

private theorem L_lz (l y ζ : ℝ) (hy : 0 < y) (hζ0 : 0 ≤ ζ) (hly : l ≤ 101 / 1000 * y) (hyζ : y * ζ ≤ 1) :
    l * ζ ≤ 101 / 1000 := by nlinarith only [mul_le_mul_of_nonneg_right hly hζ0, hyζ, hly, hζ0]

private theorem L_sS (σ s y : ℝ) (hy : 469 / 1000 < y) (hX : σ ^ 2 * s ^ 2 * y ≤ 1065 / 10000) :
    σ * s ≤ 4766 / 10000 := by
  apply sq_le_of _ _ (by norm_num)
  by_contra hc
  push Not at hc
  have e : (σ * s) ^ 2 = σ ^ 2 * s ^ 2 := by ring
  nlinarith only [mul_lt_mul_of_pos_right hc (show 0 < y by linarith), hy, hX, hc]

open Par
variable {P : Par}

private theorem L_B1 (B1 y : ℝ) (h : B1 * y = 1 - y) (hy : 469 / 1000 < y) (hy1 : y < 1) : B1 ≤ 1133 / 1000 := by
  by_contra hc
  push Not at hc
  nlinarith only [mul_lt_mul_of_pos_right hc (show 0 < y by linarith), hy, hy1, h, hc]

private theorem Ivec_le (hl0 : 0 < P.l) (ht0p : 0 < P.t0) (hYp0 : 0 < P.Yp) (hYp1 : P.Yp < 1) (hh0 : 0 < P.h)
    (hδ0 : 0 < P.δ) (hwx : P.w ≤ P.x) (hk1 : P.k < 1) (hq0 : 0 < P.q)
    (hAZ : P.k * P.w - P.q * P.x - P.f < P.w + P.nu) (hrYp : P.r ≤ P.Yp)
    (hQZ : P.r * P.x + P.J ≤ P.w) (hnudef : P.nu = P.l * P.x - P.f) (hw : 0 < P.w) (hnu : P.nu < 0)
    (hAY : 0 < P.k * P.w - P.q * P.x - P.f) :
    ∀ i, P.Ivec i ≤ max P.t0 (P.Yp + P.l + P.t0 * (P.w + P.nu)) := by
  have hOY : 1 - P.δ + P.h * (P.w - P.x) ≤ 1 := by linarith only [mul_nonneg hh0.le (sub_nonneg.2 hwx), hδ0, hh0, hwx]
  have u0 : P.h * (P.Yp - 1) + P.t0 * (1 - P.δ + P.h * (P.w - P.x)) ≤ max P.t0 (P.Yp + P.l + P.t0 * (P.w + P.nu)) := by
    apply le_max_of_le_left
    linarith only [mul_le_mul_of_nonneg_left hOY ht0p.le, mul_pos hh0 (sub_pos.2 hYp1), hOY, ht0p,
      hh0, hYp1]
  have u1 : (0:ℝ) ≤ max P.t0 (P.Yp + P.l + P.t0 * (P.w + P.nu)) := le_max_of_le_left ht0p.le
  have u2 : P.k * P.Yp - P.q + P.t0 * (P.k * P.w - P.q * P.x - P.f) ≤ max P.t0 (P.Yp + P.l + P.t0 * (P.w + P.nu)) := by
    apply le_max_of_le_right
    linarith only [mul_le_mul_of_nonneg_left hAZ.le ht0p.le, mul_pos hYp0 (sub_pos.2 hk1), hl0,
      hq0, hAZ, ht0p, hYp0, hk1]
  have u3 : P.Yp + P.l + P.t0 * (P.w + P.nu) ≤ max P.t0 (P.Yp + P.l + P.t0 * (P.w + P.nu)) := le_max_right _ _
  have u4 : P.l + P.t0 * P.nu ≤ max P.t0 (P.Yp + P.l + P.t0 * (P.w + P.nu)) := by
    apply le_max_of_le_right
    linarith only [mul_pos ht0p hw, hYp0, ht0p, hw]
  have u5 : P.t0 ≤ max P.t0 (P.Yp + P.l + P.t0 * (P.w + P.nu)) := le_max_left _ _
  have u6 : P.l + P.r + P.t0 * ((P.l + P.r) * P.x + P.J - P.f) ≤ max P.t0 (P.Yp + P.l + P.t0 * (P.w + P.nu)) := by
    apply le_max_of_le_right
    have : (P.l + P.r) * P.x + P.J - P.f ≤ P.w + P.nu := by rw [hnudef]; linarith only [hQZ]
    linarith only [mul_le_mul_of_nonneg_left this ht0p.le, hrYp, this, ht0p]
  intro i
  fin_cases i
  exacts [u0, u1, u2, u3, u4, u5, u6]

private theorem Ivec_ge (hl0 : 0 < P.l) (ht0p : 0 < P.t0) (hYp0 : 0 < P.Yp) (hr0 : 0 < P.r) (hJ : 0 < P.J)
    (hx : 0 < P.x) (hnu : P.nu < 0) (hnudef : P.nu = P.l * P.x - P.f) (h26 : P.q < P.k * P.Yp)
    (hAY : 0 < P.k * P.w - P.q * P.x - P.f) (hAZ : P.k * P.w - P.q * P.x - P.f < P.w + P.nu) :
    ∀ i, min (P.t0 * P.nu) (P.h * (P.Yp - 1) + P.t0 * (1 - P.δ + P.h * (P.w - P.x))) ≤ P.Ivec i := by
  have tn : P.t0 * P.nu < 0 := mul_neg_of_pos_of_neg ht0p hnu
  have hwn : 0 < P.w + P.nu := by linarith
  have d0 : min (P.t0 * P.nu) (P.h * (P.Yp - 1) + P.t0 * (1 - P.δ + P.h * (P.w - P.x))) ≤
      P.h * (P.Yp - 1) + P.t0 * (1 - P.δ + P.h * (P.w - P.x)) := min_le_right _ _
  have d1 : min (P.t0 * P.nu) (P.h * (P.Yp - 1) + P.t0 * (1 - P.δ + P.h * (P.w - P.x))) ≤ 0 :=
    (min_le_left _ _).trans tn.le
  have d2 : min (P.t0 * P.nu) (P.h * (P.Yp - 1) + P.t0 * (1 - P.δ + P.h * (P.w - P.x))) ≤
      P.k * P.Yp - P.q + P.t0 * (P.k * P.w - P.q * P.x - P.f) := by
    refine (min_le_left _ _).trans ?_
    linarith only [mul_pos ht0p hAY, h26, tn, ht0p, hAY]
  have d3 : min (P.t0 * P.nu) (P.h * (P.Yp - 1) + P.t0 * (1 - P.δ + P.h * (P.w - P.x))) ≤
      P.Yp + P.l + P.t0 * (P.w + P.nu) := by
    refine (min_le_left _ _).trans ?_
    linarith only [mul_pos ht0p hwn, hl0, hYp0, tn, ht0p, hwn]
  have d4 : min (P.t0 * P.nu) (P.h * (P.Yp - 1) + P.t0 * (1 - P.δ + P.h * (P.w - P.x))) ≤ P.l + P.t0 * P.nu :=
    (min_le_left _ _).trans (by linarith)
  have d5 : min (P.t0 * P.nu) (P.h * (P.Yp - 1) + P.t0 * (1 - P.δ + P.h * (P.w - P.x))) ≤ P.t0 :=
    (min_le_left _ _).trans (by linarith)
  have d6 : min (P.t0 * P.nu) (P.h * (P.Yp - 1) + P.t0 * (1 - P.δ + P.h * (P.w - P.x))) ≤
      P.l + P.r + P.t0 * ((P.l + P.r) * P.x + P.J - P.f) := by
    refine (min_le_left _ _).trans ?_
    have : P.nu ≤ (P.l + P.r) * P.x + P.J - P.f := by rw [hnudef]; linarith only [mul_pos hr0 hx, hJ, hr0, hx]
    linarith only [mul_le_mul_of_nonneg_left this ht0p.le, hl0, hr0, this, ht0p]
  intro i
  fin_cases i
  exacts [d0, d1, d2, d3, d4, d5, d6]


private theorem rYp (H : Hyp P) : P.r ≤ P.Yp := by
  have hx := Stub.x_pos H
  have hw := Stub.w_pos H
  have hJ := Stub.J_pos H
  obtain ⟨hNp, -, -⟩ := Stub.transv_pos H
  have h1 := H.hXQ
  have h2 := H.hYQP
  simp only [Par.gram, Par.Xv, Par.Qv, Par.Yv, Par.Pv, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1 h2
  have key := L_rYp P.N P.M P.x P.w P.l P.r P.f P.J hx hw H.hl0 H.hr0 hJ hNp (by linarith only [h1])
    (by linarith only [h2]) H.hQZ
  unfold Par.Yp
  rw [le_div_iff₀ hNp]
  exact key

private theorem needle_inner (H : Hyp P) (hz : P.z ≤ 1 / 10) :
    Real.sqrt (P.Np / (1 + P.t0 ^ 2 * P.Np)) *
      (Finset.univ.sup' Finset.univ_nonempty P.Ivec - Finset.univ.inf' Finset.univ_nonempty P.Ivec)
      ≤ (543 / 1000) * P.y * P.rhoLo := by
  have hx := Stub.x_pos H
  have hw := Stub.w_pos H
  have hB0 := Stub.B0_pos H
  have hM := Stub.M_pos H
  have hN := H.hN0
  have hJ := Stub.J_pos H
  obtain ⟨hNp, hMp, hpζ⟩ := Stub.transv_pos H
  have hy1 := Stub.y_lt1 H
  obtain ⟨hlm, hmk, hD0, hDk⟩ := Stub.lm_k H
  have hT := Stub3.a_T H hz
  obtain ⟨hn, hk, hy⟩ := Stub3.a_n H hz
  have hth := Stub3.a_th H hz
  obtain ⟨hly', -⟩ := Stub3.a_ratio H hz
  have hpb := Stub3.a_p H hz
  obtain ⟨hYp0, hYp1⟩ := Stub3.a_Yp H hz
  have h26 := Stub3.a_26 H hz
  obtain ⟨hnu, hAY, hAZ, hZw⟩ := Stub3.a_27 H hz
  have hζ1 := Stub.zeta_ge1 H
  obtain ⟨hp0, hp1⟩ := Stub2.p_lt1 H hz
  have ht0pos := Stub2.t0_pos H hz
  have hl0 := H.hl0
  have hh0 := H.hh0
  have hhk := H.hhk
  have hk1 := H.hk1
  have hδ0 := H.hδ0
  have hf0 := H.hf0
  have hr0 := H.hr0
  have hwx := H.hwx
  have hQZ := H.hQZ
  have hz0 : 0 < P.z := by unfold Par.z; have := H.hg1; positivity
  have hy0 : 0 < P.y := by linarith only [hz, hy, hpb, hp0]
  have hM' : P.M ≠ 0 := hM.ne'
  have hN' : P.N ≠ 0 := hN.ne'
  have hw' : P.w ≠ 0 := hw.ne'
  have hB0' : P.B0 ≠ 0 := hB0.ne'
  have hk0 : 0 < P.k := by linarith only [hz, hk, hpb, hp0]
  have hMy : P.M = P.y * P.N := by unfold Par.y; field_simp
  have hxζ : P.x = P.zeta * P.w := by unfold Par.zeta; field_simp
  have hwT : P.w = P.T * P.B0 := by unfold Par.T; field_simp
  have hw2 : P.w ^ 2 = P.p * P.y * P.N := by unfold Par.p Par.y; field_simp
  have hnudef : P.nu = P.l * P.x - P.f := rfl
  have hBdef : P.B0 = 1 - P.δ + P.f := rfl
  have hg0 : P.g ≠ 0 := by have := H.hg1; positivity
  have hl_m : P.l = P.m * P.z := by unfold Par.m Par.z; field_simp
  have hm_k : P.m = P.k * P.th := by unfold Par.th; field_simp
  have hq_def : P.q = P.m - P.l := rfl
  have hmlb : 36 / 100 < P.m := L_m P.k P.th P.m hm_k hk hth
  have hlz : 36 / 100 * P.z ≤ P.l := by
    rw [hl_m]; exact mul_le_mul_of_nonneg_right hmlb.le hz0.le
  have hq324 : 324 / 1000 < P.q := by
    have : P.q = P.m * (1 - P.z) := by rw [hq_def, hl_m]; ring
    exact L_q P.m P.z P.q this hmlb hz
  have hl101 : P.l ≤ 101 / 1000 * P.y := by
    have := (div_lt_iff₀ hy0).1 hly'
    linarith only [this]
  have hYle : P.Yp ≤ P.y := by linarith only [hYp0]
  have hYp_pos : 0 < P.Yp := by unfold Par.Yp; exact div_pos hMp hNp
  have hyζ : P.y * P.zeta ≤ 1 := by
    have h1 : P.Yp ≤ P.y := hYle
    unfold Par.Yp Par.y at h1
    rw [div_le_div_iff₀ hNp hN] at h1
    unfold Par.Mp Par.Np at h1
    have h2 : P.M * P.x ≤ P.w * P.N := L_Mx P.M P.N P.x P.w hx h1
    unfold Par.y Par.zeta
    rw [div_mul_div_comm, div_le_one (by positivity)]
    linarith only [h2]
  have hζ0 : 0 ≤ P.zeta := by linarith only [hz, hpb, hζ1, hp0]
  have hlζ : P.l * P.zeta ≤ 101 / 1000 := L_lz P.l P.y P.zeta hy0 hζ0 hl101 hyζ
  have hlζ0 : 0 ≤ P.l * P.zeta := by positivity
  -- sigma
  have hTpos : 0 < P.T := by unfold Par.T; exact div_pos hw hB0
  have hvpos : 0 < P.v := by unfold Par.v; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = P.T / P.v := ⟨_, rfl⟩
  have hr0' : 0 ≤ r := by rw [hr]; positivity
  have heq15 := (Stub.eq15 H).2
  have hS : P.S = 1 + P.l := rfl
  rw [hS, ← hr] at heq15
  have hrS := L_sig r P.y P.l P.k hr0' hy hl0 hl101 hk heq15
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = Real.sqrt (r / P.y) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσdef]; exact Real.sqrt_nonneg _
  have hσsq : σ ^ 2 = r / P.y := by rw [hσdef]; exact Real.sq_sqrt (by positivity)
  have hσ : σ ^ 2 * (1 + P.l) ^ 2 * P.y ≤ 1065 / 10000 := by
    rw [hσsq]
    have : r / P.y * (1 + P.l) ^ 2 * P.y = r * (1 + P.l) ^ 2 := by field_simp
    rw [this]; exact hrS
  have hσS : σ * (1 + P.l) ≤ 4766 / 10000 := L_sS σ (1 + P.l) P.y hy hσ
  have hσ1 : σ ≤ 4766 / 10000 := by have := mul_nonneg hσ0 hl0.le; linarith only [hσS, this]
  have hh1 : P.h < 1 := by linarith only [hhk, hk1]
  have hhσ : P.h * σ ≤ 36 / 100 := by
    apply sq_le_of _ _ (by norm_num)
    have h18 := L_h r P.y P.l P.h hr0' hy hy1 hl0 hl101 hrS hh0.le hh1 (by
      intro hc
      have := Stub.eq18 H hc
      rw [hS, mul_div_assoc, ← hr] at this
      have h3 : P.h ^ 2 * r ≤ 4 * P.l / (3 * (1 + P.l)) := this
      rw [le_div_iff₀ (by positivity)] at h3
      exact h3)
    have : (P.h * σ) ^ 2 = P.h ^ 2 * (r / P.y) := by rw [mul_pow, hσsq]
    rw [this]; linarith only [h18]
  have hNσ : P.N = P.B0 ^ 2 * σ ^ 2 := by
    rw [hσsq, hr]; unfold Par.T Par.v Par.y; field_simp
  -- Np bound
  have hNpb : P.Np ≤ (10093 / 10000) ^ 2 * (1 - P.p) * (P.B0 ^ 2 * σ ^ 2) := by
    rw [← hNσ]
    exact L_Np P.N P.Np P.p P.y P.w P.x rfl hw2 hw hwx (by linarith only [hz, hpb]) hp0 hy hN
  -- B0 vs 1 - nu
  have hB0le : P.B0 ≤ 10058 / 10000 * (1 - P.nu) := by
    rw [hnudef]
    exact L_B0 P.B0 P.δ P.f P.x P.w P.T P.zeta P.l hB0 hδ0 hBdef hwT hxζ hlζ hlζ0 hTpos.le (by linarith only [hz, hT])
  -- Bt
  have hBt := L_Bt P.B0 P.δ P.f P.x P.w P.T P.zeta P.q P.k P.l P.z P.y P.t0 hB0 hδ0 hBdef hwT hxζ hζ1 hyζ hy
    (by linarith only [hAY]) hq324 hk1 hTpos.le hT hz0 hz hlz rfl ht0pos
  -- delta
  have hB1y : P.B1 * P.y = 1 - P.y := by unfold Par.B1 Par.j Par.y; field_simp
  have hη0 : 0 ≤ P.eta := by unfold Par.eta; linarith only [hζ1]
  have hδB : P.δ ≤ 54 / 1000 * P.B0 :=
    L_delta P.δ P.h P.tau P.B0 P.alpha P.l P.B1 P.y P.eta P.p P.zeta rfl hh0 hh1 hδ0 hB0
      (Stub.alpha_DG H) (Stub.alpha_up H) hη0 hp0.le hlζ0 hB1y hy hy1 hl0 hl101
  have hηB : P.zeta - 1 ≤ 1133 / 1000 := by
    have h1 := Stub.zeta_lt_j H
    have h2 : P.j - 1 = P.B1 := rfl
    have h3 : P.B1 ≤ 1133 / 1000 := L_B1 P.B1 P.y hB1y hy hy1
    linarith only [h1, h2, h3]
  have ht0ge : 49 / 100 ≤ P.t0 := by
    show 49 / 100 ≤ (49 / 100) / (1 - 49 / 100 * P.x)
    rw [le_div_iff₀ ht0pos]; linarith only [hnu, hAY, hAZ, hwx]
  have ht0p : 0 < P.t0 := by linarith only [ht0ge]
  obtain ⟨hOZ, ht1⟩ := L_OY P.B0 P.δ P.f P.x P.w P.T P.zeta P.h P.l P.t0 hB0 hδ0 hf0 hBdef hwT hxζ hTpos.le
    (by linarith only [hz, hT]) hh0 hh1 hζ1 hηB hlζ hlζ0 hδB ht0ge hBt.2
  -- bounds on the seven values
  have hq0 : 0 < P.q := by linarith only [hlm, hq_def]
  have hYp1' : P.Yp < 1 := by linarith only [hYle, hy1, hYp0]
  have hAZ' : P.k * P.w - P.q * P.x - P.f < P.w + P.nu := hAZ
  have hrYp := rYp H
  have hnudef' : P.nu = P.l * P.x - P.f := rfl
  have hIle := Ivec_le (P := P) hl0 ht0p hYp_pos hYp1' hh0 hδ0 hwx hk1 hq0 hAZ' hrYp hQZ hnudef' hw hnu hAY
  have hIge := Ivec_ge (P := P) hl0 ht0p hYp_pos hr0 hJ hx hnu hnudef' h26 hAY hAZ'
  have hSup : Finset.univ.sup' Finset.univ_nonempty P.Ivec ≤ max P.t0 (P.Yp + P.l + P.t0 * (P.w + P.nu)) :=
    Finset.sup'_le _ _ (fun i _ => hIle i)
  have hInf : min (P.t0 * P.nu) (P.h * (P.Yp - 1) + P.t0 * (1 - P.δ + P.h * (P.w - P.x))) ≤
      Finset.univ.inf' Finset.univ_nonempty P.Ivec := Finset.le_inf' _ _ (fun i _ => hIge i)
  have hYpA : P.y - P.Yp ≤ 88 / 10000 := by linarith only [hz, hYp1]
  have hn1 : 0 < 1 - P.nu := by linarith only [hnu]
  have hp1' : 0 ≤ 1 - P.p := by linarith only [hz, hpb]
  -- the sqrt factor
  have hsle : Real.sqrt (P.Np / (1 + P.t0 ^ 2 * P.Np)) ≤ 10093 / 10000 * P.B0 * σ * Real.sqrt (1 - P.p) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : P.Np / (1 + P.t0 ^ 2 * P.Np) ≤ P.Np :=
      div_le_self hNp.le (by have := mul_nonneg (sq_nonneg P.t0) hNp.le; linarith only [this])
    have h2 : (10093 / 10000 * P.B0 * σ * Real.sqrt (1 - P.p)) ^ 2 = (10093 / 10000) ^ 2 * (1 - P.p) * (P.B0 ^ 2 * σ ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hp1']; ring
    rw [h2]; exact h1.trans hNpb
  have hcase : ∀ Δ Bnd : ℝ, Δ ≤ Bnd → 0 ≤ Bnd → 10093 / 10000 * P.B0 * σ * Bnd ≤ 543 / 1000 * P.y * (1 - P.nu) →
      Real.sqrt (P.Np / (1 + P.t0 ^ 2 * P.Np)) * Δ ≤ 543 / 1000 * P.y * P.rhoLo := by
    intro Δ Bnd hΔ hB hR
    have hs0 := Real.sqrt_nonneg (P.Np / (1 + P.t0 ^ 2 * P.Np))
    have hs1 := Real.sqrt_nonneg (1 - P.p)
    calc Real.sqrt (P.Np / (1 + P.t0 ^ 2 * P.Np)) * Δ ≤ Real.sqrt (P.Np / (1 + P.t0 ^ 2 * P.Np)) * Bnd :=
          mul_le_mul_of_nonneg_left hΔ hs0
      _ ≤ (10093 / 10000 * P.B0 * σ * Real.sqrt (1 - P.p)) * Bnd := mul_le_mul_of_nonneg_right hsle hB
      _ = (10093 / 10000 * P.B0 * σ * Bnd) * Real.sqrt (1 - P.p) := by ring
      _ ≤ (543 / 1000 * P.y * (1 - P.nu)) * Real.sqrt (1 - P.p) := mul_le_mul_of_nonneg_right hR hs1
      _ = 543 / 1000 * P.y * P.rhoLo := by unfold Par.rhoLo; ring
  have hT' : P.T ≤ 564 / 10000 := by linarith only [hz, hT]
  have hBtT : (P.B0 * P.t0) * P.T ≤ 29 / 1000 * (1 + P.l) := by
    have := mul_le_mul hBt.1 hT' hTpos.le (by positivity)
    linarith only [hpb, hp0, hlz, this]
  have hBt0 : 0 ≤ P.B0 * P.t0 := mul_nonneg hB0.le ht0p.le
  have hΔ := sub_le_sub hSup hInf
  rcases le_total P.t0 (P.Yp + P.l + P.t0 * (P.w + P.nu)) with hu | hu <;>
    rcases le_total (P.t0 * P.nu) (P.h * (P.Yp - 1) + P.t0 * (1 - P.δ + P.h * (P.w - P.x))) with hl | hl
  · -- case (b)
    rw [max_eq_right hu, min_eq_left hl] at hΔ
    have e : P.t0 * P.w = (P.B0 * P.t0) * P.T := by rw [hwT]; ring
    have hB : 0 ≤ P.y + P.l + (P.B0 * P.t0) * P.T := by positivity
    refine hcase _ (P.y + P.l + (P.B0 * P.t0) * P.T) (by linarith only [hYp0, hΔ, e]) hB ?_
    exact L_fin _ _ _ _ _ hn1 hσ0 hB hB0le (R_b P.y P.l σ _ hy hy1 hl0 hl101 hσ0 hσ (mul_nonneg hBt0 hTpos.le) hBtT)
  · -- case (d)
    rw [max_eq_right hu, min_eq_right hl] at hΔ
    have hB : 0 ≤ P.h * (1 - P.Yp) + (P.y + P.l - 405 / 1000) := by
      have := mul_pos hh0 (sub_pos.2 hYp1'); linarith only [hy, hpb, hp0, hlz, this]
    rw [← hnudef'] at hOZ
    have hm := mul_le_mul ht0ge hOZ (by norm_num) ht0p.le
    refine hcase _ (P.h * (1 - P.Yp) + (P.y + P.l - 405 / 1000)) (by linarith only [hz, hpb, hYp0, hp0, hΔ, hm]) hB ?_
    exact L_fin _ _ _ _ _ hn1 hσ0 hB hB0le (R_d P.y P.l P.Yp P.h σ hy hy1 hl0 hl101 hYpA hYle hσ0 hσS hh0.le hhσ)
  · -- case (a)
    rw [max_eq_left hu, min_eq_left hl] at hΔ
    have hB : 0 ≤ P.t0 * (1 - P.nu) := by positivity
    refine hcase _ (P.t0 * (1 - P.nu)) (by linarith only [hΔ]) hB ?_
    have ra := R_a P.y P.l σ (P.B0 * P.t0) hy hy1 hl0 hl101 hσ0 hσ hBt0 hBt.1
    calc 10093 / 10000 * P.B0 * σ * (P.t0 * (1 - P.nu)) = (10093 / 10000 * σ * (P.B0 * P.t0)) * (1 - P.nu) := by ring
      _ ≤ (543 / 1000 * P.y) * (1 - P.nu) := mul_le_mul_of_nonneg_right ra hn1.le
  · -- case (c)
    rw [max_eq_left hu, min_eq_right hl] at hΔ
    have hB : 0 ≤ P.h * (1 - P.Yp) + 63 / 1000 := by
      have := mul_pos hh0 (sub_pos.2 hYp1'); linarith only [this]
    refine hcase _ (P.h * (1 - P.Yp) + 63 / 1000) (by linarith only [ht1, hΔ]) hB ?_
    exact L_fin _ _ _ _ _ hn1 hσ0 hB hB0le (R_c P.y P.Yp P.h σ hy hy1 hYpA hYle hσ0 hσ1 hh0.le hhσ)



end G10.P_S7b

alias G10.Stub2.needle_inner := G10.P_S7b.needle_inner
