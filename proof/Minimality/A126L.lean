module

public import Minimality.A103e

@[expose] public section

set_option autoImplicit false

namespace Minimality.A117N

/-- normalised inner product, `G11 = 1`, `Gm 0 1 = -i`, `Gm 0 2 = -j`, `Gm 1 2 = -k` -/
def ipn (g i j k y a0 a1 a2 b0 b1 b2 : ℝ) : ℝ :=
  a0 * b0 * g - (a0 * b1 + a1 * b0) * i - (a0 * b2 + a2 * b0) * j + a1 * b1
    - (a1 * b2 + a2 * b1) * k + a2 * b2 * y

/-- the identity behind A117 (6) -/
theorem idZ (g i j k y p q r δ : ℝ) :
    (1 - r) * ((r * y - p * g + (1 - q) * (k - i) + (r - p) * j) - q)
      + ipn g i j k y (p - 1) q r p q (r - 1)
    = (1 - p + (1 - r)) * ((1 + i) * ((q + r - 1) - δ) - p * (g + i) - (k - j) * δ)
      + ((q + r - 1) * (p + (q + r - 1) - 1) + ((1 - r) ^ 2 - p * (p - (1 - q))) * i
        - r * (p * j + (q + r - 1) * k) + (1 - r) ^ 2 * (k - j)
        + (1 - p + (1 - r)) * (1 + i + (k - j)) * δ) := by
  unfold ipn; ring

set_option maxHeartbeats 1000000 in
/-- A117 (7): `Z > q` when `e <= q` -/
theorem Z117 {g i j k y p q r d e f δ μ : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hjk : j < k)
    (hW : 0 < g - i ^ 2) (hY : 0 < y - k ^ 2) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q ≤ 1)
    (hr0 : 0 < r) (hr1 : r < 1) (hf0 : 0 < f) (hd0 : 0 < d) (heq : e ≤ q)
    (hn : 1 < p + (q + r - 1))
    (hμ : μ * (g - i ^ 2) = (1 + i) * j + (g + i) * k)
    (hsh : r * μ < p + (q + r - 1) - 1)
    (hA : p * (g + i) ≤ (1 + i) * ((q + r - 1) - δ) - (k - j) * δ)
    (hδ : δ * (d + e + f - 1) = (p + (q + r - 1)) * f) (hde : 1 < d + e)
    (hB5 : (1 - e - f) * (y - k ^ 2) + d * ((y + k) * i + (1 + k) * j) ≤ 0)
    (hG : ipn g i j k y (p - 1) q r p q (r - 1) ≤ 0) :
    q < r * y - p * g + (1 - q) * (k - i) + (r - p) * j := by
  have hd2 : 0 < d + e + f - 1 := by linarith
  have hδ0 : 0 < δ := by
    have : 0 < δ * (d + e + f - 1) := by rw [hδ]; exact mul_pos (by linarith) hf0
    exact pos_of_mul_pos_left this hd2.le
  have hkj : 0 < k - j := by linarith
  have hK1 : p * (g - i ^ 2) ≤ (1 + i) * ((q + r - 1) - p * i) := by
    linarith only [hA, mul_nonneg hδ0.le hkj.le, mul_nonneg hδ0.le hi, hδ0]
  have hKpi : 0 < (q + r - 1) - p * i := by
    have h1 : 0 < (1 + i) * ((q + r - 1) - p * i) := lt_of_lt_of_le (mul_pos hp0 hW) hK1
    exact pos_of_mul_pos_right h1 (by linarith)
  have hmuK : p * j + (q + r - 1) * k ≤ μ * ((q + r - 1) - p * i) := by
    have key : (g - i ^ 2) * (μ * ((q + r - 1) - p * i) - (p * j + (q + r - 1) * k)) =
        (j + i * k) * ((1 + i) * (q + r - 1) - p * (g + i)) := by
      linear_combination ((q + r - 1) - p * i) * hμ
    have h0 : 0 ≤ (j + i * k) * ((1 + i) * (q + r - 1) - p * (g + i)) :=
      mul_nonneg (add_nonneg hj (mul_nonneg hi (hj.trans hjk.le)))
        (by linarith only [hA, mul_nonneg hδ0.le hkj.le, mul_nonneg hδ0.le hi, hδ0])
    rw [← key] at h0
    have := nonneg_of_mul_nonneg_right h0 hW
    linarith
  have s3 : r * (p * j + (q + r - 1) * k) < (p + (q + r - 1) - 1) * ((q + r - 1) - p * i) := by
    have a1 : r * (p * j + (q + r - 1) * k) ≤ r * (μ * ((q + r - 1) - p * i)) :=
      mul_le_mul_of_nonneg_left hmuK hr0.le
    have a2 := mul_lt_mul_of_pos_right hsh hKpi
    linarith
  have hfd : d * i ≤ f := by
    have h1 : d * i * (y - k ^ 2) ≤ f * (y - k ^ 2) := by
      linarith only [hB5, mul_nonneg hd0.le (mul_nonneg hi (by linarith only [hj, hjk, sq_nonneg k] : 0 ≤ k + k ^ 2)),
        mul_nonneg hd0.le (mul_nonneg hj (by linarith : (0:ℝ) ≤ 1 + k)), mul_nonneg (by linarith : 0 ≤ 1 - e) hY.le]
    exact le_of_mul_le_mul_right h1 hY
  have hδi : (p + (q + r - 1)) * i ≤ δ * (1 + i) := by
    have h1 : (p + (q + r - 1)) * f ≤ δ * (d + f) := by
      rw [← hδ]; linarith only [mul_nonneg hδ0.le (by linarith only [heq, hq1] : 0 ≤ 1 - e)]
    have h2 : (p + (q + r - 1)) * i * (d + f) ≤ δ * (1 + i) * (d + f) := by
      linarith only [mul_le_mul_of_nonneg_left hfd (by linarith only [hn] : 0 ≤ p + (q + r - 1)),
        mul_le_mul_of_nonneg_left h1 (by linarith only [hi] : 0 ≤ 1 + i)]
    exact le_of_mul_le_mul_right h2 (by linarith)
  have key := idZ g i j k y p q r δ
  have s1 : (1 - p + (1 - r)) * ((p + (q + r - 1)) * i) ≤ (1 - p + (1 - r)) * (δ * (1 + i)) :=
    mul_le_mul_of_nonneg_left hδi (by linarith)
  have s2 : (1 - p + (1 - r)) * i ≤ (1 - p + (1 - r)) * ((p + (q + r - 1)) * i) := by
    linarith only [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - p + (1 - r)) hi) (by linarith : 0 ≤ p + (q + r - 1) - 1)]
  have s3' : 0 ≤ i * ((1 - p) + (1 - r) * (1 - p) + (1 - r) ^ 2) := mul_nonneg hi (by linarith only [hp1, sq_nonneg (1 - r), mul_nonneg (sub_nonneg.2 hr1.le) (sub_nonneg.2 hp1.le)])
  have s4 : 0 ≤ (1 - p + (1 - r)) * ((1 + i) * ((q + r - 1) - δ) - p * (g + i) - (k - j) * δ) :=
    mul_nonneg (by linarith) (by linarith)
  have s5 : 0 ≤ (1 - p + (1 - r)) * (k - j) * δ := mul_nonneg (mul_nonneg (by linarith) hkj.le) hδ0.le
  have s6 : 0 ≤ (1 - r) ^ 2 * (k - j) := mul_nonneg (sq_nonneg _) hkj.le
  have hpos : 0 < (1 - r) * ((r * y - p * g + (1 - q) * (k - i) + (r - p) * j) - q) := by
    unfold ipn at key hG
    linarith only [key, s1, s2, s3', s4, s5, s6, s3, hG]
  have := pos_of_mul_pos_right hpos (by linarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- A117 (10): `e(1+u0) <= d`, `d λ <= e v0` when `e <= q` -/
theorem E10_117 {g i j k y p q r d e f u0 v0 : ℝ} (hg : 0 < g) (hi : 0 ≤ i) (hj : 0 ≤ j) (hjk : j < k)
    (hY : 0 < y - k ^ 2) (hΔ : 0 < g * y - j ^ 2) (hq0 : 0 < q) (hq1 : q ≤ 1) (he0 : 0 < e)
    (heq : e ≤ q)
    (hu0 : u0 * (g * y - j ^ 2) = i * y + j * k) (hv0 : v0 * (g * y - j ^ 2) = g * k + i * j)
    (hZ : q < r * y - p * g + (1 - q) * (k - i) + (r - p) * j)
    (hA0 : 0 < p * g + (1 - q) * i - r * j)
    (hP5 : ipn g i j k y (d - 1) e f p (q - 1) r ≤ 0)
    (hcap2 : 1 ≤ d + f - e * (u0 + v0))
    (hB5 : (1 - e - f) * (y - k ^ 2) + d * ((y + k) * i + (1 + k) * j) ≤ 0) :
    e * (1 + u0) ≤ d ∧ d * ((y + k) * i + (1 + k) * j) ≤ e * v0 * (y - k ^ 2) ∧
      f - e * v0 ≤ 1 - q := by
  have hu0' : u0 = (i * y + j * k) / (g * y - j ^ 2) := by rw [eq_div_iff hΔ.ne']; exact hu0
  have hv0' : v0 = (g * k + i * j) / (g * y - j ^ 2) := by rw [eq_div_iff hΔ.ne']; exact hv0
  have hk0 : 0 < k := by linarith
  have hu00 : 0 ≤ u0 := by
    rw [hu0']; exact div_nonneg (by linarith only [mul_nonneg hi (by nlinarith : (0:ℝ) ≤ y), mul_nonneg hj hk0.le]) hΔ.le
  have hv00 : 0 ≤ v0 := by
    rw [hv0']; exact div_nonneg (by linarith only [mul_nonneg hg.le hk0.le, mul_nonneg hi hj]) hΔ.le
  have id8 : ipn g i j k y (d - 1) e f p (q - 1) r =
      ((d - e * u0) + (f - e * v0) - 1) * (p * g + (1 - q) * i - r * j) +
      (f - e * v0) * (r * y - p * g + (1 - q) * (k - i) + (r - p) * j) -
      e * (1 - q) * (1 - u0 * i - v0 * k) := by
    unfold ipn; rw [hu0', hv0']; field_simp; ring
  have hX : 1 - u0 * i - v0 * k ≤ 1 := by linarith only [mul_nonneg hu00 hi, mul_nonneg hv00 hk0.le]
  have hl : 0 ≤ 1 - q := by linarith
  have hDF : 0 ≤ (d - e * u0) + (f - e * v0) - 1 := by linarith
  have hFZ : (f - e * v0) * (r * y - p * g + (1 - q) * (k - i) + (r - p) * j) ≤ e * (1 - q) := by
    rw [id8] at hP5
    linarith [mul_nonneg hDF hA0.le, mul_nonneg (mul_nonneg he0.le hl) (sub_nonneg.2 hX)]
  have hFl : f - e * v0 ≤ 1 - q := by
    have hZ0 : 0 < r * y - p * g + (1 - q) * (k - i) + (r - p) * j := by linarith
    by_contra hc
    push Not at hc
    linarith [mul_lt_mul_of_pos_right hc hZ0, mul_nonneg hl (by linarith : 0 ≤ (r * y - p * g + (1 - q) * (k - i) + (r - p) * j) - q),
      mul_nonneg hl (sub_nonneg.2 heq)]
  refine ⟨by linarith, ?_, hFl⟩
  have h1 : e + f - 1 ≤ e * v0 := by linarith
  linarith [mul_le_mul_of_nonneg_right h1 hY.le]

/-- A117 (15): first rim cut (12), the expanded failed guard, (1) and (5) bound `1 - j0` above. -/
theorem A117L_bound15 {g i j0 k y p q r : ℝ} (hk : 0 < k) (hj1 : j0 ≤ 1)
    (hp : 0 < p) (hr1 : r < 1) (hq : 0 < q) (hb : 0 < q - p * i)
    (h1 : p * (g * k + i * (j0 * k)) ≤ q * (i * k + j0 * k))
    (guard : q ^ 2 - p * (1 - p) * g + (1 - 2 * p) * q * i
      - ((1 - p) * (1 - r) + r * p) * (j0 * k) + ((1 - r) - r) * q * k ≤ r * (1 - r) * y)
    (h12 : (1 - r) * (r * y + (1 - q) * k - p * (j0 * k)) <
      p * (p * g + (1 - q) * i - r * (j0 * k)))
    (h5 : r * k * (p + q) < (q - p * i) * (p + q + r - 2)) :
    (1 - j0) * ((p + q) * (q - p * i)) < p * q * (1 + i) := by
  have s1 : p * g > q ^ 2 - (p * (1 + q) - q) * i - (1 - r) * (j0 * k) - (r * q - (1 - r)) * k := by
    linarith only [guard, h12]
  have s2 : p * g ≤ q * i + q * j0 - p * i * j0 := by
    by_contra hc
    push Not at hc
    linarith [mul_pos (sub_pos.2 hc) hk]
  have s3 : (q - p * i) * j0 > q ^ 2 - p * (1 + q) * i - r * q * k + (1 - r) * (k - j0 * k) := by
    linarith only [s1, s2]
  have s4 : (q - p * i) * j0 > q * (q - p * i) - p * i - r * q * k := by
    linarith only [s3, mul_nonneg (sub_pos.2 hr1).le (mul_nonneg hk.le (sub_nonneg.2 hj1))]
  have s5 : (p + q) * ((q - p * i) * j0) > (p + q) * (q * (q - p * i) - p * i) - q * ((q - p * i) * (p + q + r - 2)) := by
    linarith only [mul_lt_mul_of_pos_left s4 (by linarith : 0 < p + q), mul_lt_mul_of_pos_left h5 hq]
  nlinarith [s5, mul_pos hb (sub_pos.2 hr1), mul_pos hq hp]

set_option maxHeartbeats 1000000 in
/-- A117 (16): the cap-derived bounds (10), (13) and A108 bound `1 - j0` below. -/
theorem A117L_bound16 {g i j0 k y p q r d e u0 v0 lam gam P : ℝ} (hk : 0 < k) (hi : 0 ≤ i)
    (hj0 : 0 ≤ j0) (hg : 0 < g) (hp : 0 < p) (hr : 0 < r) (hb : 0 < q - p * i)
    (hy : k ^ 2 < y) (he : 0 < e) (hu0 : 0 ≤ u0)
    (hgam : gam * (1 + i) = g + i) (hgi : i < gam) (hA108 : e < d * gam)
    (h1 : p * (g * k + i * (j0 * k)) ≤ q * (i * k + j0 * k))
    (h13 : p * (g + i * j0) ≤ r * P)
    (hlam : lam * (y - k ^ 2) = k * (P + i + j0)) (hv0 : y * v0 = k * (1 + j0 * u0))
    (h10b : e * (1 + u0) ≤ d) (h10c : d * lam ≤ e * v0) :
    (1 - j0) * (r * (q - p * i)) > p * q * (1 + i) := by
  have hy0 : 0 < y := lt_of_le_of_lt (sq_nonneg k) hy
  have hyk : 0 < y - k ^ 2 := by linarith
  have hd : 0 < d := (mul_pos he (by linarith : (0:ℝ) < 1 + u0)).trans_le h10b
  have hP0 : 0 < P := by
    have : 0 < r * P := lt_of_lt_of_le (by linarith only [mul_nonneg (mul_nonneg hp.le hi) hj0, mul_pos hp hg]) h13
    exact pos_of_mul_pos_right this hr.le |> fun h => by simpa using h
  have t1 : d * (P + i + j0) ≤ e * (1 + j0 * u0) := by
    have a1 : d * k * (P + i + j0) * y = d * lam * (y - k ^ 2) * y := by rw [show d * lam * (y - k ^ 2) * y = d * (lam * (y - k ^ 2)) * y by ring, hlam]; ring
    have a2 : d * lam * (y - k ^ 2) * y ≤ e * v0 * (y - k ^ 2) * y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10c hyk.le) hy0.le
    have a3 : e * v0 * (y - k ^ 2) * y = e * k * (1 + j0 * u0) * (y - k ^ 2) := by
      have : e * v0 * (y - k ^ 2) * y = e * (y * v0) * (y - k ^ 2) := by ring
      rw [this, hv0]; ring
    have a4 : e * k * (1 + j0 * u0) * (y - k ^ 2) ≤ e * k * (1 + j0 * u0) * y := by
      apply mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg k])
      exact mul_nonneg (mul_nonneg he.le hk.le) (by linarith only [mul_nonneg hj0 hu0])
    have : d * (P + i + j0) * (k * y) ≤ e * (1 + j0 * u0) * (k * y) := by linarith only [a1, a2, a3, a4]
    exact le_of_mul_le_mul_right this (mul_pos hk hy0)
  have t2 : d * (P + i) ≤ e * (1 - j0) := by
    linarith only [t1, mul_le_mul_of_nonneg_left h10b hj0, mul_nonneg hj0 he.le]
  have t3 : gam * (1 - j0) > P + i := by
    have hPi : 0 < P + i := by linarith
    have c1 : e * (P + i) < d * gam * (P + i) := mul_lt_mul_of_pos_right hA108 hPi
    have c2 : gam * (d * (P + i)) ≤ gam * (e * (1 - j0)) :=
      mul_le_mul_of_nonneg_left t2 (by linarith)
    have : e * (P + i) < e * (gam * (1 - j0)) := by linarith only [c1, c2]
    exact lt_of_mul_lt_mul_left this he.le
  have t4 : (gam - i) * (1 - j0) > P := by
    have : (gam - i) * (1 - j0) = gam * (1 - j0) - i + i * j0 := by ring
    rw [this]; linarith [mul_nonneg hi hj0, t3]
  have t5 : (q - p * i) * (i + j0) ≥ p * (g - i ^ 2) := by
    have : p * (g + i * j0) ≤ q * (i + j0) := by
      exact le_of_mul_le_mul_right (by linarith only [h1]) hk
    linarith only [this]
  have hgg : g - i ^ 2 = (1 + i) * (gam - i) := by linarith only [hgam]
  have t6 : (q - p * i) * (r * P) ≥ p * q * ((1 + i) * (gam - i)) := by
    have u1 : (q - p * i) * (r * P) ≥ (q - p * i) * (p * (g + i * j0)) :=
      mul_le_mul_of_nonneg_left h13 hb.le
    have u2 : p * (g + i * j0) = p * (g - i ^ 2) + p * i * (i + j0) := by ring
    have u3 : (q - p * i) * (p * i * (i + j0)) ≥ p * i * (p * (g - i ^ 2)) := by
      linarith only [mul_le_mul_of_nonneg_left t5 (mul_nonneg hp.le hi)]
    rw [← hgg]; linarith only [u1, congrArg ((q - p * i) * ·) u2, u3]
  have hgi' : 0 < gam - i := sub_pos.2 hgi
  have t7 : (q - p * i) * r * (1 - j0) * (gam - i) > p * q * (1 + i) * (gam - i) := by
    have := mul_lt_mul_of_pos_left t4 (mul_pos hb hr)
    linarith only [t6, this]
  linarith only [lt_of_mul_lt_mul_right t7 hgi'.le]

/-- the three view cuts as a pure-real consequence: `(11)`, `(12)`, `(13)` of A117 sec. 2a -/
theorem cuts_scalar {i k A0 C0 I8 : ℝ} (hi : 0 ≤ i) (hk : 0 < k) (hI0 : 0 < I8)
    (hA0 : 0 < A0) (hZ : A0 < C0)
    (V1 : ∀ x0 : ℝ, 0 < x0 → x0 < I8 → i < k * x0 → False)
    (V2 : ∀ x0 : ℝ, 0 < x0 → x0 < I8 → k * x0 < i → A0 < C0 * x0 → False)
    (V3 : ∀ x0 : ℝ, I8 < x0 → x0 < 1 → C0 * x0 < A0 → i < k * x0 → False) :
    I8 * C0 ≤ A0 ∧ 0 ≤ i * C0 - A0 * k := by
  have hC0 : 0 < C0 := by linarith
  have h11 : k * I8 ≤ i := by
    by_contra hc; push Not at hc
    have hx : i / k < I8 := by rw [div_lt_iff₀ hk]; linarith
    refine V1 ((i / k + I8) / 2) (by have := div_nonneg hi hk.le; linarith) (by linarith) ?_
    have : i = k * (i / k) := by field_simp
    linarith
  refine ⟨?_, ?_⟩
  · by_contra hc; push Not at hc
    have hx : A0 / C0 < I8 := by rw [div_lt_iff₀ hC0]; linarith
    have hxp : 0 < A0 / C0 := div_pos hA0 hC0
    have hxx : A0 / C0 < (A0 / C0 + I8) / 2 := by linarith
    refine V2 ((A0 / C0 + I8) / 2) (by linarith) (by linarith) ?_ ?_
    · nlinarith [mul_le_mul_of_nonneg_left (by linarith : (A0 / C0 + I8) / 2 ≤ I8) hk.le]
    · have : A0 = C0 * (A0 / C0) := by field_simp
      linarith [mul_lt_mul_of_pos_left hxx hC0]
  · by_contra hc; push Not at hc
    rcases le_or_gt k i with hki | hki
    · nlinarith [mul_le_mul_of_nonneg_right hki hC0.le]
    · have hx0 : i / k < 1 := by rw [div_lt_one hk]; exact hki
      have hxA : i / k < A0 / C0 := by
        rw [div_lt_div_iff₀ hk hC0]; linarith
      have hxi : I8 ≤ i / k := by rw [le_div_iff₀ hk]; linarith
      refine V3 (min ((i / k + 1) / 2) ((i / k + A0 / C0) / 2)) ?_ ?_ ?_ ?_
      · exact lt_of_le_of_lt hxi (lt_min (by linarith) (by linarith))
      · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · have h1 : min ((i / k + 1) / 2) ((i / k + A0 / C0) / 2) < A0 / C0 :=
          lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have : A0 = C0 * (A0 / C0) := by field_simp
        linarith [mul_lt_mul_of_pos_left h1 hC0]
      · have h1 : i / k < min ((i / k + 1) / 2) ((i / k + A0 / C0) / 2) := lt_min (by linarith) (by linarith)
        have : i = k * (i / k) := by field_simp
        linarith [mul_lt_mul_of_pos_left h1 hk]


/-- A117 sec. 2b: (15) and (16) contradict each other since `r < p + q`. -/
theorem A117L_contra {j0 p q r i b0 : ℝ} (hr : 0 < r) (hpq : r < p + q) (hb : 0 < b0) (hi : 0 ≤ i) (hp : 0 < p)
    (hq : 0 < q) (h15 : (1 - j0) * ((p + q) * b0) < p * q * (1 + i))
    (h16 : (1 - j0) * (r * b0) > p * q * (1 + i)) : False := by
  have hX : 0 < p * q * (1 + i) := by positivity
  have h1j : 0 < 1 - j0 := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg (neg_nonneg.2 hc) (mul_pos hr hb).le, mul_pos hp hq]
  linarith [mul_pos h1j (mul_pos hb (sub_pos.2 hpq))]


/-- (4): `b0 μ >= (p+q) k` from A99.ineq5 -/
theorem b0mu_117 {g i j k p q μ : ℝ} (hi : 0 ≤ i) (hW : 0 < g - i ^ 2)
    (hμ : μ * (g - i ^ 2) = (1 + i) * j + (g + i) * k)
    (h1 : p * (g * k + i * j) ≤ q * (i * k + j)) :
    (p + q) * k ≤ (q - p * i) * μ := by
  have key : (g - i ^ 2) * ((q - p * i) * μ - (p + q) * k) =
      (1 + i) * (q * (i * k + j) - p * (g * k + i * j)) := by
    linear_combination (q - p * i) * hμ
  have h0 : 0 ≤ (g - i ^ 2) * ((q - p * i) * μ - (p + q) * k) := by
    rw [key]; exact mul_nonneg (by linarith) (by linarith)
  have := nonneg_of_mul_nonneg_right h0 hW
  linarith

/-- (5) -/
theorem h5_117 {g i j k p q r μ : ℝ} (hi : 0 ≤ i) (hW : 0 < g - i ^ 2) (hr0 : 0 < r)
    (hb : 0 < q - p * i)
    (hμ : μ * (g - i ^ 2) = (1 + i) * j + (g + i) * k)
    (h1 : p * (g * k + i * j) ≤ q * (i * k + j))
    (hsh : r * μ < p + (q + r - 1) - 1) :
    r * k * (p + q) < (q - p * i) * (p + q + r - 2) := by
  have a := b0mu_117 hi hW hμ h1
  have a1 := mul_le_mul_of_nonneg_left a hr0.le
  have a2 := mul_lt_mul_of_pos_left hsh hb
  linarith only [a1, a2]

/-- `b0 > 0` from the A20 slack -/
theorem hb_117 {g i j k p q r δ : ℝ} (hi : 0 ≤ i) (hjk : j < k) (hW : 0 < g - i ^ 2) (hp0 : 0 < p)
    (hr1 : r < 1) (hδ0 : 0 < δ)
    (hA : p * (g + i) ≤ (1 + i) * ((q + r - 1) - δ) - (k - j) * δ) : 0 < q - p * i := by
  have hkj : 0 < k - j := by linarith
  have hK1 : p * (g - i ^ 2) ≤ (1 + i) * ((q + r - 1) - p * i) := by
    linarith [mul_nonneg hδ0.le hkj.le, mul_nonneg hδ0.le hi]
  have h1 : 0 < (1 + i) * ((q + r - 1) - p * i) := lt_of_lt_of_le (mul_pos hp0 hW) hK1
  have := pos_of_mul_pos_right h1 (by linarith)
  linarith

set_option maxHeartbeats 16000000 in
/-- the scalar closer of `k > j`, `e <= q` once the three reflected-strip cuts are given. -/
theorem final117 {g i j k y p q r d e f δ μ u0 v0 I8 : ℝ}
    (hg : 0 < g) (hi : 0 ≤ i) (hj : 0 ≤ j) (hjk : j < k)
    (hW : 0 < g - i ^ 2) (hY : 0 < y - k ^ 2) (hΔ : 0 < g * y - j ^ 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hr0 : 0 < r) (hr1 : r < 1) (hf0 : 0 < f) (hd0 : 0 < d) (he0 : 0 < e) (heq : e ≤ q)
    (hn : 1 < p + (q + r - 1))
    (hμ : μ * (g - i ^ 2) = (1 + i) * j + (g + i) * k)
    (hsh : r * μ < p + (q + r - 1) - 1)
    (hA : p * (g + i) ≤ (1 + i) * ((q + r - 1) - δ) - (k - j) * δ)
    (hδ : δ * (d + e + f - 1) = (p + (q + r - 1)) * f) (hde : 1 < d + e)
    (hB5 : (1 - e - f) * (y - k ^ 2) + d * ((y + k) * i + (1 + k) * j) ≤ 0)
    (hG : ipn g i j k y (p - 1) q r p q (r - 1) ≤ 0)
    (hA0 : 0 < p * g + (1 - q) * i - r * j)
    (hP5 : ipn g i j k y (d - 1) e f p (q - 1) r ≤ 0)
    (hcap2 : 1 ≤ d + f - e * (u0 + v0))
    (hu0 : u0 * (g * y - j ^ 2) = i * y + j * k) (hv0 : v0 * (g * y - j ^ 2) = g * k + i * j)
    (h1 : p * (g * k + i * j) ≤ q * (i * k + j))
    (hA108 : e * (1 + i) < d * (g + i))
    (hI8 : 1 - r < p * I8) (hI80 : 0 < I8)
    (V1 : ∀ x0 : ℝ, 0 < x0 → x0 < I8 → i < k * x0 → False)
    (V2 : ∀ x0 : ℝ, 0 < x0 → x0 < I8 → k * x0 < i →
      p * g + (1 - q) * i - r * j < (r * y + (1 - q) * k - p * j) * x0 → False)
    (V3 : ∀ x0 : ℝ, I8 < x0 → x0 < 1 → (r * y + (1 - q) * k - p * j) * x0 <
      p * g + (1 - q) * i - r * j → i < k * x0 → False) : False := by
  have hd2 : 0 < d + e + f - 1 := by linarith
  have hδ0 : 0 < δ := by
    have : 0 < δ * (d + e + f - 1) := by rw [hδ]; exact mul_pos (by linarith) hf0
    exact pos_of_mul_pos_left this hd2.le
  have hk0 : 0 < k := by linarith
  have hb := hb_117 hi hjk hW hp0 hr1 hδ0 hA
  have hZ := Z117 hi hj hjk hW hY hp0 hp1 hq1 hr0 hr1 hf0 hd0 heq hn hμ hsh hA hδ hde hB5 hG
  obtain ⟨h10b, h10c, _⟩ := E10_117 hg hi hj hjk hY hΔ hq0 hq1 he0 heq hu0 hv0 hZ hA0 hP5 hcap2 hB5
  have h5 := h5_117 hi hW hr0 hb hμ h1 hsh
  have hk0' : 0 < k := by linarith only [hj, hjk]
  obtain ⟨hcut12, hcut13'⟩ := cuts_scalar hi hk0' hI80 hA0 (by linarith only [hZ, hq0]) V1 V2 V3
  have hcut13 : p * (g * k + i * j) ≤ r * (i * y + j * k) := by linarith only [hcut13']
  -- j = j0 * k
  obtain ⟨j0, rfl⟩ : ∃ j0, j = j0 * k := ⟨j / k, (div_mul_cancel₀ j hk0.ne').symm⟩
  have hj01 : j0 ≤ 1 := by
    by_contra hc; push Not at hc; linarith only [hjk, mul_lt_mul_of_pos_right hc hk0]
  have hj00 : 0 ≤ j0 := by
    by_contra hc; push Not at hc; linarith [hj, mul_neg_of_neg_of_pos hc hk0]
  have hC0 : 0 < r * y + (1 - q) * k - p * (j0 * k) - (p * g + (1 - q) * i - r * (j0 * k)) := by
    linarith [hZ]
  have h12 : (1 - r) * (r * y + (1 - q) * k - p * (j0 * k)) <
      p * (p * g + (1 - q) * i - r * (j0 * k)) := by
    have hC : 0 < r * y + (1 - q) * k - p * (j0 * k) := by linarith
    have := mul_lt_mul_of_pos_right hI8 hC
    linarith only [this, mul_le_mul_of_nonneg_left hcut12 hp0.le]
  have hguard : q ^ 2 - p * (1 - p) * g + (1 - 2 * p) * q * i
      - ((1 - p) * (1 - r) + r * p) * (j0 * k) + ((1 - r) - r) * q * k ≤ r * (1 - r) * y := by
    unfold ipn at hG; linarith only [hG]
  have h15 := A117L_bound15 hk0 hj01 hp0 hr1 hq0 hb h1 hguard h12 h5
  -- bound16 data
  obtain ⟨gam, hgam⟩ : ∃ gam, gam * (1 + i) = g + i := ⟨(g + i) / (1 + i), div_mul_cancel₀ _ (by linarith)⟩
  have hgi : i < gam := by
    by_contra hc; push Not at hc
    linarith only [hW, hgam, mul_le_mul_of_nonneg_right hc (by linarith : (0:ℝ) ≤ 1 + i)]
  have hA108' : e < d * gam := by
    have : e * (1 + i) < d * gam * (1 + i) := by linarith only [hA108, congrArg (d * ·) hgam]
    exact lt_of_mul_lt_mul_right this (by linarith)
  obtain ⟨lam, hlam0⟩ : ∃ lam, lam * (y - k ^ 2) = (y + k) * i + (1 + k) * (j0 * k) :=
    ⟨_, div_mul_cancel₀ _ hY.ne'⟩
  have hy0 : 0 < y := by linarith only [hY, sq_nonneg k]
  have hv0' : y * v0 = k * (1 + j0 * u0) := by
    have : (y * v0 - k * (1 + j0 * u0)) * (g * y - (j0 * k) ^ 2) = 0 := by
      linear_combination y * hv0 - k * j0 * hu0
    have := (mul_eq_zero.1 this).resolve_right hΔ.ne'
    linarith
  have hu00 : 0 ≤ u0 := by
    have : 0 ≤ u0 * (g * y - (j0 * k) ^ 2) := by
      rw [hu0]; linarith only [mul_nonneg hi hy0.le, mul_nonneg hj hk0.le]
    exact nonneg_of_mul_nonneg_left this hΔ
  obtain ⟨P, hP⟩ : ∃ P, P = i * y / k + j0 * k := ⟨_, rfl⟩
  have hkP : k * P = i * y + j0 * k * k := by rw [hP]; field_simp
  have hlam : lam * (y - k ^ 2) = k * (P + i + j0) := by
    rw [hlam0]; linarith only [hkP]
  have h13 : p * (g + i * j0) ≤ r * P := by
    have : k * (p * (g + i * j0)) ≤ k * (r * P) := by linarith only [hcut13, congrArg (r * ·) hkP]
    exact le_of_mul_le_mul_left this hk0
  have h10c' : d * lam ≤ e * v0 := by
    have : d * lam * (y - k ^ 2) ≤ e * v0 * (y - k ^ 2) := by linarith only [h10c, congrArg (d * ·) hlam0]
    exact le_of_mul_le_mul_right this hY
  have h16 := A117L_bound16 hk0 hi (by positivity) hg hp0 hr0 hb (by linarith only [hY]) he0 hu00 hgam hgi hA108'
    h1 h13 hlam hv0' h10b h10c'
  exact A117L_contra hr0 (by linarith) hb hi hp0 hq0 h15 h16


set_option maxHeartbeats 4000000 in
/-- Astra A126 secs. 1-2: at `q = e = 1`, the scalar rows give `i < k` and the depth comparison `z5 > z2`. -/
theorem scal126 {g i j k y p q r d e f δ μ u0 v0 V U : ℝ}
    (hg : 0 < g) (hi : 0 ≤ i) (hj : 0 ≤ j) (hjk : j < k)
    (hW : 0 < g - i ^ 2) (hY : 0 < y - k ^ 2) (hΔ : 0 < g * y - j ^ 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hr0 : 0 < r) (hr1 : r < 1) (hf0 : 0 < f) (hd0 : 0 < d) (he0 : 0 < e) (heq : e ≤ q)
    (hn : 1 < p + (q + r - 1))
    (hμ : μ * (g - i ^ 2) = (1 + i) * j + (g + i) * k)
    (hsh : r * μ < p + (q + r - 1) - 1)
    (hA : p * (g + i) ≤ (1 + i) * ((q + r - 1) - δ) - (k - j) * δ)
    (hδ : δ * (d + e + f - 1) = (p + (q + r - 1)) * f) (hde : 1 < d + e)
    (hB5 : (1 - e - f) * (y - k ^ 2) + d * ((y + k) * i + (1 + k) * j) ≤ 0)
    (hG : ipn g i j k y (p - 1) q r p q (r - 1) ≤ 0)
    (hA0 : 0 < p * g + (1 - q) * i - r * j)
    (hP5 : ipn g i j k y (d - 1) e f p (q - 1) r ≤ 0)
    (hcap2 : 1 ≤ d + f - e * (u0 + v0))
    (hu0 : u0 * (g * y - j ^ 2) = i * y + j * k) (hv0 : v0 * (g * y - j ^ 2) = g * k + i * j)
    (h1 : p * (g * k + i * j) ≤ q * (i * k + j))
    (hA108 : e * (1 + i) < d * (g + i))
    (hq : q = 1) (he : e = 1) (hV0 : 0 < V)
    (hI3 : p + q * U + r * V = 1) (hI5 : d + e * U + f * V = 1) :
    i < k ∧ 0 < V * (d * g - f * j) + d * j - f * y := by
  have hd2 : 0 < d + e + f - 1 := by linarith
  have hδ0 : 0 < δ := by
    have : 0 < δ * (d + e + f - 1) := by rw [hδ]; exact mul_pos (by linarith) hf0
    exact pos_of_mul_pos_left this hd2.le
  have hk0 : 0 < k := by linarith
  have hb := hb_117 hi hjk hW hp0 hr1 hδ0 hA
  have hZ := Z117 hi hj hjk hW hY hp0 hp1 hq1 hr0 hr1 hf0 hd0 heq hn hμ hsh hA hδ hde hB5 hG
  obtain ⟨h10b, h10c, hFl⟩ := E10_117 hg hi hj hjk hY hΔ hq0 hq1 he0 heq hu0 hv0 hZ hA0 hP5 hcap2 hB5
  have h5 := h5_117 hi hW hr0 hb hμ h1 hsh
  subst hq he
  have hy0 : 0 < y := by linarith only [hY, sq_nonneg k]
  have hry : 1 < r * y - p * j := by linarith
  have hy1 : 1 < y := by
    by_contra hh; push Not at hh
    linarith only [hry, hr1, mul_nonneg hp0.le hj, mul_le_mul_of_nonneg_left hh hr0.le]
  have hgu : g * u0 - j * v0 = i := by
    apply mul_right_cancel₀ hΔ.ne'; linear_combination g * hu0 - j * hv0
  have hyv : y * v0 - j * u0 = k := by
    apply mul_right_cancel₀ hΔ.ne'; linear_combination y * hv0 - j * hu0
  have hu00 : 0 ≤ u0 := by
    have : 0 ≤ u0 * (g * y - j ^ 2) := by
      rw [hu0]; linarith only [mul_nonneg hi hy0.le, mul_nonneg hj hk0.le]
    exact nonneg_of_mul_nonneg_left this hΔ
  have hfv : f ≤ v0 := by linarith
  have hd1 : 0 ≤ d - 1 - u0 := by linarith
  have hNA : 0 ≤ (d - 1) * g - f * j - i := by
    have : (d - 1) * g - f * j - i = (d - 1 - u0) * g + (v0 - f) * j := by linear_combination hgu
    rw [this]; exact add_nonneg (mul_nonneg hd1 hg.le) (mul_nonneg (sub_nonneg.2 hfv) hj)
  have hNC : f * y - k - (d - 1) * j ≤ 0 := by
    have : f * y - k - (d - 1) * j = (f - v0) * y - (d - 1 - u0) * j := by linear_combination hyv
    rw [this]; linarith only [mul_nonneg (sub_nonneg.2 hfv) hy0.le, mul_nonneg hd1 hj]
  have h7 : d * (i * y + j) ≤ f * y := by
    linarith only [hB5, mul_nonneg (mul_nonneg hd0.le hk0.le) hi, mul_nonneg (mul_nonneg hd0.le hk0.le) hj,
      mul_nonneg hf0.le (sq_nonneg k)]
  have hik : i < k := by
    by_contra hh; push Not at hh
    have hipos : 0 < i := lt_of_lt_of_le hk0 hh
    have hdy : 1 < d * y := by linarith only [hy1, mul_nonneg (by linarith only [hd1, hu00] : 0 ≤ d - 1) hy0.le]
    linarith only [h7, mul_pos hipos (sub_pos.2 hdy), mul_nonneg hd0.le hj, mul_nonneg hy0.le (sub_nonneg.2 hfv), hyv, mul_nonneg hj (by linarith only [hd1] : 0 ≤ d - u0), hh]
  refine ⟨hik, ?_⟩
  have hrV : r * V = (d - p) + f * V := by linear_combination hI3 - hI5
  have hgi : 0 < g + i := by linarith
  have hb' : 0 < 1 - p * i := by linarith
  have hQ : (1 - p * i) * (k - j) ≤ k * ((1 + i) - p * (g + i)) := by linarith only [h1]
  have hrk : r * k < 1 - p * i := by
    have : r * k * (p + 1) < (1 - p * i) * (p + 1) := by linarith only [h5, hb', mul_pos hb' (sub_pos.2 hr1)]
    exact lt_of_mul_lt_mul_right this (by linarith)
  have hkj : 0 < k - j := by linarith
  have hrQ : r * (k - j) < (1 + i) - p * (g + i) := by
    have h2 : r * k * (k - j) < (1 - p * i) * (k - j) := mul_lt_mul_of_pos_right hrk hkj
    have : r * (k - j) * k < ((1 + i) - p * (g + i)) * k := by linarith only [h2, hQ]
    exact lt_of_mul_lt_mul_right this hk0.le
  have hVg : k - j < V * (g + i) := by
    have h3 : r * (k - j) < r * (V * (g + i)) := by
      linarith only [hrQ, hrV, congrArg ((g + i) * ·) hrV, hA108, mul_pos (mul_pos hf0 hV0) hgi]
    exact lt_of_mul_lt_mul_left h3 hr0.le
  linarith only [hNC, hVg, mul_nonneg hV0.le hNA]

section Geo

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym
open Minimality.B17 Minimality.Res236K
open Minimality.A59 Minimality.A46 Minimality.A88 Minimality.A65 Minimality.A95 Minimality.T24.ViewGen
open Minimality.A97 Minimality.A66 Minimality.A99
open Minimality.A103 Minimality.A103c Minimality.A103e

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

def c1236 : ZMod 4 → Fin 7 := ![1, 2, 3, 6]
def c16432 : ZMod 5 → Fin 7 := ![1, 6, 4, 3, 2]
theorem c1236_inj : Function.Injective c1236 := by decide
theorem c16432_inj : Function.Injective c16432 := by decide
theorem c1236_cyc : S0xCycUD s0x_S24 c1236 {5, 7} {0, 1, 2, 3, 4, 6, 8} := by decide +kernel
theorem c16432_cyc : S0xCycUD s0x_S24 c16432 {5, 7, 8} {0, 1, 2, 3, 4, 6} := by decide +kernel

/-- facet signs of the primary view `-A + x0 C` -/
theorem sgn117 (c : Ctx F s t) (hK : 1 < Yf x 3 1 + Yf x 3 2) (hV0 : 0 < Vq103 F) (I8 x0 : ℝ)
    (hI8e : I8 * (-F.f 8 (x 1)) = F.f 8 (x 0) - F.f 8 (x 1)) (hx0 : 0 < x0) (hx1 : x0 < 1)
    (h6 : x0 * (F.f 6 (x 6) - F.f 6 (x 1)) < F.f 6 (x 0) - F.f 6 (x 1)) :
    ⟪F.N 0, V3_103 x (-1) 0 x0⟫ < 0 ∧ ⟪F.N 1, V3_103 x (-1) 0 x0⟫ = 0 ∧
    ⟪F.N 2, V3_103 x (-1) 0 x0⟫ < 0 ∧ ⟪F.N 3, V3_103 x (-1) 0 x0⟫ < 0 ∧
    ⟪F.N 4, V3_103 x (-1) 0 x0⟫ < 0 ∧ 0 < ⟪F.N 5, V3_103 x (-1) 0 x0⟫ ∧
    ⟪F.N 6, V3_103 x (-1) 0 x0⟫ < 0 ∧ 0 < ⟪F.N 7, V3_103 x (-1) 0 x0⟫ ∧
    ⟪F.N 8, V3_103 x (-1) 0 x0⟫ = (-F.f 8 (x 1)) * (x0 - I8) ∧ ⟪F.N 1, V3_103 x 0 1 0⟫ < 0 := by
  have fv : ∀ t, ⟪F.N t, V3_103 x (-1) 0 x0⟫ =
      -(F.f t (x 0) - F.f t (x 1)) + x0 * (F.f t (x 6) - F.f t (x 1)) := by
    intro t; rw [fv_103]; ring
  have n2C : F.f 2 (x 6) - F.f 2 (x 1) < 0 := by
    have := n2_C_neg F c.hde (yf52_pos F); rwa [F.inner_sub] at this
  have A3 : 0 < -F.f 3 (x 1) := neg_pos.2 (F.neg 3 1 (by decide))
  have hVe : Vq103 F * (-F.f 3 (x 1)) = F.f 3 (x 6) - F.f 3 (x 1) := by
    unfold Vq103; exact div_mul_cancel₀ _ A3.ne'
  have hV1 := Vq103_lt_one F
  have a7 := a7_103 F (A95.hp3 F) hK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fv, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]
    linarith only [mul_pos hx0 (neg_pos.2 (F.neg 0 6 (by decide)))]
  · rw [fv, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]; ring
  · rw [fv, F.zero 2 0 (by decide)]
    linarith only [mul_pos hx0 (neg_pos.2 n2C), neg_pos.2 (F.neg 2 1 (by decide))]
  · rw [fv, F.zero 3 0 (by decide)]
    have : Vq103 F * x0 < 1 := by nlinarith
    nlinarith [mul_pos A3 (sub_pos.2 this)]
  · rw [fv, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
    linarith only [mul_pos (neg_pos.2 (F.neg 4 1 (by decide))) (sub_pos.2 hx1)]
  · rw [fv, F.zero 5 1 (by decide), F.zero 5 6 (by decide)]
    linarith only [neg_pos.2 (F.neg 5 0 (by decide))]
  · rw [fv]; linarith
  · rw [fv, F.zero 7 6 (by decide)]
    linarith [mul_pos hx0 (neg_pos.2 (F.neg 7 1 (by decide)))]
  · rw [fv, F.zero 8 6 (by decide)]; linarith [hI8e]
  · rw [fv_103, F.zero 1 1 (by decide)]
    linarith only [F.neg 1 2 (by decide)]

theorem lex_cell_c1236 (c : Ctx F s t) (hK : 1 < Yf x 3 1 + Yf x 3 2) (hV0 : 0 < Vq103 F) (I8 x0 : ℝ)
    (hI8e : I8 * (-F.f 8 (x 1)) = F.f 8 (x 0) - F.f 8 (x 1)) (hx0 : 0 < x0) (hx1 : x0 < 1)
    (h6 : x0 * (F.f 6 (x 6) - F.f 6 (x 1)) < F.f 6 (x 0) - F.f 6 (x 1)) (hI : x0 < I8)
    (hcmp : (⟪x 2, V3_103 x (-1) 0 x0⟫ < ⟪x 1, V3_103 x (-1) 0 x0⟫ ∧
        ⟪x 1, V3_103 x (-1) 0 x0⟫ < ⟪x 6, V3_103 x (-1) 0 x0⟫) ∨
      (⟪x 1, V3_103 x (-1) 0 x0⟫ < ⟪x 2, V3_103 x (-1) 0 x0⟫ ∧
        ⟪x 2, V3_103 x (-1) 0 x0⟫ < ⟪x 3, V3_103 x (-1) 0 x0⟫)) : Gen.LexAny F := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, b1⟩ := sgn117 c hK hV0 I8 x0 hI8e hx0 hx1 h6
  have s8' : ⟪F.N 8, V3_103 x (-1) 0 x0⟫ < 0 := by
    rw [s8]; exact mul_neg_of_pos_of_neg (neg_pos.2 (F.neg 8 1 (by decide))) (by linarith)
  refine ⟨4, inferInstance, c1236, {5, 7}, {0, 1, 2, 3, 4, 6, 8}, V3_103 x (-1) 0 x0,
    V3_103 x 0 1 0, V3_103 x 1 0 0, by norm_num, c1236_inj, c1236_cyc, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact lp0_103 s5
    · exact lp0_103 s7
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lp0_103 (neg_pos.2 s0)
    · exact lp1_103 (by rw [s1]; simp) (neg_pos.2 b1)
    · exact lp0_103 (neg_pos.2 s2)
    · exact lp0_103 (neg_pos.2 s3)
    · exact lp0_103 (neg_pos.2 s4)
    · exact lp0_103 (neg_pos.2 s6)
    · exact lp0_103 (neg_pos.2 s8')
  · rcases hcmp with ⟨h21, h16⟩ | ⟨h12, h23⟩
    · refine robUniLex_four_of_mixed ?_ ?_
      · exact ⟨((0 : ZMod 4), (3 : ZMod 4)), by decide,
          Or.inl (by dsimp only [c1236, Matrix.cons_val]; linarith)⟩
      · exact ⟨((0 : ZMod 4), (1 : ZMod 4)), by decide,
          Or.inl (by dsimp only [c1236, Matrix.cons_val]; linarith)⟩
    · refine robUniLex_four_of_mixed ?_ ?_
      · exact ⟨((0 : ZMod 4), (1 : ZMod 4)), by decide,
          Or.inl (by dsimp only [c1236, Matrix.cons_val]; linarith)⟩
      · exact ⟨((2 : ZMod 4), (1 : ZMod 4)), by decide,
          Or.inl (by dsimp only [c1236, Matrix.cons_val]; linarith)⟩

theorem lex_cell_c16432 (c : Ctx F s t) (hK : 1 < Yf x 3 1 + Yf x 3 2) (hV0 : 0 < Vq103 F) (I8 x0 : ℝ)
    (hI8e : I8 * (-F.f 8 (x 1)) = F.f 8 (x 0) - F.f 8 (x 1)) (hx0 : 0 < x0) (hx1 : x0 < 1)
    (h6 : x0 * (F.f 6 (x 6) - F.f 6 (x 1)) < F.f 6 (x 0) - F.f 6 (x 1)) (hI : I8 < x0)
    (h32 : ⟪x 3, V3_103 x (-1) 0 x0⟫ < ⟪x 2, V3_103 x (-1) 0 x0⟫)
    (h21 : ⟪x 2, V3_103 x (-1) 0 x0⟫ < ⟪x 1, V3_103 x (-1) 0 x0⟫)
    (h16 : ⟪x 1, V3_103 x (-1) 0 x0⟫ < ⟪x 6, V3_103 x (-1) 0 x0⟫) : Gen.LexAny F := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, b1⟩ := sgn117 c hK hV0 I8 x0 hI8e hx0 hx1 h6
  have s8' : 0 < ⟪F.N 8, V3_103 x (-1) 0 x0⟫ := by
    rw [s8]; exact mul_pos (neg_pos.2 (F.neg 8 1 (by decide))) (by linarith)
  refine ⟨5, inferInstance, c16432, {5, 7, 8}, {0, 1, 2, 3, 4, 6}, V3_103 x (-1) 0 x0,
    V3_103 x 0 1 0, V3_103 x 1 0 0, by norm_num, c16432_inj, c16432_cyc, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact lp0_103 s5
    · exact lp0_103 s7
    · exact lp0_103 s8'
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lp0_103 (neg_pos.2 s0)
    · exact lp1_103 (by rw [s1]; simp) (neg_pos.2 b1)
    · exact lp0_103 (neg_pos.2 s2)
    · exact lp0_103 (neg_pos.2 s3)
    · exact lp0_103 (neg_pos.2 s4)
    · exact lp0_103 (neg_pos.2 s6)
  · exact robUniLex_of_cnf _ [[(3, 4)], [(4, 0)], [(0, 1)]]
      ⟨Or.inl (by simp only [c16432, Nat.cast_ofNat, Matrix.cons_val]; linarith),
       Or.inl (by simp only [c16432, Nat.cast_ofNat, Nat.cast_zero, Matrix.cons_val]; linarith),
       Or.inl (by simp only [c16432, Nat.cast_zero, Nat.cast_one, Matrix.cons_val]; linarith)⟩ (by decide)

set_option maxHeartbeats 1000000 in
/-- facet 6 at `-A + x0 C`: `x0 c6 < a6` when `e <= q`, `e < 1` -/
theorem h6_117 (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) (hqe : Yf x 5 1 ≤ Yf x 3 1) (he1 : Yf x 5 1 < 1)
    (x0 : ℝ) (hx1 : x0 < 1) :
    x0 * (F.f 6 (x 6) - F.f 6 (x 1)) < F.f 6 (x 0) - F.f 6 (x 1) := by
  have hV0 := Vq103_pos c hp1
  have hV1 := Vq103_lt_one F
  have hU1 := Uq103_lt_one F
  have inc3 := inc_103 F 3 (Or.inl rfl)
  have inc5 := inc_103 F 5 (Or.inr rfl)
  have hE3 := ex_103 F 6 3
  have hE5 := ex_103 F 6 5
  have z62 := F.zero 6 2 (by decide)
  have z63 := F.zero 6 3 (by decide)
  have z65 := F.zero 6 5 (by decide)
  have hβ0 : 0 < -F.f 6 (x 1) := neg_pos.2 (F.neg 6 1 (by decide))
  rw [z63, z62] at hE3
  rw [z65, z62] at hE5
  have hγ : 0 ≤ F.f 6 (x 6) - F.f 6 (x 1) := by
    have := j6_of_j8mirror F c.hJ'; rwa [F.inner_sub] at this
  set α := F.f 6 (x 0) - F.f 6 (x 1) with hα
  set γ := F.f 6 (x 6) - F.f 6 (x 1) with hγd
  set β := -F.f 6 (x 1) with hβ
  have G1 : Yf x 3 0 * α + Yf x 3 2 * γ = (1 - Yf x 3 1) * β := by linarith [hE3]
  have G2 : Yf x 5 0 * α + Yf x 5 2 * γ = (1 - Yf x 5 1) * β := by linarith [hE5]
  have hd := yf50_pos F
  have hf := yf52_pos F
  have hfr := f_lt_r c
  have hdp := c.dp
  have hαe : α * (Yf x 5 0 * Yf x 3 2 - Yf x 3 0 * Yf x 5 2) =
      Yf x 3 2 * ((1 - Yf x 5 1) * β) - Yf x 5 2 * ((1 - Yf x 3 1) * β) := by
    linear_combination Yf x 3 2 * G2 - Yf x 5 2 * G1
  have hγe : γ * (Yf x 5 0 * Yf x 3 2 - Yf x 3 0 * Yf x 5 2) =
      Yf x 5 0 * ((1 - Yf x 3 1) * β) - Yf x 3 0 * ((1 - Yf x 5 1) * β) := by
    linear_combination Yf x 5 0 * G1 - Yf x 3 0 * G2
  have key : (Vq103 F * α - γ) * (Yf x 5 0 * Yf x 3 2 - Yf x 3 0 * Yf x 5 2) =
      β * (1 - Uq103 F) * (Yf x 3 1 - Yf x 5 1) := by
    linear_combination Vq103 F * hαe - hγe + β * (1 - Yf x 5 1) * inc3 - β * (1 - Yf x 3 1) * inc5
  have hD' : 0 < Yf x 5 0 * Yf x 3 2 - Yf x 3 0 * Yf x 5 2 := by
    linarith only [mul_pos hd (sub_pos.2 hfr), mul_pos hf (sub_pos.2 hdp)]
  have hVa : γ ≤ Vq103 F * α := by
    by_contra hh; push Not at hh
    linarith only [key, mul_pos (sub_pos.2 hh) hD', mul_nonneg (mul_pos hβ0 (sub_pos.2 hU1)).le
      (sub_nonneg.2 hqe)]
  have hαpos : 0 < α := by
    by_contra hh; push Not at hh
    have h1 : γ ≤ 0 := by linarith [mul_nonneg hV0.le (neg_nonneg.2 hh)]
    have h2 : γ = 0 := le_antisymm h1 hγ
    rw [h2] at G2
    linarith [mul_nonneg hd.le (neg_nonneg.2 hh), mul_pos (sub_pos.2 he1) hβ0]
  linarith [mul_nonneg hγ (sub_nonneg.2 hx1.le), mul_pos hαpos (sub_pos.2 hV1)]

theorem i8_117 (c : Ctx F s t) :
    1 - Yf x 3 2 < Yf x 3 0 * ((F.f 8 (x 0) - F.f 8 (x 1)) / (-F.f 8 (x 1))) ∧
    0 < (F.f 8 (x 0) - F.f 8 (x 1)) / (-F.f 8 (x 1)) ∧
    (F.f 8 (x 0) - F.f 8 (x 1)) / (-F.f 8 (x 1)) < 1 := by
  have C8 : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have z83 := F.zero 8 3 (by decide)
  have z86 := F.zero 8 6 (by decide)
  have hE := ex_103 F 8 3
  rw [z83, z86] at hE
  have hb8 : F.f 8 (x 2) - F.f 8 (x 1) < 0 := by
    have := (j8_neg_iff F).1 c.hJ; rwa [F.inner_sub] at this
  have hI : (F.f 8 (x 0) - F.f 8 (x 1)) / (-F.f 8 (x 1)) * (-F.f 8 (x 1)) = F.f 8 (x 0) - F.f 8 (x 1) :=
    div_mul_cancel₀ _ C8.ne'
  set I8 := (F.f 8 (x 0) - F.f 8 (x 1)) / (-F.f 8 (x 1)) with hI8
  have h1 : 1 - Yf x 3 2 < Yf x 3 0 * I8 := by
    have hp : Yf x 3 0 * I8 * (-F.f 8 (x 1)) = Yf x 3 0 * (F.f 8 (x 0) - F.f 8 (x 1)) := by
      rw [mul_assoc, hI]
    have : (1 - Yf x 3 2) * (-F.f 8 (x 1)) < Yf x 3 0 * I8 * (-F.f 8 (x 1)) := by
      linarith [hp, hE, mul_neg_of_pos_of_neg (yf31_pos F) hb8]
    exact lt_of_mul_lt_mul_right this C8.le
  have h0 : 0 < I8 := by
    have : 0 < Yf x 3 0 * I8 := by linarith [c.hr1]
    exact pos_of_mul_pos_right this (A95.hp3 F).le
  refine ⟨h1, h0, ?_⟩
  have : I8 * (-F.f 8 (x 1)) < 1 * (-F.f 8 (x 1)) := by
    linarith [F.neg 8 0 (by decide)]
  exact lt_of_mul_lt_mul_right this C8.le

/-- the three view implications of A117 sec. 2a in raw Gram form -/
theorem views117 (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) (hK : 1 < Yf x 3 1 + Yf x 3 2)
    (hqe : Yf x 5 1 ≤ Yf x 3 1) (he1 : Yf x 5 1 < 1) :
    ∃ I8 : ℝ, 1 - Yf x 3 2 < Yf x 3 0 * I8 ∧ 0 < I8 ∧ I8 < 1 ∧
      (∀ x0 : ℝ, 0 < x0 → x0 < I8 → Gm x 1 2 * x0 < Gm x 0 1 → False) ∧
      (∀ x0 : ℝ, 0 < x0 → x0 < I8 → Gm x 0 1 < Gm x 1 2 * x0 →
        ⟪V3_103 x 1 0 0, V3_103 x (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2)⟫ <
          x0 * ⟪V3_103 x 0 0 1, V3_103 x (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2)⟫ → False) ∧
      (∀ x0 : ℝ, I8 < x0 → x0 < 1 →
        x0 * ⟪V3_103 x 0 0 1, V3_103 x (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2)⟫ <
          ⟪V3_103 x 1 0 0, V3_103 x (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2)⟫ →
        Gm x 1 2 * x0 < Gm x 0 1 → False) := by
  obtain ⟨hI8a, hI80, hI81⟩ := i8_117 c
  have C8 : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have hV0 := Vq103_pos c hp1
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F c.hCR.1
  have g22 := Gm22_pos (x := x) F
  have hI8e : (F.f 8 (x 0) - F.f 8 (x 1)) / (-F.f 8 (x 1)) * (-F.f 8 (x 1)) =
      F.f 8 (x 0) - F.f 8 (x 1) := div_mul_cancel₀ _ C8.ne'
  set I8 := (F.f 8 (x 0) - F.f 8 (x 1)) / (-F.f 8 (x 1)) with hI8
  have e21 : x 2 - x 1 = V3_103 x 0 1 0 := by unfold V3_103; module
  have e61 : x 6 - x 1 = V3_103 x 0 0 1 := by unfold V3_103; module
  have e32 : x 3 - x 2 = V3_103 x (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2) := by
    unfold V3_103
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, a88_xi_eq F 3]; module
  have hT : ∀ x0 : ℝ, V3_103 x (-1) 0 x0 = (-1 : ℝ) • V3_103 x 1 0 0 + x0 • V3_103 x 0 0 1 := by
    intro x0; unfold V3_103; module
  have zc : ∀ x0 : ℝ, ⟪x 3 - x 2, V3_103 x (-1) 0 x0⟫ =
      -⟪V3_103 x 1 0 0, V3_103 x (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2)⟫ +
        x0 * ⟪V3_103 x 0 0 1, V3_103 x (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2)⟫ := by
    intro x0
    rw [e32, hT, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (V3_103 x 1 0 0), real_inner_comm (V3_103 x 0 0 1)]
    ring
  have z21 : ∀ x0 : ℝ, ⟪x 2 - x 1, V3_103 x (-1) 0 x0⟫ = -Gm x 0 1 + x0 * Gm x 1 2 := by
    intro x0; rw [e21, ipV_103]; ring
  have z61 : ∀ x0 : ℝ, ⟪x 6 - x 1, V3_103 x (-1) 0 x0⟫ = -Gm x 0 2 + x0 * Gm x 2 2 := by
    intro x0; rw [e61, ipV_103]; ring
  have hc : ∀ (a b : Fin 7) (x0 : ℝ), ⟪x b - x a, V3_103 x (-1) 0 x0⟫ < 0 →
      ⟪x b, V3_103 x (-1) 0 x0⟫ < ⟪x a, V3_103 x (-1) 0 x0⟫ := by
    intro a b x0 h; rw [inner_sub_left] at h; linarith
  have hc' : ∀ (a b : Fin 7) (x0 : ℝ), 0 < ⟪x b - x a, V3_103 x (-1) 0 x0⟫ →
      ⟪x a, V3_103 x (-1) 0 x0⟫ < ⟪x b, V3_103 x (-1) 0 x0⟫ := by
    intro a b x0 h; rw [inner_sub_left] at h; linarith
  have hL := c.hCR.2.1.1.2.2.2.1
  refine ⟨I8, hI8a, hI80, hI81, ?_, ?_, ?_⟩
  · intro x0 hx0 hxI hlt
    exact hL (lex_cell_c1236 c hK hV0 I8 x0 hI8e hx0 (by linarith)
      (h6_117 c hp1 hqe he1 x0 (by linarith)) hxI
      (Or.inl ⟨hc 1 2 x0 (by rw [z21]; linarith), hc' 1 6 x0 (by rw [z61]; linarith [mul_pos hx0 g22])⟩))
  · intro x0 hx0 hxI hlt hA
    exact hL (lex_cell_c1236 c hK hV0 I8 x0 hI8e hx0 (by linarith)
      (h6_117 c hp1 hqe he1 x0 (by linarith)) hxI
      (Or.inr ⟨hc' 1 2 x0 (by rw [z21]; linarith), hc' 2 3 x0 (by rw [zc]; linarith)⟩))
  · intro x0 hxI hx1 hA hlt
    exact hL (lex_cell_c16432 c hK hV0 I8 x0 hI8e (by linarith) hx1
      (h6_117 c hp1 hqe he1 x0 hx1) hxI
      (hc 2 3 x0 (by rw [zc]; linarith)) (hc 1 2 x0 (by rw [z21]; linarith))
      (hc' 1 6 x0 (by rw [z61]; linarith [mul_pos (by linarith : (0:ℝ) < x0) g22])))


set_option maxHeartbeats 4000000 in
/-- Items 1 and 4 (scalar wiring): from `Ctx`, `k > j`, `e <= q`, `B5 <= 0` plus the four facts that
come from the reflected-strip views / A108 (still open, stated raw), conclude `False`. -/
theorem ctx117 (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) (hkk : Gm x 1 2 < Gm x 0 2)
    (hB5 : B5x x ≤ 0) (hqe : Yf x 5 1 ≤ Yf x 3 1)
    (hA108 : Yf x 5 1 * (Gm x 1 1 - Gm x 0 1) < Yf x 5 0 * (Gm x 0 0 - Gm x 0 1))
    (he1 : Yf x 5 1 < 1) : False := by
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F c.hCR.1
  have g22 := Gm22_pos (x := x) F
  have det12 := (Minimality.A590.gram_facts F c.hCR.1).2.2.2.2.2.2
  have det01 := (Minimality.FootView012b.v012_pos_of_ob1 F c.hCR.1).2.2.1
  have det02 := det02_103f F
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact det01.ne'
  have hs : 0 < s := c.hCR.2.2.2.2.1
  have ht : 0 < t := c.hCR.2.2.2.2.2.1
  obtain ⟨e1, e2, e3⟩ := quad_103 c
  obtain ⟨m, h, hm, hh, ort0, hmh, h5a, h5b⟩ := foot_kj c
  have ha := a_lt_one_103f c hp1
  have hb : 0 < Yf x 4 1 := by
    have := (M4.type24OfFac F).X2_pos (v := 4) (by decide)
    rwa [(TailK1aClose.yf_obl F 4).2.1]
  have hcc : 0 < Yf x 4 2 := by
    have := (M4.type24OfFac F).X6_pos (v := 4) (by decide)
    rwa [(TailK1aClose.yf_obl F 4).2.2]
  have hr0 : 0 < Yf x 3 2 := lt_trans (yf52_pos F) (f_lt_r c)
  have h4 := (Minimality.A8.pkg2 c.hCR c.hr).2.1
  rw [h012_eq F hM22] at h4
  have hμM : mu012 x * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) =
      (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) := by
    rw [mu012_eq]; exact div_mul_cancel₀ _ det01.ne'
  obtain ⟨μ', hμ'M, h4'⟩ := cap2_kj c det02
  have rG := guard_raw_kj c
  have rP := p5_raw_kj c
  have rA := a20_raw_kj c
  have rA0 := A0_raw_kj c
  have hlam := lam_103 F
  have hV := Vq103_pos c hp1
  rw [ipV_103] at rG rP rA rA0
  obtain ⟨g, hg⟩ : ∃ g, Gm x 0 0 = g * Gm x 1 1 := ⟨Gm x 0 0 / Gm x 1 1, (div_mul_cancel₀ _ g11.ne').symm⟩
  obtain ⟨y, hy⟩ : ∃ y, Gm x 2 2 = y * Gm x 1 1 := ⟨Gm x 2 2 / Gm x 1 1, (div_mul_cancel₀ _ g11.ne').symm⟩
  obtain ⟨i, hi⟩ : ∃ i, Gm x 0 1 = -(i * Gm x 1 1) :=
    ⟨-(Gm x 0 1 / Gm x 1 1), by rw [neg_mul, div_mul_cancel₀ _ g11.ne', neg_neg]⟩
  obtain ⟨j, hj⟩ : ∃ j, Gm x 0 2 = -(j * Gm x 1 1) :=
    ⟨-(Gm x 0 2 / Gm x 1 1), by rw [neg_mul, div_mul_cancel₀ _ g11.ne', neg_neg]⟩
  obtain ⟨k, hk⟩ : ∃ k, Gm x 1 2 = -(k * Gm x 1 1) :=
    ⟨-(Gm x 1 2 / Gm x 1 1), by rw [neg_mul, div_mul_cancel₀ _ g11.ne', neg_neg]⟩
  have hi0 : 0 ≤ i := by
    by_contra hn; push Not at hn
    rw [hi] at g01; linarith only [g01, mul_pos (neg_pos.2 hn) g11]
  have hj0 : 0 ≤ j := by
    by_contra hn; push Not at hn
    rw [hj] at g02; linarith only [g02, mul_pos (neg_pos.2 hn) g11]
  have hjk : j < k := by
    by_contra hn; push Not at hn
    rw [hk, hj] at hkk; linarith only [hkk, mul_nonneg (sub_nonneg.2 hn) g11.le]
  have hG2 : 0 < Gm x 1 1 ^ 2 := by positivity
  have hW : 0 < g - i ^ 2 := by
    have : 0 < Gm x 1 1 ^ 2 * (g - i ^ 2) := by
      have e : Gm x 1 1 ^ 2 * (g - i ^ 2) = Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := by rw [hg, hi]; ring
      rw [e]; exact det01
    exact pos_of_mul_pos_right this hG2.le
  have hY2 : 0 < y - k ^ 2 := by
    have : 0 < Gm x 1 1 ^ 2 * (y - k ^ 2) := by
      have e : Gm x 1 1 ^ 2 * (y - k ^ 2) = Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2 := by rw [hk, hy]; ring
      rw [e]; exact det12
    exact pos_of_mul_pos_right this hG2.le
  have hΔ : 0 < g * y - j ^ 2 := by
    have : 0 < Gm x 1 1 ^ 2 * (g * y - j ^ 2) := by
      have e : Gm x 1 1 ^ 2 * (g * y - j ^ 2) = Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2 := by rw [hg, hy, hj]; ring
      rw [e]; exact det02
    exact pos_of_mul_pos_right this hG2.le
  have hμ : mu012 x * (g - i ^ 2) = (1 + i) * j + (g + i) * k := by
    have : Gm x 1 1 ^ 2 * (mu012 x * (g - i ^ 2) - ((1 + i) * j + (g + i) * k)) = 0 := by
      rw [hg, hi, hj, hk] at hμM; linear_combination hμM
    have := (mul_eq_zero.1 this).resolve_left hG2.ne'
    linarith only [this]
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 * (g * y - j ^ 2) = i * y + j * k := ⟨_, div_mul_cancel₀ _ hΔ.ne'⟩
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 * (g * y - j ^ 2) = g * k + i * j := ⟨_, div_mul_cancel₀ _ hΔ.ne'⟩
  have hμ'eq : μ' = u0 + v0 := by
    have h1 : Gm x 1 1 ^ 2 * (μ' * (g * y - j ^ 2) - ((y + j) * i + (g + j) * k)) = 0 := by
      rw [hg, hy, hi, hj, hk] at hμ'M; linear_combination hμ'M
    have h2 := (mul_eq_zero.1 h1).resolve_left hG2.ne'
    have h3 : (μ' - (u0 + v0)) * (g * y - j ^ 2) = 0 := by linear_combination h2 - hu0 - hv0
    have := (mul_eq_zero.1 h3).resolve_right hΔ.ne'
    linarith only [this]
  rw [hμ'eq] at h4'
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = Yf x 3 2 - A20.a20Lam F := ⟨_, rfl⟩
  have hA : Yf x 3 0 * (g + i) ≤ (1 + i) * ((Yf x 3 1 + Yf x 3 2 - 1) - δ) - (k - j) * δ := by
    have h0 : Gm x 1 1 * (Yf x 3 0 * (g + i) - ((1 + i) * ((Yf x 3 1 + Yf x 3 2 - 1) - δ) - (k - j) * δ)) ≤ 0 := by
      rw [hδd]; rw [hg, hi, hj, hk, hy] at rA; linarith only [rA]
    have := nonpos_of_scale_103f g11 h0
    linarith only [this]
  have hδ : δ * (Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1) =
      (Yf x 3 0 + (Yf x 3 1 + Yf x 3 2 - 1)) * Yf x 5 2 := by rw [hδd]; exact hlam
  have hG : ipn g i j k y (Yf x 3 0 - 1) (Yf x 3 1) (Yf x 3 2) (Yf x 3 0) (Yf x 3 1) (Yf x 3 2 - 1) ≤ 0 := by
    apply nonpos_of_scale_103f g11
    rw [hg, hi, hj, hk, hy] at rG; unfold ipn; linarith only [rG]
  have hP5 : ipn g i j k y (Yf x 5 0 - 1) (Yf x 5 1) (Yf x 5 2) (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2) ≤ 0 := by
    apply nonpos_of_scale_103f g11
    rw [hg, hi, hj, hk, hy] at rP; unfold ipn; linarith only [rP]
  have hA0 : 0 < Yf x 3 0 * g + (1 - Yf x 3 1) * i - Yf x 3 2 * j := by
    have : 0 < Gm x 1 1 * (Yf x 3 0 * g + (1 - Yf x 3 1) * i - Yf x 3 2 * j) := by
      rw [hg, hi, hj, hk, hy] at rA0; linarith only [rA0]
    exact pos_of_mul_pos_right this g11.le
  have hB5' : (1 - Yf x 5 1 - Yf x 5 2) * (y - k ^ 2) + Yf x 5 0 * ((y + k) * i + (1 + k) * j) ≤ 0 := by
    apply nonpos_of_scale_103f hG2
    unfold B5x at hB5; rw [hi, hj, hk, hy] at hB5; linarith only [hB5]
  have h1 : Yf x 3 0 * (g * k + i * j) ≤ Yf x 3 1 * (i * k + j) := by
    have h := ineq5 c hkk
    have h0 : Gm x 1 1 ^ 2 * (Yf x 3 0 * (g * k + i * j) - Yf x 3 1 * (i * k + j)) ≤ 0 := by
      rw [hg, hi, hj, hk] at h; linarith only [h]
    have := nonpos_of_scale_103f hG2 h0
    linarith only [this]
  have hA108' : Yf x 5 1 * (1 + i) < Yf x 5 0 * (g + i) := by
    have : Gm x 1 1 * (Yf x 5 1 * (1 + i)) < Gm x 1 1 * (Yf x 5 0 * (g + i)) := by
      rw [hg, hi] at hA108; linarith only [hA108]
    exact lt_of_mul_lt_mul_left this g11.le
  have hcap1 : 1 - Yf x 4 0 + Yf x 4 2 * mu012 x ≤ Yf x 4 1 := by linarith only [h4]
  have hcap2 : 1 - Yf x 5 0 + Yf x 5 1 * (u0 + v0) ≤ Yf x 5 2 := by linarith only [h4']
  have hmh' : m + h = Yf x 3 1 + Yf x 3 2 - 1 := hmh
  have hg0 : 0 < g := by have := sq_nonneg i; linarith only [hW, this]
  have hy0 : 0 < y := by have := sq_nonneg k; linarith only [hY2, this]
  have hμ0 : 0 ≤ mu012 x := by
    by_contra hneg; push Not at hneg
    have : 0 ≤ (1 + i) * j + (g + i) * k := by
      have hk0 : 0 ≤ k := by linarith only [hj0, hjk]
      positivity
    linarith only [mul_neg_of_neg_of_pos hneg hW, hμ, this]
  have hu00 : 0 ≤ u0 := by
    have : 0 ≤ u0 * (g * y - j ^ 2) := by
      rw [hu0]; have hk0 : 0 ≤ k := by linarith only [hj0, hjk]
      positivity
    exact nonneg_of_mul_nonneg_left this hΔ
  have hv00 : 0 ≤ v0 := by
    have : 0 ≤ v0 * (g * y - j ^ 2) := by
      rw [hv0]; have hk0 : 0 ≤ k := by linarith only [hj0, hjk]
      positivity
    exact nonneg_of_mul_nonneg_left this hΔ
  have hK : 1 < Yf x 3 1 + Yf x 3 2 := by linarith only [hmh', hm, hh]
  obtain ⟨I8, hI8, hI80, hI81, W1, W2, W3⟩ := views117 c hp1 hK hqe he1
  have hA0eq : ⟪V3_103 x 1 0 0, V3_103 x (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2)⟫ =
      Gm x 1 1 * (Yf x 3 0 * g + (1 - Yf x 3 1) * i - Yf x 3 2 * j) := by
    rw [ipV_103, hg, hi, hj]; ring
  have hC0eq : ⟪V3_103 x 0 0 1, V3_103 x (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2)⟫ =
      Gm x 1 1 * (Yf x 3 2 * y + (1 - Yf x 3 1) * k - Yf x 3 0 * j) := by
    rw [ipV_103, hj, hk, hy]; ring
  have V1' : ∀ x0 : ℝ, 0 < x0 → x0 < I8 → i < k * x0 → False := by
    intro x0 h0 h1 h2
    refine W1 x0 h0 h1 ?_
    rw [hk, hi]; linarith only [mul_lt_mul_of_pos_right h2 g11]
  have V2' : ∀ x0 : ℝ, 0 < x0 → x0 < I8 → k * x0 < i →
      Yf x 3 0 * g + (1 - Yf x 3 1) * i - Yf x 3 2 * j <
        (Yf x 3 2 * y + (1 - Yf x 3 1) * k - Yf x 3 0 * j) * x0 → False := by
    intro x0 h0 h1 h2 h3
    refine W2 x0 h0 h1 ?_ ?_
    · rw [hk, hi]; linarith only [mul_lt_mul_of_pos_right h2 g11]
    · rw [hA0eq, hC0eq]; have := mul_lt_mul_of_pos_left h3 g11; linarith only [this]
  have V3' : ∀ x0 : ℝ, I8 < x0 → x0 < 1 →
      (Yf x 3 2 * y + (1 - Yf x 3 1) * k - Yf x 3 0 * j) * x0 <
        Yf x 3 0 * g + (1 - Yf x 3 1) * i - Yf x 3 2 * j → i < k * x0 → False := by
    intro x0 h0 h1 h2 h3
    refine W3 x0 h0 h1 ?_ ?_
    · rw [hA0eq, hC0eq]; have := mul_lt_mul_of_pos_left h2 g11; linarith only [this]
    · rw [hk, hi]; linarith only [mul_lt_mul_of_pos_right h3 g11]
  have hsh := shape_103e (A95.hp3 F) c.hr1 c.hq hs ht hb hcc (yf52_pos F) ha hm hh hmh' hμ0 (ν := u0 + v0) (by linarith only [hu00, hv00]) hr0
    hcap1 (by linarith only [hcap2]) (yf51_pos F) h5a h5b e1 e2 e3
  have hn : 1 < Yf x 3 0 + (Yf x 3 1 + Yf x 3 2 - 1) := by
    linarith only [hsh, mul_nonneg hr0.le hμ0]
  exact final117 hg0 hi0 hj0 hjk hW hY2 hΔ (A95.hp3 F) hp1 (yf31_pos F) c.hq hr0 c.hr1 (yf52_pos F) (yf50_pos F) (yf51_pos F) hqe hn hμ hsh hA hδ
    c.hde hB5' hG hA0 hP5 (by linarith only [hcap2]) hu0 hv0 h1 hA108' hI8 hI80 V1' V2' V3'


/-! ### the e = q = 1 stratum -/

def c25061 : ZMod 5 → Fin 7 := ![2, 5, 0, 6, 1]
theorem c25061_inj : Function.Injective c25061 := by decide
theorem c25061_cyc : S0xCycUD s0x_S24 c25061 {0, 1, 2} {3, 4, 5, 6, 7, 8} := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- facet signs of the lex view `(V A - C, -x5)` at `q = e = 1` -/
theorem sgn126 (c : Ctx F s t) (hK : 1 < Yf x 3 1 + Yf x 3 2) (hV0 : 0 < Vq103 F)
    (hq1 : Yf x 3 1 = 1) (he1 : Yf x 5 1 = 1) :
    0 < ⟪F.N 0, V3_103 x (Vq103 F) 0 (-1)⟫ ∧
    (⟪F.N 1, V3_103 x (Vq103 F) 0 (-1)⟫ = 0 ∧
      0 < ⟪F.N 1, V3_103 x (-(Yf x 5 0)) (-(Yf x 5 1)) (-(Yf x 5 2))⟫) ∧
    0 < ⟪F.N 2, V3_103 x (Vq103 F) 0 (-1)⟫ ∧
    (⟪F.N 3, V3_103 x (Vq103 F) 0 (-1)⟫ = 0 ∧
      ⟪F.N 3, V3_103 x (-(Yf x 5 0)) (-(Yf x 5 1)) (-(Yf x 5 2))⟫ < 0) ∧
    ⟪F.N 4, V3_103 x (Vq103 F) 0 (-1)⟫ < 0 ∧ ⟪F.N 5, V3_103 x (Vq103 F) 0 (-1)⟫ < 0 ∧
    (⟪F.N 6, V3_103 x (Vq103 F) 0 (-1)⟫ = 0 ∧
      ⟪F.N 6, V3_103 x (-(Yf x 5 0)) (-(Yf x 5 1)) (-(Yf x 5 2))⟫ < 0) ∧
    ⟪F.N 7, V3_103 x (Vq103 F) 0 (-1)⟫ < 0 ∧ ⟪F.N 8, V3_103 x (Vq103 F) 0 (-1)⟫ < 0 := by
  have hV1 := Vq103_lt_one F
  have hU1 := Uq103_lt_one F
  have he0 := yf51_pos F
  have n2C : F.f 2 (x 6) - F.f 2 (x 1) < 0 := by
    have := n2_C_neg F c.hde (yf52_pos F); rwa [F.inner_sub] at this
  have A3 : 0 < -F.f 3 (x 1) := neg_pos.2 (F.neg 3 1 (by decide))
  have hVe : Vq103 F * (-F.f 3 (x 1)) = F.f 3 (x 6) - F.f 3 (x 1) := by
    unfold Vq103; exact div_mul_cancel₀ _ A3.ne'
  have hUe : Uq103 F * (-F.f 3 (x 1)) = F.f 3 (x 2) - F.f 3 (x 1) := by
    unfold Uq103; exact div_mul_cancel₀ _ A3.ne'
  have inc5 := inc_103 F 5 (Or.inr rfl)
  have a7 := a7_103 F (A95.hp3 F) hK
  have hd := yf50_pos F
  have hf := yf52_pos F
  have hfr := f_lt_r c
  have hdp := c.dp
  have z62 := F.zero 6 2 (by decide)
  have z63 := F.zero 6 3 (by decide)
  have z65 := F.zero 6 5 (by decide)
  have n61 := F.neg 6 1 (by decide)
  have hE3 := ex_103 F 6 3
  have hE5 := ex_103 F 6 5
  rw [z63, z62, hq1] at hE3
  rw [z65, z62, he1] at hE5
  have G1 : Yf x 3 0 * (F.f 6 (x 0) - F.f 6 (x 1)) + Yf x 3 2 * (F.f 6 (x 6) - F.f 6 (x 1)) = 0 := by
    linarith [hE3]
  have G2 : Yf x 5 0 * (F.f 6 (x 0) - F.f 6 (x 1)) + Yf x 5 2 * (F.f 6 (x 6) - F.f 6 (x 1)) = 0 := by
    linarith [hE5]
  have hD' : 0 < Yf x 5 0 * Yf x 3 2 - Yf x 3 0 * Yf x 5 2 := by
    linarith only [mul_pos hd (sub_pos.2 hfr), mul_pos hf (sub_pos.2 hdp)]
  have hα : F.f 6 (x 0) - F.f 6 (x 1) = 0 := by
    have : (F.f 6 (x 0) - F.f 6 (x 1)) * (Yf x 5 0 * Yf x 3 2 - Yf x 3 0 * Yf x 5 2) = 0 := by
      linear_combination Yf x 3 2 * G2 - Yf x 5 2 * G1
    exact (mul_eq_zero.1 this).resolve_right hD'.ne'
  have hγ : F.f 6 (x 6) - F.f 6 (x 1) = 0 := by
    have : (F.f 6 (x 6) - F.f 6 (x 1)) * (Yf x 5 0 * Yf x 3 2 - Yf x 3 0 * Yf x 5 2) = 0 := by
      linear_combination Yf x 5 0 * G1 - Yf x 3 0 * G2
    exact (mul_eq_zero.1 this).resolve_right hD'.ne'
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [fv_103, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]
    linarith only [F.neg 0 6 (by decide)]
  · rw [fv_103, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]; ring
  · rw [fv_103, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    linarith only [mul_pos he0 (neg_pos.2 (F.neg 1 2 (by decide)))]
  · rw [fv_103, F.zero 2 0 (by decide)]
    linarith [mul_pos hV0 (neg_pos.2 (F.neg 2 1 (by decide)))]
  · rw [fv_103, F.zero 3 0 (by decide)]; linarith
  · rw [fv_103, F.zero 3 0 (by decide)]
    have key : (-(Yf x 5 0)) * (0 - F.f 3 (x 1)) + (-(Yf x 5 1)) * (F.f 3 (x 2) - F.f 3 (x 1)) +
        (-(Yf x 5 2)) * (F.f 3 (x 6) - F.f 3 (x 1)) = -(-F.f 3 (x 1)) := by
      linear_combination (Yf x 5 1) * hUe + (Yf x 5 2) * hVe + (-(-F.f 3 (x 1))) * inc5
    rw [key]; linarith
  · rw [fv_103, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
    linarith only [mul_pos (sub_pos.2 hV1) (neg_pos.2 (F.neg 4 1 (by decide)))]
  · rw [fv_103, F.zero 5 1 (by decide), F.zero 5 6 (by decide)]
    linarith only [mul_pos hV0 (neg_pos.2 (F.neg 5 0 (by decide)))]
  · rw [fv_103, hα, hγ]; ring
  · rw [fv_103, hα, hγ, z62]
    linarith only [mul_pos he0 (neg_pos.2 n61)]
  · rw [fv_103, F.zero 7 6 (by decide)]
    linarith only [mul_pos hV0 (neg_pos.2 a7), neg_pos.2 (F.neg 7 1 (by decide))]
  · rw [fv_103, F.zero 8 6 (by decide)]
    linarith only [mul_pos hV0 (neg_pos.2 (F.neg 8 0 (by decide))), mul_pos (sub_pos.2 hV1) (neg_pos.2 (F.neg 8 1 (by decide)))]

theorem lex126 (c : Ctx F s t) (hK : 1 < Yf x 3 1 + Yf x 3 2) (hV0 : 0 < Vq103 F)
    (hq1 : Yf x 3 1 = 1) (he1 : Yf x 5 1 = 1)
    (h61 : ⟪x 6, V3_103 x (Vq103 F) 0 (-1)⟫ < ⟪x 1, V3_103 x (Vq103 F) 0 (-1)⟫)
    (h12 : ⟪x 1, V3_103 x (Vq103 F) 0 (-1)⟫ < ⟪x 2, V3_103 x (Vq103 F) 0 (-1)⟫)
    (h25 : ⟪x 2, V3_103 x (Vq103 F) 0 (-1)⟫ < ⟪x 5, V3_103 x (Vq103 F) 0 (-1)⟫) :
    Gen.LexAny F := by
  obtain ⟨s0, ⟨s1, s1'⟩, s2, ⟨s3, s3'⟩, s4, s5, ⟨s6, s6'⟩, s7, s8⟩ := sgn126 c hK hV0 hq1 he1
  refine ⟨5, inferInstance, c25061, {0, 1, 2}, {3, 4, 5, 6, 7, 8}, V3_103 x (Vq103 F) 0 (-1),
    V3_103 x (-(Yf x 5 0)) (-(Yf x 5 1)) (-(Yf x 5 2)), V3_103 x 0 1 0, by norm_num, c25061_inj,
    c25061_cyc, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact lp0_103 s0
    · exact lp1_103 s1 s1'
    · exact lp0_103 s2
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lp1_103 (by rw [s3]; simp) (neg_pos.2 s3')
    · exact lp0_103 (neg_pos.2 s4)
    · exact lp0_103 (neg_pos.2 s5)
    · exact lp1_103 (by rw [s6]; simp) (neg_pos.2 s6')
    · exact lp0_103 (neg_pos.2 s7)
    · exact lp0_103 (neg_pos.2 s8)
  · exact robUniLex_of_cnf _ [[(3, 4)], [(4, 0)], [(0, 1)]]
      ⟨Or.inl (by simp only [c25061, Nat.cast_ofNat, Matrix.cons_val]; linarith),
       Or.inl (by simp only [c25061, Nat.cast_ofNat, Nat.cast_zero, Matrix.cons_val]; linarith),
       Or.inl (by simp only [c25061, Nat.cast_zero, Nat.cast_one, Matrix.cons_val]; linarith)⟩ (by decide)

set_option maxHeartbeats 8000000 in
/-- `e = q = 1` is closed (Astra A126: `i < k`, then the five-cycle `2-5-0-6-1` of the view `(VA - C, -x5)`). -/
theorem eq_q_one_closed (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) (hkk : Gm x 1 2 < Gm x 0 2)
    (hB5 : B5x x ≤ 0)
    (hA108 : Yf x 5 1 * (Gm x 1 1 - Gm x 0 1) < Yf x 5 0 * (Gm x 0 0 - Gm x 0 1))
    (hq1e : Yf x 3 1 = 1) (he1e : Yf x 5 1 = 1) : False := by
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F c.hCR.1
  have g22 := Gm22_pos (x := x) F
  have det12 := (Minimality.A590.gram_facts F c.hCR.1).2.2.2.2.2.2
  have det01 := (Minimality.FootView012b.v012_pos_of_ob1 F c.hCR.1).2.2.1
  have det02 := det02_103f F
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact det01.ne'
  have hs : 0 < s := c.hCR.2.2.2.2.1
  have ht : 0 < t := c.hCR.2.2.2.2.2.1
  obtain ⟨e1, e2, e3⟩ := quad_103 c
  obtain ⟨m, h, hm, hh, ort0, hmh, h5a, h5b⟩ := foot_kj c
  have ha := a_lt_one_103f c hp1
  have hb : 0 < Yf x 4 1 := by
    have := (M4.type24OfFac F).X2_pos (v := 4) (by decide)
    rwa [(TailK1aClose.yf_obl F 4).2.1]
  have hcc : 0 < Yf x 4 2 := by
    have := (M4.type24OfFac F).X6_pos (v := 4) (by decide)
    rwa [(TailK1aClose.yf_obl F 4).2.2]
  have hr0 : 0 < Yf x 3 2 := lt_trans (yf52_pos F) (f_lt_r c)
  have h4 := (Minimality.A8.pkg2 c.hCR c.hr).2.1
  rw [h012_eq F hM22] at h4
  have hμM : mu012 x * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) =
      (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) := by
    rw [mu012_eq]; exact div_mul_cancel₀ _ det01.ne'
  obtain ⟨μ', hμ'M, h4'⟩ := cap2_kj c det02
  have rG := guard_raw_kj c
  have rP := p5_raw_kj c
  have rA := a20_raw_kj c
  have rA0 := A0_raw_kj c
  have hlam := lam_103 F
  have hV := Vq103_pos c hp1
  rw [ipV_103] at rG rP rA rA0
  obtain ⟨g, hg⟩ : ∃ g, Gm x 0 0 = g * Gm x 1 1 := ⟨Gm x 0 0 / Gm x 1 1, (div_mul_cancel₀ _ g11.ne').symm⟩
  obtain ⟨y, hy⟩ : ∃ y, Gm x 2 2 = y * Gm x 1 1 := ⟨Gm x 2 2 / Gm x 1 1, (div_mul_cancel₀ _ g11.ne').symm⟩
  obtain ⟨i, hi⟩ : ∃ i, Gm x 0 1 = -(i * Gm x 1 1) :=
    ⟨-(Gm x 0 1 / Gm x 1 1), by rw [neg_mul, div_mul_cancel₀ _ g11.ne', neg_neg]⟩
  obtain ⟨j, hj⟩ : ∃ j, Gm x 0 2 = -(j * Gm x 1 1) :=
    ⟨-(Gm x 0 2 / Gm x 1 1), by rw [neg_mul, div_mul_cancel₀ _ g11.ne', neg_neg]⟩
  obtain ⟨k, hk⟩ : ∃ k, Gm x 1 2 = -(k * Gm x 1 1) :=
    ⟨-(Gm x 1 2 / Gm x 1 1), by rw [neg_mul, div_mul_cancel₀ _ g11.ne', neg_neg]⟩
  have hi0 : 0 ≤ i := by
    by_contra hn; push Not at hn
    rw [hi] at g01; linarith only [g01, mul_pos (neg_pos.2 hn) g11]
  have hj0 : 0 ≤ j := by
    by_contra hn; push Not at hn
    rw [hj] at g02; linarith only [g02, mul_pos (neg_pos.2 hn) g11]
  have hjk : j < k := by
    by_contra hn; push Not at hn
    rw [hk, hj] at hkk; linarith only [hkk, mul_nonneg (sub_nonneg.2 hn) g11.le]
  have hG2 : 0 < Gm x 1 1 ^ 2 := by positivity
  have hW : 0 < g - i ^ 2 := by
    have : 0 < Gm x 1 1 ^ 2 * (g - i ^ 2) := by
      have e : Gm x 1 1 ^ 2 * (g - i ^ 2) = Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := by rw [hg, hi]; ring
      rw [e]; exact det01
    exact pos_of_mul_pos_right this hG2.le
  have hY2 : 0 < y - k ^ 2 := by
    have : 0 < Gm x 1 1 ^ 2 * (y - k ^ 2) := by
      have e : Gm x 1 1 ^ 2 * (y - k ^ 2) = Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2 := by rw [hk, hy]; ring
      rw [e]; exact det12
    exact pos_of_mul_pos_right this hG2.le
  have hΔ : 0 < g * y - j ^ 2 := by
    have : 0 < Gm x 1 1 ^ 2 * (g * y - j ^ 2) := by
      have e : Gm x 1 1 ^ 2 * (g * y - j ^ 2) = Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2 := by rw [hg, hy, hj]; ring
      rw [e]; exact det02
    exact pos_of_mul_pos_right this hG2.le
  have hμ : mu012 x * (g - i ^ 2) = (1 + i) * j + (g + i) * k := by
    have : Gm x 1 1 ^ 2 * (mu012 x * (g - i ^ 2) - ((1 + i) * j + (g + i) * k)) = 0 := by
      rw [hg, hi, hj, hk] at hμM; linear_combination hμM
    have := (mul_eq_zero.1 this).resolve_left hG2.ne'
    linarith only [this]
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 * (g * y - j ^ 2) = i * y + j * k := ⟨_, div_mul_cancel₀ _ hΔ.ne'⟩
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 * (g * y - j ^ 2) = g * k + i * j := ⟨_, div_mul_cancel₀ _ hΔ.ne'⟩
  have hμ'eq : μ' = u0 + v0 := by
    have h1 : Gm x 1 1 ^ 2 * (μ' * (g * y - j ^ 2) - ((y + j) * i + (g + j) * k)) = 0 := by
      rw [hg, hy, hi, hj, hk] at hμ'M; linear_combination hμ'M
    have h2 := (mul_eq_zero.1 h1).resolve_left hG2.ne'
    have h3 : (μ' - (u0 + v0)) * (g * y - j ^ 2) = 0 := by linear_combination h2 - hu0 - hv0
    have := (mul_eq_zero.1 h3).resolve_right hΔ.ne'
    linarith only [this]
  rw [hμ'eq] at h4'
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = Yf x 3 2 - A20.a20Lam F := ⟨_, rfl⟩
  have hA : Yf x 3 0 * (g + i) ≤ (1 + i) * ((Yf x 3 1 + Yf x 3 2 - 1) - δ) - (k - j) * δ := by
    have h0 : Gm x 1 1 * (Yf x 3 0 * (g + i) - ((1 + i) * ((Yf x 3 1 + Yf x 3 2 - 1) - δ) - (k - j) * δ)) ≤ 0 := by
      rw [hδd]; rw [hg, hi, hj, hk, hy] at rA; linarith only [rA]
    have := nonpos_of_scale_103f g11 h0
    linarith only [this]
  have hδ : δ * (Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1) =
      (Yf x 3 0 + (Yf x 3 1 + Yf x 3 2 - 1)) * Yf x 5 2 := by rw [hδd]; exact hlam
  have hG : ipn g i j k y (Yf x 3 0 - 1) (Yf x 3 1) (Yf x 3 2) (Yf x 3 0) (Yf x 3 1) (Yf x 3 2 - 1) ≤ 0 := by
    apply nonpos_of_scale_103f g11
    rw [hg, hi, hj, hk, hy] at rG; unfold ipn; linarith only [rG]
  have hP5 : ipn g i j k y (Yf x 5 0 - 1) (Yf x 5 1) (Yf x 5 2) (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2) ≤ 0 := by
    apply nonpos_of_scale_103f g11
    rw [hg, hi, hj, hk, hy] at rP; unfold ipn; linarith only [rP]
  have hA0 : 0 < Yf x 3 0 * g + (1 - Yf x 3 1) * i - Yf x 3 2 * j := by
    have : 0 < Gm x 1 1 * (Yf x 3 0 * g + (1 - Yf x 3 1) * i - Yf x 3 2 * j) := by
      rw [hg, hi, hj, hk, hy] at rA0; linarith only [rA0]
    exact pos_of_mul_pos_right this g11.le
  have hB5' : (1 - Yf x 5 1 - Yf x 5 2) * (y - k ^ 2) + Yf x 5 0 * ((y + k) * i + (1 + k) * j) ≤ 0 := by
    apply nonpos_of_scale_103f hG2
    unfold B5x at hB5; rw [hi, hj, hk, hy] at hB5; linarith only [hB5]
  have h1 : Yf x 3 0 * (g * k + i * j) ≤ Yf x 3 1 * (i * k + j) := by
    have h := ineq5 c hkk
    have h0 : Gm x 1 1 ^ 2 * (Yf x 3 0 * (g * k + i * j) - Yf x 3 1 * (i * k + j)) ≤ 0 := by
      rw [hg, hi, hj, hk] at h; linarith only [h]
    have := nonpos_of_scale_103f hG2 h0
    linarith only [this]
  have hA108' : Yf x 5 1 * (1 + i) < Yf x 5 0 * (g + i) := by
    have : Gm x 1 1 * (Yf x 5 1 * (1 + i)) < Gm x 1 1 * (Yf x 5 0 * (g + i)) := by
      rw [hg, hi] at hA108; linarith only [hA108]
    exact lt_of_mul_lt_mul_left this g11.le
  have hcap1 : 1 - Yf x 4 0 + Yf x 4 2 * mu012 x ≤ Yf x 4 1 := by linarith only [h4]
  have hcap2 : 1 - Yf x 5 0 + Yf x 5 1 * (u0 + v0) ≤ Yf x 5 2 := by linarith only [h4']
  have hmh' : m + h = Yf x 3 1 + Yf x 3 2 - 1 := hmh
  have hg0 : 0 < g := by have := sq_nonneg i; linarith only [hW, this]
  have hy0 : 0 < y := by have := sq_nonneg k; linarith only [hY2, this]
  have hμ0 : 0 ≤ mu012 x := by
    by_contra hneg; push Not at hneg
    have : 0 ≤ (1 + i) * j + (g + i) * k := by
      have hk0 : 0 ≤ k := by linarith only [hj0, hjk]
      positivity
    linarith only [mul_neg_of_neg_of_pos hneg hW, hμ, this]
  have hu00 : 0 ≤ u0 := by
    have : 0 ≤ u0 * (g * y - j ^ 2) := by
      rw [hu0]; have hk0 : 0 ≤ k := by linarith only [hj0, hjk]
      positivity
    exact nonneg_of_mul_nonneg_left this hΔ
  have hv00 : 0 ≤ v0 := by
    have : 0 ≤ v0 * (g * y - j ^ 2) := by
      rw [hv0]; have hk0 : 0 ≤ k := by linarith only [hj0, hjk]
      positivity
    exact nonneg_of_mul_nonneg_left this hΔ
  have hK : 1 < Yf x 3 1 + Yf x 3 2 := by linarith only [hmh', hm, hh]
  have hsh := shape_103e (A95.hp3 F) c.hr1 c.hq hs ht hb hcc (yf52_pos F) ha hm hh hmh' hμ0 (ν := u0 + v0) (by linarith only [hu00, hv00]) hr0
    hcap1 (by linarith only [hcap2]) (yf51_pos F) h5a h5b e1 e2 e3
  have hn : 1 < Yf x 3 0 + (Yf x 3 1 + Yf x 3 2 - 1) := by
    linarith only [hsh, mul_nonneg hr0.le hμ0]
  have hV1 := Vq103_lt_one F
  have hI3 := inc_103 F 3 (Or.inl rfl)
  have hI5 := inc_103 F 5 (Or.inr rfl)
  obtain ⟨hik, h10⟩ := scal126 hg0 hi0 hj0 hjk hW hY2 hΔ (A95.hp3 F) hp1 (yf31_pos F) c.hq hr0 c.hr1 (yf52_pos F) (yf50_pos F) (yf51_pos F)
    (by rw [hq1e, he1e]) hn hμ hsh hA hδ c.hde hB5' hG hA0 hP5 (by linarith only [hcap2]) hu0 hv0 h1
    hA108' hq1e he1e hV hI3 hI5
  have e61 : x 6 - x 1 = V3_103 x 0 0 1 := by unfold V3_103; module
  have e21 : x 2 - x 1 = V3_103 x 0 1 0 := by unfold V3_103; module
  have e52 : x 5 - x 2 = V3_103 x (Yf x 5 0) (Yf x 5 1 - 1) (Yf x 5 2) := by
    unfold V3_103
    rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, a88_xi_eq F 5]; module
  have z61 : ⟪x 6 - x 1, V3_103 x (Vq103 F) 0 (-1)⟫ = Gm x 0 2 * Vq103 F - Gm x 2 2 := by
    rw [e61, ipV_103]; ring
  have z21 : ⟪x 2 - x 1, V3_103 x (Vq103 F) 0 (-1)⟫ = Gm x 0 1 * Vq103 F - Gm x 1 2 := by
    rw [e21, ipV_103]; ring
  have z52 : ⟪x 5 - x 2, V3_103 x (Vq103 F) 0 (-1)⟫ =
      Yf x 5 0 * Vq103 F * Gm x 0 0 + (Yf x 5 1 - 1) * Vq103 F * Gm x 0 1 +
        (Yf x 5 2 * Vq103 F - Yf x 5 0) * Gm x 0 2 - (Yf x 5 1 - 1) * Gm x 1 2 - Yf x 5 2 * Gm x 2 2 := by
    rw [e52, ipV_103]; ring
  have hik' : 0 < k - i * Vq103 F := by linarith only [hik, mul_nonneg hi0 (sub_nonneg.2 hV1.le)]
  have l61 : ⟪x 6 - x 1, V3_103 x (Vq103 F) 0 (-1)⟫ < 0 := by
    rw [z61, hj, hy]
    linarith only [mul_nonneg (mul_nonneg hj0 hV.le) g11.le, mul_pos hy0 g11]
  have l12 : 0 < ⟪x 2 - x 1, V3_103 x (Vq103 F) 0 (-1)⟫ := by
    rw [z21, hi, hk]; linarith only [mul_pos hik' g11]
  have l25 : 0 < ⟪x 5 - x 2, V3_103 x (Vq103 F) 0 (-1)⟫ := by
    rw [z52, he1e, hg, hi, hj, hk, hy]
    linarith only [mul_pos h10 g11]
  rw [inner_sub_left] at l61 l12 l25
  exact c.hCR.2.1.1.2.2.2.1 (lex126 c hK hV hq1e he1e (by linarith only [l61]) (by linarith only [l12])
    (by linarith only [l25]))

/-- the guard `e <= q` (Astra A126 + A117) -/
theorem guard_eq_le_117 (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) (hkk : Gm x 1 2 < Gm x 0 2)
    (hB5 : B5x x ≤ 0) (hqe : Yf x 5 1 ≤ Yf x 3 1)
    (hA108 : Yf x 5 1 * (Gm x 1 1 - Gm x 0 1) < Yf x 5 0 * (Gm x 0 0 - Gm x 0 1)) : False := by
  rcases lt_or_ge (Yf x 5 1) 1 with he | he
  · exact ctx117 c hp1 hkk hB5 hqe hA108 he
  · have hq := c.hq
    exact eq_q_one_closed c hp1 hkk hB5 hA108 (by linarith) (by linarith)

end Geo

end Minimality.A117N
