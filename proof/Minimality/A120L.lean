module

public import MathlibSubset
public import Minimality.A91

@[expose] public section

set_option autoImplicit false

namespace Minimality.A120L

/-- A120 (11): the expansion identity of `q(r-δ) - P(r-qF)(1+uz)` -/
private theorem expand_11 {q r δ c0 F u z n : ℝ} (hδ : δ = n * u) (hα : F * (1 - u * (1 - z)) = u) :
    q * (r - δ) - (q - (1 - c0) * ((1 - r) + δ)) * (r - q * F) * (1 + u * z) =
      (1 - c0) * (1 - r) * (r - δ) + u * ((q - (1 - c0) * ((1 - r) + δ)) * (q * (1 + F) - r * z)
        + n * ((1 - q) - c0)) := by
  subst hδ
  linear_combination ((q - (1 - c0) * ((1 - r) + n * u)) * q) * hα

/-- elementary quadratic inequality -/
private theorem quad_aux {a b L z : ℝ} (ha : 0 < a) (hab : 1 ≤ 4 * a * b) : L * z ≤ a * L ^ 2 + b * z ^ 2 := by
  have h : 0 ≤ 4 * a * (a * L ^ 2 + b * z ^ 2 - L * z) := by
    linarith only [sq_nonneg (2 * a * L - z), mul_nonneg (sq_nonneg z) (sub_nonneg.2 hab)]
  have := nonneg_of_mul_nonneg_right h (by linarith)
  linarith

/-- A120 (21)+(23): the p-free part -/
private theorem part23 {K q α z L : ℝ} (hK : 1 / 2 < K) (hK1 : K < 1) (hz0 : 0 < z) (hz1 : z < 1)
    (hq : 1 - z / 2 < q) (hα : 1 - z / 2 < α) (B : ℝ) (hB : K * z * (K + z) < B * (1 + K)) :
    K * L * z ≤ K * α * L ^ 2 + q * B * z := by
  have h4 : 1 ≤ 4 * α * (q * (K + z) / (1 + K)) := by
    have h1 : 4 * α * q ≥ (2 - z) ^ 2 := by
      nlinarith only [mul_pos (by linarith only [hα] : (0:ℝ) < α - (1 - z/2)) (by linarith only [hq] : (0:ℝ) < q - (1 - z/2)), hα, hq, hK,
      hK1, hz1]
    have h2 : (K + z) / (1 + K) ≥ (1 + 2 * z) / 3 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith only [hK, hz1]
    have h3 : (2 - z) ^ 2 * (1 + 2 * z) ≥ 3 := by
      nlinarith only [mul_nonneg (sub_nonneg.2 hz1.le) (by nlinarith only [hK, hK1, hz0, hz1] : (0:ℝ) ≤ 1 + 5 * z - 2 * z ^ 2), hK, hK1,
      hz0, hz1]
    have hq0 : 0 < q := by linarith
    calc (1:ℝ) ≤ (2 - z) ^ 2 * ((1 + 2 * z) / 3) := by nlinarith only [h3]
      _ ≤ (4 * α * q) * ((K + z) / (1 + K)) := by
          apply mul_le_mul h1 h2 (by positivity) (by nlinarith only [h1])
      _ = 4 * α * (q * (K + z) / (1 + K)) := by ring
  have hB' : K * z * (K + z) / (1 + K) < B := by rw [div_lt_iff₀ (by linarith)]; exact hB
  have hqB : q * (K * z * (K + z) / (1 + K)) ≤ q * B := mul_le_mul_of_nonneg_left hB'.le (by linarith)
  have := quad_aux (L := L) (z := z) (a := α) (b := q * (K + z) / (1 + K)) (by linarith) h4
  have hb : K * (q * (K + z) / (1 + K) * z ^ 2) = q * (K * z * (K + z) / (1 + K)) * z := by ring
  linarith only [hb, mul_le_mul_of_nonneg_left this (by linarith only [hK, hK1] : 0 ≤ K), mul_le_mul_of_nonneg_right hqB hz0.le]



set_option maxHeartbeats 4000000 in
/-- A120 (17) (contradiction form) -/
private theorem ineq17 {p q r δ c0 F u z n : ℝ}
    (hn : n = p + q + r - 1) (hp0 : 0 < p) (hpK : p < q + r - 1) (hq1 : q ≤ 1) (hr1 : r < 1)
    (hz0 : 0 < z) (hz1 : z < 1) (hF : 0 < F) (hu0 : 0 < u) (hδ : δ = n * u)
    (hα : F * (1 - u * (1 - z)) = u) (hn1 : 1 < n)
    (h5 : (p + δ) * (n * c0 + (1 - q)) < p ^ 2) (hqw : q * (F * z) ≤ 1 - q)
    (h13 : δ * (1 - z) < p * z → q * c0 * z ≤ (1 - z) * ((1 - q) + q * (F * z))) :
    n * c0 < p * (1 - z) + (q + r - 1) * (1 - q) + p * u * z * (q + (1 - z)) := by
  by_contra H2
  push Not at H2
  obtain ⟨K, hK⟩ : ∃ K, K = q + r - 1 := ⟨_, rfl⟩
  rw [← hK] at H2 hpK
  have hnK : n = p + K := by rw [hn, hK]; ring
  have hKq : K ≤ q := by linarith
  have hK1 : K < 1 := by linarith
  have hK2 : 1 / 2 < K := by linarith
  have hq0 : 0 < q := by linarith
  have hl0 : 0 ≤ 1 - q := by linarith
  have hα0 : 0 < 1 - u * (1 - z) := by
    exact pos_of_mul_pos_right (hα.symm ▸ hu0) hF.le
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hnpos : 0 < n := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E * (p + δ) = p * δ := ⟨p * δ / (p + δ), by field_simp⟩
  have hE0 : 0 < E := by
    have : 0 < E * (p + δ) := by rw [hE]; positivity
    exact pos_of_mul_pos_left this (by positivity) |> fun h => by simpa using h
  have c1 : n * c0 + (1 - q) + E < p := by
    have : (p + δ) * (n * c0 + (1 - q) + E) < (p + δ) * p := by linarith only [h5, hE]
    exact lt_of_mul_lt_mul_left this (by positivity)
  have hnn : 0 ≤ p * u * z * (q + (1 - z)) := by
    have : 0 < q + (1 - z) := by linarith
    positivity
  have hKl : 0 ≤ K * (1 - q) := mul_nonneg (by linarith) hl0
  have hpL : p * (1 - z) < p - E := by linarith only [c1, H2, hnn, hKl, hl0]
  have hLp : (1 - z) * (p + δ) < p := by
    have : p * ((1 - z) * (p + δ)) < p * p := by linarith only [mul_lt_mul_of_pos_right hpL (add_pos hp0 hδ0), hE]
    exact lt_of_mul_lt_mul_left this hp0.le
  have hδLp : δ * (1 - z) < p * z := by linarith only [hLp]
  have hδLE : δ * (1 - z) < E := by
    have h0 := mul_lt_mul_of_pos_left hLp hδ0
    have : δ * (1 - z) * (p + δ) < E * (p + δ) := by rw [hE]; linarith [h0]
    exact lt_of_mul_lt_mul_right this (by positivity)
  have hc := h13 hδLp
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ * q = 1 - q := ⟨(1 - q) / q, by field_simp⟩
  have hρ0 : 0 ≤ ρ := nonneg_of_mul_nonneg_left (hρ.symm ▸ hl0) hq0
  have hc' : c0 * z ≤ (1 - z) * (ρ + F * z) := by
    have : q * (c0 * z) ≤ q * ((1 - z) * (ρ + F * z)) := by linarith only [hc, congrArg ((1 - z) * ·) hρ]
    exact le_of_mul_le_mul_left this hq0
  -- (18)
  have h18 : (1 + K) * (1 - q) + E < p * z := by linarith only [c1, H2, hnn]
  have hl2 : 2 * (1 - q) < z := by
    apply lt_of_mul_lt_mul_left (a := K) _ (by linarith only [hK2] : 0 ≤ K)
    linarith only [h18, hE0, mul_nonneg (sub_nonneg.2 hK1.le) hl0,
      mul_lt_mul_of_pos_right hpK hz0]
  have hpn : 2 * p < n := by linarith
  have huL : 2 * (u * (1 - z)) < z := by
    have hnu : n * (u * (1 - z)) < p * z := by
      rw [hδ] at hδLp
      simpa only [mul_assoc] using hδLp
    have hpu := mul_lt_mul_of_pos_right hpn (mul_pos hu0 (sub_pos.2 hz1))
    exact lt_of_mul_lt_mul_left (by linarith only [hnu, hpu]) hp0.le
  have hq19 : 1 - z / 2 < q := by linarith
  have hα19 : 1 - z / 2 < 1 - u * (1 - z) := by linarith
  -- B
  obtain ⟨B, hB⟩ : ∃ B, q * B = q * K - (n - q) * (1 - z) := ⟨(q * K - (n - q) * (1 - z)) / q, by field_simp⟩
  have hB1 : K * z * (K + z) < B * (1 + K) := by
    have hqB : q * (K * z - (1 - q) * (1 - z)) ≤ q * B := by
      rw [hB, hnK]
      have : 0 ≤ (1 - z) * ((2 - q) * (q - K)) := by
        apply mul_nonneg (by linarith only [hz1, hn, hq1, hr1, hn1, hpK, hK]); apply mul_nonneg (by linarith only [hz1, hn, hq1, hr1, hn1, hpK, hK]) (by linarith only [hz1, hn, hq1, hr1, hn1, hpK, hK])
      linarith only [this, mul_nonneg (sub_nonneg.2 hz1.le) (sub_nonneg.2 hpK.le)]
    have hB2 : K * z - (1 - q) * (1 - z) ≤ B := le_of_mul_le_mul_left hqB hq0
    have hlz : (1 - q) * (1 + K) < K * z := by linarith only [h18, hE0, mul_lt_mul_of_pos_right hpK hz0]
    linarith only [mul_le_mul_of_nonneg_right hB2 (by linarith only [hK2] : 0 ≤ 1 + K), mul_pos (sub_pos.2 hz1) (sub_pos.2 hlz)]
  have hB0 : 0 < B := by
    have : 0 < B * (1 + K) := lt_trans (by positivity) hB1
    exact pos_of_mul_pos_left this (by linarith) |> fun h => by simpa using h
  have h23 : n * (1 - z) * z ≤ n * (1 - u * (1 - z)) * (1 - z) ^ 2 + p * (1 - u * (1 - z)) * z * (q + (1 - z)) + q * B * z := by
    have hK' := part23 (K := K) (q := q) (α := 1 - u * (1 - z)) (z := z) (L := 1 - z) hK2 hK1 hz0 hz1 hq19 hα19 B hB1
    have hp' : p * (1 - z) * z ≤ p * (1 - u * (1 - z)) * z * (q + (1 - z)) := by
      have hz2 : 0 ≤ 1 - z / 2 := by linarith only [hz1]
      have hprod := mul_le_mul hα19.le (by linarith only [hq19, hz1] : 1 - z / 2 ≤ q + (1 - z))
        hz2 hα0.le
      have hle : (1 - z) ≤ (1 - u * (1 - z)) * (q + (1 - z)) := by
        linarith only [hprod, sq_nonneg z]
      linarith only [mul_le_mul_of_nonneg_left hle (mul_nonneg hp0.le hz0.le)]
    have hp2 : 0 ≤ p * (1 - u * (1 - z)) * (1 - z) ^ 2 := by positivity
    rw [hnK]; linarith only [hK', hp', hp2]
  have h22 : n * (1 - z) * (F * z) ≤ δ * (1 - z) ^ 2 + p * u * z * (q + (1 - z)) + B * (1 - q) := by
    have := mul_le_mul_of_nonneg_left h23 hF.le
    have e1 : F * (n * (1 - u * (1 - z)) * (1 - z) ^ 2) = δ * (1 - z) ^ 2 := by rw [hδ]; linear_combination (n * (1 - z) ^ 2) * hα
    have e2 : F * (p * (1 - u * (1 - z)) * z * (q + (1 - z))) = p * u * z * (q + (1 - z)) := by linear_combination (p * z * (q + (1 - z))) * hα
    have e3 : F * (q * B * z) = B * (q * (F * z)) := by ring
    have e4 : B * (q * (F * z)) ≤ B * (1 - q) := mul_le_mul_of_nonneg_left hqw hB0.le
    linarith only [this, e1, e2, e3, e4]
  have h20 : n * c0 < p * (1 - z) + (1 - z) * ρ * (n - q) + n * (1 - z) * (F * z) - δ * (1 - z) ^ 2 := by
    have hL0 : 0 < 1 - z := by linarith
    have t1 : n * c0 * (1 - z) < (p - (1 - q) - E) * (1 - z) := mul_lt_mul_of_pos_right (by linarith) hL0
    have t2 : n * (c0 * z) ≤ n * ((1 - z) * (ρ + F * z)) := mul_le_mul_of_nonneg_left hc' hnpos.le
    have t3 : δ * (1 - z) * (1 - z) < E * (1 - z) := mul_lt_mul_of_pos_right hδLE hL0
    have hl : (1 - q) = ρ * q := hρ.symm
    linarith only [t1, t2, t3, congrArg ((1 - z) * ·) hl]
  have hBl : B * (1 - q) = K * (1 - q) - (n - q) * (1 - z) * ρ := by
    have : B * (1 - q) = ρ * (q * B) := by rw [← hρ]; ring
    rw [this, hB, ← hρ]; ring
  linarith only [H2, h20, h22, hBl]

set_option maxHeartbeats 2000000 in
/-- A120 2b: braces positive when `Q ≥ 0` -/
private theorem brace_nonneg {p q r δ c0 F u z n : ℝ}
    (hn : n = p + q + r - 1) (hp0 : 0 < p) (hq1 : q ≤ 1) (hr1 : r < 1)
    (hz0 : 0 < z) (hu0 : 0 < u) (hF : 0 < F)
    (hα : F * (1 - u * (1 - z)) = u)
    (h17 : n * c0 < p * (1 - z) + (q + r - 1) * (1 - q) + p * u * z * (q + (1 - z)))
    (hPα : p * (1 - u * (1 - z)) < q - (1 - c0) * ((1 - r) + δ))
    (hQ : 0 ≤ q * (1 + F) - r * z) :
    0 < (q - (1 - c0) * ((1 - r) + δ)) * (q * (1 + F) - r * z) + n * ((1 - q) - c0) := by
  have hid : (1 - u * (1 - z)) * (q * (1 + F) - r * z) =
      (q - z) + u * z * (q + (1 - z)) + (1 - r) * (1 - u * (1 - z)) * z := by
    linear_combination q * hα
  have hα0 : 0 < 1 - u * (1 - z) := by
    by_contra hh; push Not at hh
    linarith only [mul_nonneg hF.le (neg_nonneg.2 hh), hu0, hα, hF, hh]
  have h1 := mul_le_mul_of_nonneg_right hPα.le hQ
  have h2 : 0 ≤ p * ((1 - r) * (1 - u * (1 - z)) * z) := by positivity
  nlinarith only [h17, h1, h2, hn, hq1, hp0, hid]

set_option maxHeartbeats 2000000 in
/-- A120 2c: braces cannot be `≤ 0` when `Q < 0` -/
theorem brace_neg {p q r δ c0 F u z n : ℝ}
    (hn : n = p + q + r - 1) (hp0 : 0 < p) (hpK : p < q + r - 1) (hq1 : q ≤ 1) (hr1 : r < 1)
    (hz0 : 0 < z) (hz1 : z < 1) (hF : 0 < F) (hu0 : 0 < u) (hδ : δ = n * u)
    (hn1 : 1 < n)
    (h5 : (p + δ) * (n * c0 + (1 - q)) < p ^ 2)
    (hP : q - (1 - c0) * ((1 - r) + δ) ≤ q)
    (h13 : δ * (1 - z) < p * z → q * c0 * z ≤ (1 - z) * ((1 - q) + q * (F * z)))
    (hQ : q * (1 + F) - r * z < 0)
    (hbr : (q - (1 - c0) * ((1 - r) + δ)) * (q * (1 + F) - r * z) + n * ((1 - q) - c0) ≤ 0) : False := by
  have hq0 : 0 < q := by linarith
  have hnpos : 0 < n := by linarith
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hzq : q * (1 + F) < z := by linarith only [hQ, mul_pos (sub_pos.2 hr1) hz0]
  have h1 : q * ((1 - z) - (1 - q) + q * F) ≤ (q - (1 - c0) * ((1 - r) + δ)) * (q * (1 + F) - r * z) := by
    have : q * (q * (1 + F) - r * z) ≤ (q - (1 - c0) * ((1 - r) + δ)) * (q * (1 + F) - r * z) :=
      mul_le_mul_of_nonpos_right hP hQ.le
    linarith only [this, mul_nonneg hq0.le (mul_pos (sub_pos.2 hr1) hz0).le]
  have h2 : n * c0 ≥ q * ((1 - z) + q * F) + (n - q) * (1 - q) := by linarith only [h1, hbr]
  have hLl : (1 - z) + q * F ≤ 1 - q := by linarith only [hzq]
  have hnq : 0 < n - q := by linarith
  have h3 : n * c0 ≥ n * ((1 - z) + q * F) := by linarith only [h2, mul_le_mul_of_nonneg_left hLl hnq.le]
  have hc3 : c0 ≥ (1 - z) + q * F := le_of_mul_le_mul_left (by linarith) hnpos
  have hLp : (1 - z) * (p + δ) < p := by
    have hh : (p + δ) * (n * (1 - z)) ≤ (p + δ) * (n * c0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by linarith only [hc3, mul_nonneg hq0.le hF.le]) hnpos.le) (by positivity)
    have h6 : 0 ≤ (p + δ) * (1 - q) := by positivity
    have h7 : n * ((1 - z) * (p + δ)) < n * p := by linarith only [hh, h6, h5, mul_pos hp0 (show 0 < n - p by linarith only [hn, hpK, hp0])]
    exact lt_of_mul_lt_mul_left h7 hnpos.le
  have hδL : δ * (1 - z) < p * z := by linarith only [hLp]
  have hc := h13 hδL
  have hL0 : 0 < 1 - z := sub_pos.2 hz1
  have hqz : q * z ≤ 1 - q := by
    have hk : q * ((1 - z) + q * F) * z ≤ q * c0 * z := by
      linarith only [mul_le_mul_of_nonneg_right hc3 (mul_nonneg hq0.le hz0.le)]
    have hk2 : 0 ≤ F * z * (q - (1 - z)) := by
      apply mul_nonneg (by positivity)
      linarith only [hn, hn1, hpK, hr1, hzq, mul_nonneg hq0.le hF.le]
    have : q * (1 - z) * z ≤ (1 - z) * (1 - q) := by
      linarith only [hc, hk, mul_nonneg hq0.le hk2]
    exact le_of_mul_le_mul_left (by linarith only [this]) hL0
  have hcap : n * c0 + (1 - q) < p := by
    apply lt_of_mul_lt_mul_left _ (add_pos hp0 hδ0).le
    linarith only [h5, mul_pos hδ0 hp0]
  have hnq' : p ≤ n := by linarith only [hn, hpK, hp0]
  linarith only [h2, hqz, hcap, mul_nonneg hq0.le (mul_nonneg hq0.le hF.le),
    mul_le_mul_of_nonneg_right hnq' (sub_nonneg.2 hq1),
    mul_lt_mul_of_pos_right (show p < q by linarith only [hpK, hr1]) hq0]

set_option maxHeartbeats 2000000 in
/-- A120 (10)/(A119 (11)): the scalar inequality on `d < 1`, from the abstract inputs -/
theorem ineq10 {p q r δ c0 F u z n : ℝ}
    (hn : n = p + q + r - 1) (hp0 : 0 < p) (hpK : p < q + r - 1) (hq1 : q ≤ 1) (hr1 : r < 1)
    (hz0 : 0 < z) (hz1 : z < 1) (hF : 0 < F) (hu0 : 0 < u) (hδ : δ = n * u)
    (hα : F * (1 - u * (1 - z)) = u) (hn1 : 1 < n) (hc1 : c0 < 1)
    (h5 : (p + δ) * (n * c0 + (1 - q)) < p ^ 2)
    (hqw : q * (F * z) ≤ 1 - q)
    (h13 : δ * (1 - z) < p * z → q * c0 * z ≤ (1 - z) * ((1 - q) + q * (F * z)))
    (hPα : p * (1 - u * (1 - z)) < q - (1 - c0) * ((1 - r) + δ))
    (hδr : δ < r) :
    (q - (1 - c0) * ((1 - r) + δ)) * (r - q * F) * (1 + u * z) < q * (r - δ) := by
  have hbr : 0 < (q - (1 - c0) * ((1 - r) + δ)) * (q * (1 + F) - r * z) + n * ((1 - q) - c0) := by
    by_cases hQ : 0 ≤ q * (1 + F) - r * z
    · exact brace_nonneg hn hp0 hq1 hr1 hz0 hu0 hF hα
        (ineq17 hn hp0 hpK hq1 hr1 hz0 hz1 hF hu0 hδ hα hn1 h5 hqw h13) hPα hQ
    · push Not at hQ
      by_contra hh; push Not at hh
      have hδ0 : 0 < δ := by rw [hδ]; have : 0 < n := by linarith
                             positivity
      exact brace_neg hn hp0 hpK hq1 hr1 hz0 hz1 hF hu0 hδ hn1 h5
        (by nlinarith only [hn, hpK, hq1, hr1, hc1, hn1, hδ0]) h13 hQ hh
  have hid := expand_11 (q := q) (r := r) (c0 := c0) (F := F) (u := u) (z := z) hδ hα
  have h1 : 0 ≤ (1 - c0) * (1 - r) * (r - δ) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith only [mul_pos hu0 hbr, hid, h1, hu0, hbr]

end Minimality.A120L
