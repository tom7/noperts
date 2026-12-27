module

public import Minimality.A103e
public import Minimality.A116
public import Minimality.A120L

@[expose] public section

set_option autoImplicit false

namespace Minimality.A120N

/-- normalised inner product, `G11 = 1`, `Gm 0 1 = -i`, `Gm 0 2 = -j`, `Gm 1 2 = -k` -/
def ipn (g i j k y a0 a1 a2 b0 b1 b2 : ℝ) : ℝ :=
  a0 * b0 * g - (a0 * b1 + a1 * b0) * i - (a0 * b2 + a2 * b0) * j + a1 * b1
    - (a1 * b2 + a2 * b1) * k + a2 * b2 * y

/-- foot bound with `k >= j` -/
private theorem footk {p K m h f d e i j k y : ℝ} (hp : 0 < p) (hK : 0 < K)
    (hmh : m + h = K) (hi : 0 ≤ i) (hjk : j ≤ k) (hk0 : 0 ≤ k) (hy : 0 < y) (hf : 0 < f)
    (hM : 0 < d + e - 1)
    (ort : m * (1 + k) = p * (i - j) + h * (y + k)) (h5b : (p + m) * f ≤ h * (d + e - 1)) :
    f * (y + k) < (1 + k) * (d + e - 1) := by
  have hn : 0 < p + K := by linarith
  have h1 : (p + K) * f ≤ h * ((d + e - 1) + f) := by
    have : p + K = p + m + h := by linarith
    rw [this]; linarith only [h5b]
  have hN : h * (1 + y + 2 * k) = K * (1 + k) - p * (i - j) := by
    subst hmh; linear_combination (-1) * ort
  have h2 : K * (1 + k) - p * (i - j) < (p + K) * (1 + k) := by
    linarith only [hp, mul_nonneg hp.le hi, mul_nonneg hp.le (sub_nonneg.2 hjk)]
  have hMf : 0 < (d + e - 1) + f := by linarith
  have hy2 : 0 < 1 + y + 2 * k := by linarith
  have h3 : (p + K) * f * (1 + y + 2 * k) < (p + K) * (((d + e - 1) + f) * (1 + k)) := by
    nlinarith only [hmh, hk0, hy, hf, hM, ort, h5b, h1, hN, mul_le_mul_of_nonneg_right h1 hy2.le, mul_lt_mul_of_pos_left h2 hMf]
  have h4 : (p + K) * (f * (1 + y + 2 * k)) < (p + K) * (((d + e - 1) + f) * (1 + k)) := by
    linarith only [h3]
  have := lt_of_mul_lt_mul_left h4 hn.le
  linarith only [this]

/-- polynomial core of A120 (7) -/
private theorem K1_120 {i j k y f M : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hjk : j ≤ k) (hf : 0 < f)
    (hy : 0 ≤ y + k) (hfa : f * (y + k) < (1 + k) * M) :
    ((y - k ^ 2) + ((y + k) * i + (1 + k) * j)) * (i * M + j * f) ≤
      (1 + i) * ((y + k) * i + (1 + k) * j) * M := by
  have hk0 : 0 ≤ k := le_trans hj hjk
  have h1 : f * (y + k) * (k * i + j) ≤ (1 + k) * M * (k * i + j) :=
    mul_le_mul_of_nonneg_right hfa.le (by positivity)
  have h2 : 0 ≤ f * ((y + k) * i * (k - j) + j * (1 + k) * (k - j)) := by
    have := sub_nonneg.2 hjk
    positivity
  linarith only [h1, h2]

/-- A120 (7), multiplied out: `D (i M + j f) <= (1+i) E1 M` -/
private theorem ineq7_120 {i j k y d e f : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hjk : j ≤ k) (hf : 0 < f)
    (hY2 : 0 < y - k ^ 2) (hd : 0 < d) (hM : 0 < d + e - 1)
    (hfa : f * (y + k) < (1 + k) * (d + e - 1))
    (hB5 : (1 - e - f) * (y - k ^ 2) + d * ((y + k) * i + (1 + k) * j) ≤ 0) :
    (d + e + f - 1) * (i * (d + e - 1) + j * f) ≤ (1 + i) * (e + f - 1) * (d + e - 1) := by
  have hk0 : 0 ≤ k := le_trans hj hjk
  have hy : 0 ≤ y + k := by linarith only [hj, hjk, hY2, sq_nonneg k]
  have hN1 : 0 ≤ (y + k) * i + (1 + k) * j := by positivity
  have hK1 := K1_120 hi hj hjk hf hy hfa
  set N1 := (y + k) * i + (1 + k) * j with hN1d
  set W := y - k ^ 2 with hWd
  have hE1 : 0 ≤ e + f - 1 := by
    have : 0 ≤ (e + f - 1) * W := by linarith only [hB5, mul_nonneg hd.le hN1]
    exact nonneg_of_mul_nonneg_left this hY2
  have hD : 0 < d + e + f - 1 := by linarith
  have s1 : (d + e + f - 1) * N1 ≤ (e + f - 1) * (W + N1) := by linarith only [hB5]
  have s2 : (W + N1) * ((d + e + f - 1) * (i * (d + e - 1) + j * f)) ≤
      (d + e + f - 1) * ((1 + i) * N1 * (d + e - 1)) := by
    linarith only [mul_le_mul_of_nonneg_left hK1 hD.le]
  have s3 : (1 + i) * (d + e - 1) * ((d + e + f - 1) * N1) ≤
      (1 + i) * (d + e - 1) * ((e + f - 1) * (W + N1)) :=
    mul_le_mul_of_nonneg_left s1 (by positivity)
  have hWN : 0 < W + N1 := by linarith
  have : (W + N1) * ((d + e + f - 1) * (i * (d + e - 1) + j * f)) ≤
      (W + N1) * ((1 + i) * (e + f - 1) * (d + e - 1)) := by linarith only [s2, s3]
  exact le_of_mul_le_mul_left this hWN

/-- A120 3a, `d <= 1`: `(1+i) e < DAn (e+f)` where `DAn = d g - (e-1) i - f j` -/
private theorem DA_le_120 {g i j k y d e f : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hjk : j ≤ k) (hf : 0 < f)
    (hY2 : 0 < y - k ^ 2) (hd : 0 < d) (he : 0 < e) (hde : 1 < d + e) (hd1 : d ≤ 1)
    (hfa : f * (y + k) < (1 + k) * (d + e - 1))
    (hB5 : (1 - e - f) * (y - k ^ 2) + d * ((y + k) * i + (1 + k) * j) ≤ 0)
    (hA108 : e * (1 + i) < d * (g + i)) :
    (1 + i) * e < (d * g - (e - 1) * i - f * j) * (e + f) := by
  have hM : 0 < d + e - 1 := by linarith
  have h7 := ineq7_120 hi hj hjk hf hY2 hd hM hfa hB5
  have hk0 : 0 ≤ k := le_trans hj hjk
  have hy : 0 ≤ y + k := by linarith only [hj, hjk, hY2, sq_nonneg k]
  have hN1 : 0 ≤ (y + k) * i + (1 + k) * j := by positivity
  have hE1 : 0 ≤ e + f - 1 := by
    have : 0 ≤ (e + f - 1) * (y - k ^ 2) := by linarith only [hB5, mul_nonneg hd.le hN1]
    exact nonneg_of_mul_nonneg_left this hY2
  have hD : 0 < d + e + f - 1 := by linarith
  have key : 0 ≤ (d + e + f - 1) * (((e + (1 - d) * i - f * j)) * (e + f) - (1 + i) * e) := by
    linarith only [mul_le_mul_of_nonneg_left h7 (by linarith : (0:ℝ) ≤ e + f),
      mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + i) hE1) (mul_nonneg hf.le (sub_nonneg.2 hd1))]
  have key2 : 0 ≤ (e + (1 - d) * i - f * j) * (e + f) - (1 + i) * e :=
    nonneg_of_mul_nonneg_right key hD
  have hs : 0 < (d * (g + i) - e * (1 + i)) * (e + f) := mul_pos (by linarith) (by linarith)
  linarith only [key2, hs]

/-- A120 3a, `d >= 1`: `(1+i) e < DAn D` -/
private theorem DA_ge_120 {g i j k y d e f : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hjk : j ≤ k) (hf : 0 < f)
    (hf1 : f < 1) (hY2 : 0 < y - k ^ 2) (hd : 0 < d) (hde : 1 < d + e) (hd1 : 1 ≤ d)
    (hfa : f * (y + k) < (1 + k) * (d + e - 1))
    (hB5 : (1 - e - f) * (y - k ^ 2) + d * ((y + k) * i + (1 + k) * j) ≤ 0)
    (hA108 : e * (1 + i) < d * (g + i)) :
    (1 + i) * e < (d * g - (e - 1) * i - f * j) * (d + e + f - 1) := by
  have hM : 0 < d + e - 1 := by linarith
  have h7 := ineq7_120 hi hj hjk hf hY2 hd hM hfa hB5
  have hD : 0 < d + e + f - 1 := by linarith
  have key : 0 ≤ (e + (1 - d) * i - f * j) * (d + e + f - 1) - (1 + i) * e := by
    linarith only [h7, mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + i) (sub_nonneg.2 hd1)) (sub_nonneg.2 hf1.le)]
  have hs : 0 < (d * (g + i) - e * (1 + i)) * (d + e + f - 1) := mul_pos (by linarith) hD
  linarith only [key, hs]

/-- `p5` expansion in the `(1+i)`-scaled axis products -/
private theorem p5exp_120 {g i j k y p q r d e f : ℝ}
    (hP5 : ipn g i j k y (d - 1) e f p (q - 1) r ≤ 0) :
    p * (d * g - (e - 1) * i - f * j) - (1 - q) * (e + (1 - d) * i - f * k) +
      r * (f * y - d * j - (e - 1) * k) ≤ p * (g + i) + r * (k - j) := by
  unfold ipn at hP5; linarith only [hP5]

/-- the `P` bound: `p (g+i) + r (k-j) <= (1+i) P` -/
private theorem Pbound_120 {g i j k p q r δ c0 : ℝ} (hk0 : 0 ≤ k)
    (hr0 : 0 < r) (hb0 : 0 < q - p * i) (hc0 : c0 * (q - p * i) = r * k) (hc1 : c0 < 1)
    (hS : p * (g * k + i * j) ≤ q * (i * k + j))
    (hA : p * (g + i) ≤ (1 + i) * ((q + r - 1) - δ)) :
    p * (g + i) + r * (k - j) ≤ (1 + i) * (q - (1 - c0) * ((1 - r) + δ)) := by
  have hc00 : 0 ≤ c0 := by
    by_contra hh; push Not at hh
    have : c0 * (q - p * i) < 0 := mul_neg_of_neg_of_pos hh hb0
    linarith only [hc0, this, mul_nonneg hr0.le hk0]
  have h1 : r * (k - j) * (q - p * i) ≤ c0 * (q - p * i) * ((1 + i) * q - p * (g + i)) := by
    rw [hc0]
    have : 0 ≤ r * (q * (i * k + j) - p * (g * k + i * j)) := mul_nonneg hr0.le (by linarith)
    linarith only [this]
  have h2 : r * (k - j) ≤ c0 * ((1 + i) * q - p * (g + i)) := by
    have : (r * (k - j)) * (q - p * i) ≤ (c0 * ((1 + i) * q - p * (g + i))) * (q - p * i) := by linarith only [h1]
    exact le_of_mul_le_mul_right this hb0
  linarith only [h2, mul_nonneg (sub_nonneg.2 hc1.le) (sub_nonneg.2 hA)]

/-- `n c0 < n - 1` from the shape inequality -/
private theorem hnc_120 {g i j k p q r μ c0 : ℝ} (hi : 0 ≤ i) (hW : 0 < g - i ^ 2)
    (hr0 : 0 < r) (hr1 : r < 1) (hb0 : 0 < q - p * i)
    (hjk : j ≤ k) (hj : 0 ≤ j)
    (hμ : μ * (g - i ^ 2) = (1 + i) * j + (g + i) * k)
    (hc0 : c0 * (q - p * i) = r * k)
    (hS : p * (g * k + i * j) ≤ q * (i * k + j))
    (hsh : r * μ < p + (q + r - 1) - 1) :
    (p + q + r - 1) * c0 < p + q + r - 1 - 1 := by
  have hk0 : 0 ≤ k := le_trans hj hjk
  have hS' : p * (g - i ^ 2) * k ≤ (q - p * i) * (j + i * k) := by linarith only [hS]
  have e1 : (q - p * i) * ((1 + i) * j + (g + i) * k) =
      (q - p * i) * k * (g - i ^ 2) + (1 + i) * ((q - p * i) * (j + i * k)) := by ring
  have h3 : (p + q) * k * (g - i ^ 2) ≤ (q - p * i) * μ * (g - i ^ 2) := by
    have : (q - p * i) * μ * (g - i ^ 2) = (q - p * i) * ((1 + i) * j + (g + i) * k) := by
      rw [mul_assoc, hμ]
    rw [this, e1]
    linarith only [mul_le_mul_of_nonneg_left hS' (by linarith : (0:ℝ) ≤ 1 + i)]
  have h4 : (p + q) * k ≤ (q - p * i) * μ := le_of_mul_le_mul_right h3 hW
  have hc00 : 0 ≤ c0 := by
    by_contra hh; push Not at hh
    linarith only [hc0, mul_neg_of_neg_of_pos hh hb0, mul_nonneg hr0.le hk0]
  have h5 : (p + q) * c0 * (q - p * i) ≤ r * μ * (q - p * i) := by
    have : (p + q) * (c0 * (q - p * i)) = (p + q) * (r * k) := by rw [hc0]
    linarith only [this, mul_le_mul_of_nonneg_left h4 hr0.le]
  have h6 : (p + q) * c0 ≤ r * μ := le_of_mul_le_mul_right h5 hb0
  have h7 : (p + q + r - 1) * c0 ≤ (p + q) * c0 := by nlinarith only [hr1, hc00]
  linarith


/-- `e + f >= 1` from B5 -/
private theorem E1_120 {i j k y d e f : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hjk : j ≤ k)
    (hY2 : 0 < y - k ^ 2) (hd : 0 < d)
    (hB5 : (1 - e - f) * (y - k ^ 2) + d * ((y + k) * i + (1 + k) * j) ≤ 0) : 0 ≤ e + f - 1 := by
  have hk0 : 0 ≤ k := le_trans hj hjk
  have hy : 0 ≤ y + k := by linarith only [hj, hjk, hY2, sq_nonneg k]
  have hN1 : 0 ≤ (y + k) * i + (1 + k) * j := by positivity
  have : 0 ≤ (e + f - 1) * (y - k ^ 2) := by linarith only [hB5, mul_nonneg hd.le hN1]
  exact nonneg_of_mul_nonneg_left this hY2

/-- incidence identity `(1-U)(re - qf) = D (r - δ)` -/
private theorem hU_120 {p q r d e f U V δ : ℝ}
    (hδ : δ * (d + e + f - 1) = (p + (q + r - 1)) * f)
    (inc3 : p + q * U + r * V = 1) (inc5 : d + e * U + f * V = 1) :
    (1 - U) * (r * e - q * f) = (d + e + f - 1) * (r - δ) := by
  linear_combination f * inc3 - r * inc5 + hδ

/-- A120 (10) => the `d < 1` key `P (e+f) < q (1-U) e` -/
private theorem key1_120 {p q r d e f U V δ c0 : ℝ} (hq0 : 0 < q) (hr0 : 0 < r) (hf0 : 0 < f) (he0 : 0 < e)
    (hfr : f < r) (hqe : q < e) (hD : 0 < d + e + f - 1)
    (hδ : δ * (d + e + f - 1) = (p + (q + r - 1)) * f)
    (inc3 : p + q * U + r * V = 1) (inc5 : d + e * U + f * V = 1)
    (h10 : (q - (1 - c0) * ((1 - r) + δ)) * (r - q * (f / e)) *
        (1 + (f / (d + e + f - 1)) * ((1 - d) / f)) < q * (r - δ)) :
    (q - (1 - c0) * ((1 - r) + δ)) * (e + f) < q * (1 - U) * e := by
  have hre : 0 < r * e - q * f := by linarith only [mul_pos hr0 (sub_pos.2 hqe), mul_pos hq0 (sub_pos.2 hfr)]
  have hUi := hU_120 hδ inc3 inc5
  have e1 : (r - q * (f / e)) * (1 + (f / (d + e + f - 1)) * ((1 - d) / f)) =
      (r * e - q * f) * (e + f) / (e * (d + e + f - 1)) := by
    field_simp; ring
  rw [mul_assoc, e1, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at h10
  have h2 : (q - (1 - c0) * ((1 - r) + δ)) * (e + f) * (r * e - q * f) <
      q * (1 - U) * e * (r * e - q * f) := by
    have : q * (1 - U) * e * (r * e - q * f) = q * (r - δ) * (e * (d + e + f - 1)) := by
      linear_combination (q * e) * hUi
    rw [this]; linarith [h10]
  exact lt_of_mul_lt_mul_right h2 hre.le

/-- the `d >= 1` key (valid for all `d`): `P D < q (1-U) e` -/
private theorem key2_120 {p q r d e f U V δ c0 : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hr0 : 0 < r)
    (hr1 : r < 1) (hf0 : 0 < f) (he0 : 0 < e) (hfr : f < r) (hqe : q < e)
    (hD : 0 < d + e + f - 1) (hδr : δ < r)
    (hδ : δ * (d + e + f - 1) = (p + (q + r - 1)) * f)
    (inc3 : p + q * U + r * V = 1) (inc5 : d + e * U + f * V = 1)
    (hc1 : c0 < 1) (hnc : (p + q + r - 1) * c0 < p + q + r - 1 - 1)
    (hPe : p * e < (q - (1 - c0) * ((1 - r) + δ)) * (d + e + f - 1)) :
    (q - (1 - c0) * ((1 - r) + δ)) * (d + e + f - 1) < q * (1 - U) * e := by
  have hre : 0 < r * e - q * f := by linarith only [mul_pos hr0 (sub_pos.2 hqe), mul_pos hq0 (sub_pos.2 hfr)]
  have hUi := hU_120 hδ inc3 inc5
  obtain ⟨D, hDd⟩ : ∃ D, D = d + e + f - 1 := ⟨_, rfl⟩
  rw [← hDd] at hD hδ hUi hPe ⊢
  obtain ⟨α, hα⟩ : ∃ α, α * D = e := ⟨e / D, div_mul_cancel₀ _ hD.ne'⟩
  obtain ⟨u, hu⟩ : ∃ u, u * D = f := ⟨f / D, div_mul_cancel₀ _ hD.ne'⟩
  obtain ⟨P, hP⟩ : ∃ P, P = q - (1 - c0) * ((1 - r) + δ) := ⟨_, rfl⟩
  rw [← hP] at hPe ⊢
  have hα0 : 0 < α := by
    have : 0 < α * D := by rw [hα]; exact he0
    exact pos_of_mul_pos_left this hD.le
  have hu0 : 0 < u := by
    have : 0 < u * D := by rw [hu]; exact hf0
    exact pos_of_mul_pos_left this hD.le
  have hn0 : 0 < p + q + r - 1 := by
    by_contra hh; push Not at hh
    linarith only [hr1, hf0, hfr, hnc, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hc1.le) hh]
  have hδu : δ = (p + q + r - 1) * u := by
    have : (δ - (p + q + r - 1) * u) * D = 0 := by linear_combination hδ - (p + q + r - 1) * hu
    have := (mul_eq_zero.1 this).resolve_right hD.ne'
    linarith
  have hPα : p * α < P := by
    have : p * α * D < P * D := by rw [mul_assoc, hα]; exact hPe
    exact lt_of_mul_lt_mul_right this hD.le
  have hlq : 0 ≤ 1 - q := by linarith
  have hh0 : 0 < 1 - r := by linarith
  have hid : q * α * (r - δ) - P * (r * α - q * u) =
      α * (1 - c0) * (1 - r) * (r - δ) + u * (P * q - (p + q + r - 1) * α * (c0 - (1 - q))) := by
    rw [hP, hδu]; ring
  have hKq : 0 ≤ 1 - (q + r - 1) * q := by linarith only [hq1, mul_nonneg hq0.le hh0.le, mul_nonneg hq0.le hlq]
  have hbr : 0 < P * q - (p + q + r - 1) * α * (c0 - (1 - q)) := by
    have hx : P * q - (p + q + r - 1) * α * (c0 - (1 - q)) =
        (P * q - p * α * q) + (α * (p + q + r - 1 - 1) - α * ((p + q + r - 1) * c0)) +
          α * (1 - (q + r - 1) * q) := by ring
    rw [hx]
    have h1 := mul_lt_mul_of_pos_left hnc hα0
    have h2 := mul_lt_mul_of_pos_right hPα hq0
    have h3 := mul_nonneg hα0.le hKq
    linarith
  have hcore : P * (r * α - q * u) < q * α * (r - δ) := by
    have := mul_nonneg (mul_nonneg hα0.le (sub_nonneg.2 hc1.le)) (mul_nonneg hh0.le (sub_nonneg.2 hδr.le))
    linarith [mul_pos hu0 hbr, hid, this]
  have h3 : P * (r * e - q * f) * D < q * e * D * (r - δ) := by
    have e1 : r * e - q * f = (r * α - q * u) * D := by rw [← hα, ← hu]; ring
    have := mul_lt_mul_of_pos_right hcore (mul_pos hD hD)
    rw [e1, ← hα]; linarith [this]
  have h4 : P * D * (r * e - q * f) < q * (1 - U) * e * (r * e - q * f) := by
    have : q * (1 - U) * e * (r * e - q * f) = q * e * D * (r - δ) := by
      linear_combination (q * e) * hUi
    rw [this]; linarith [h3]
  exact lt_of_mul_lt_mul_right h4 hre.le


set_option maxHeartbeats 1000000 in
/-- the scalar assembly: `hE` (`V DA - DC > 0`, scaled by `1+i`) from the Guard scalars on `k > j`, `q < e`;
the `d < 1` case takes A120 (10) as `h10`. -/
private theorem hE_scalar {g i j k y p q r d e f U V δ m h μ : ℝ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hjk : j < k) (hW : 0 < g - i ^ 2) (hY2 : 0 < y - k ^ 2)
    (hp0 : 0 < p) (hq0 : 0 < q) (hq1 : q ≤ 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hf0 : 0 < f) (hfr : f < r) (hd0 : 0 < d) (he0 : 0 < e) (hde : 1 < d + e) (hqe : q < e)
    (hm : 0 < m) (hh : 0 < h) (hmh : m + h = q + r - 1)
    (ort : m * (1 + k) = p * (i - j) + h * (y + k)) (h5b : (p + m) * f ≤ h * (d + e - 1))
    (hA : p * (g + i) ≤ (1 + i) * ((q + r - 1) - δ) - (k - j) * δ)
    (hδ : δ * (d + e + f - 1) = (p + (q + r - 1)) * f)
    (hB5 : (1 - e - f) * (y - k ^ 2) + d * ((y + k) * i + (1 + k) * j) ≤ 0)
    (hP5 : ipn g i j k y (d - 1) e f p (q - 1) r ≤ 0)
    (hS : p * (g * k + i * j) ≤ q * (i * k + j))
    (hA108 : e * (1 + i) < d * (g + i))
    (hμ : μ * (g - i ^ 2) = (1 + i) * j + (g + i) * k) (hsh : r * μ < p + (q + r - 1) - 1)
    (hU1 : U < 1) (inc3 : p + q * U + r * V = 1) (inc5 : d + e * U + f * V = 1)
    (h10 : ∀ c0 : ℝ, c0 * (q - p * i) = r * k → d < 1 →
      (q - (1 - c0) * ((1 - r) + δ)) * (r - q * (f / e)) *
        (1 + (f / (d + e + f - 1)) * ((1 - d) / f)) < q * (r - δ)) :
    f * y - d * j - (e - 1) * k < V * (d * g - (e - 1) * i - f * j) := by
  have hk0 : 0 ≤ k := by linarith
  have hy0 : 0 < y := by linarith [sq_nonneg k]
  have hM : 0 < d + e - 1 := by linarith
  have hD : 0 < d + e + f - 1 := by linarith
  have hKpos : 0 < q + r - 1 := by linarith
  have hfa := footk hp0 hKpos hmh hi hjk.le hk0 hy0 hf0 hM ort h5b
  have hδ0 : 0 < δ := by
    have : 0 < δ * (d + e + f - 1) := by rw [hδ]; exact mul_pos (by linarith) hf0
    exact pos_of_mul_pos_left this hD.le
  have hδh : δ ≤ h := by
    have : δ * (d + e + f - 1) ≤ h * (d + e + f - 1) := by
      rw [hδ]
      have : (p + (q + r - 1)) * f = (p + m) * f + h * f := by rw [← hmh]; ring
      rw [this]; linarith
    exact le_of_mul_le_mul_right this hD
  have hδr : δ < r := by linarith
  have hgi : 0 < g + i := by linarith [sq_nonneg i]
  have hA' : p * (g + i) ≤ (1 + i) * ((q + r - 1) - δ) := by
    linarith [mul_nonneg (sub_nonneg.2 hjk.le) hδ0.le]
  have hb0 : 0 < q - p * i := by
    have : (1 + i) * (q - p * i) > 0 := by
      linarith [mul_pos hp0 hW, mul_nonneg (by linarith only [hi] : (0:ℝ) ≤ 1 + i) hδ0.le, mul_nonneg
        (by linarith only [hi] : (0:ℝ) ≤ 1 + i) (by linarith only [hr1] : (0:ℝ) ≤ 1 - r)]
    exact pos_of_mul_pos_right this (by linarith)
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 * (q - p * i) = r * k := ⟨r * k / (q - p * i), div_mul_cancel₀ _ hb0.ne'⟩
  have hnc := hnc_120 hi hW hr0 hr1 hb0 hjk.le hj hμ hc0 hS hsh
  have hn0 : 0 < p + q + r - 1 := by linarith
  have hc1 : c0 < 1 := by
    by_contra hh'; push Not at hh'
    linarith [mul_le_mul_of_nonneg_left hh' hn0.le]
  have hPb := Pbound_120 hk0 hr0 hb0 hc0 hc1 hS hA'
  have hP5e := p5exp_120 hP5
  obtain ⟨P, hP⟩ : ∃ P, P = q - (1 - c0) * ((1 - r) + δ) := ⟨_, rfl⟩
  rw [← hP] at hPb
  have hE1 := E1_120 hi hj hjk.le hY2 hd0 hB5
  have hPpos : 0 < P := by
    have : 0 < (1 + i) * P := by linarith [mul_nonneg hr0.le (sub_nonneg.2 hjk.le), mul_pos hp0 hgi]
    exact pos_of_mul_pos_right this (by linarith)
  have hPe : p * e < P * (d + e + f - 1) := by
    have h1 : (1 + i) * P * d ≥ p * (g + i) * d := by
      apply mul_le_mul_of_nonneg_right _ hd0.le
      linarith [mul_nonneg hr0.le (sub_nonneg.2 hjk.le)]
    have h2 : p * e * (1 + i) < p * (g + i) * d := by linarith [mul_lt_mul_of_pos_left hA108 hp0]
    have h3 : p * e < P * d := by
      have : (1 + i) * (p * e) < (1 + i) * (P * d) := by linarith
      exact lt_of_mul_lt_mul_left this (by linarith)
    linarith [mul_nonneg hPpos.le hE1]
  have hDAB : (e + (1 - d) * i - f * k) < d * g - (e - 1) * i - f * j := by
    linarith [mul_nonneg hf0.le (sub_nonneg.2 hjk.le)]
  have hqU : 0 < q * (1 - U) := mul_pos hq0 (by linarith)
  have hE' : (1 + i) * P < q * (1 - U) * (d * g - (e - 1) * i - f * j) := by
    rcases lt_or_ge d 1 with hd1 | hd1
    · have hDA := DA_le_120 hi hj hjk.le hf0 hY2 hd0 he0 hde hd1.le hfa hB5 hA108
      have hk1 := key1_120 hq0 hr0 hf0 he0 hfr hqe hD hδ inc3 inc5 (h10 c0 hc0 hd1)
      rw [← hP] at hk1
      have : (1 + i) * P * (e + f) < q * (1 - U) * (d * g - (e - 1) * i - f * j) * (e + f) := by
        linarith [mul_lt_mul_of_pos_left hk1 (by linarith only [hi] : (0:ℝ) < 1 + i), mul_lt_mul_of_pos_left hDA hqU]
      exact lt_of_mul_lt_mul_right this (by linarith)
    · have hf1 : f < 1 := lt_trans hfr hr1
      have hDA := DA_ge_120 hi hj hjk.le hf0 hf1 hY2 hd0 hde hd1 hfa hB5 hA108
      have hk2 := key2_120 hq0 hq1 hr0 hr1 hf0 he0 hfr hqe hD hδr hδ inc3 inc5 hc1 hnc
        (by rw [← hP]; exact hPe)
      rw [← hP] at hk2
      have : (1 + i) * P * (d + e + f - 1) <
          q * (1 - U) * (d * g - (e - 1) * i - f * j) * (d + e + f - 1) := by
        linarith [mul_lt_mul_of_pos_left hk2 (by linarith only [hi, hq1, hr1, hm, hh, hmh] : (0:ℝ) < 1 + i),
          mul_lt_mul_of_pos_left hDA hqU]
      exact lt_of_mul_lt_mul_right this hD.le
  have e3 : r * V * (d * g - (e - 1) * i - f * j) = (1 - p - q * U) * (d * g - (e - 1) * i - f * j) := by
    have : r * V = 1 - p - q * U := by linarith only [inc3]
    rw [this]
  have hl : 0 ≤ 1 - q := by linarith
  have hpos : 0 < r * (V * (d * g - (e - 1) * i - f * j) - (f * y - d * j - (e - 1) * k)) := by
    linarith only [hP5e, hPb, hE', e3, mul_nonneg hl (sub_nonneg.2 hDAB.le)]
  have := pos_of_mul_pos_right hpos hr0.le
  linarith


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

set_option maxHeartbeats 4000000 in
/-- guard `k > j`, `q < e`: closed by the F1 view of `A116`, with A120 (10) (case `d < 1`) and the strict
A108 comparison as hypotheses. -/
theorem guard_q_lt_e_120 (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) (hkk : Gm x 1 2 < Gm x 0 2)
    (hB5 : B5x x ≤ 0) (hqe : Yf x 3 1 < Yf x 5 1)
    (hA108 : Yf x 5 1 * (Gm x 1 1 - Gm x 0 1) < Yf x 5 0 * (Gm x 0 0 - Gm x 0 1))
    (h10 : ∀ g i j k y c0 : ℝ, Gm x 0 0 = g * Gm x 1 1 → Gm x 0 1 = -(i * Gm x 1 1) →
      Gm x 0 2 = -(j * Gm x 1 1) → Gm x 1 2 = -(k * Gm x 1 1) → Gm x 2 2 = y * Gm x 1 1 →
      c0 * (Yf x 3 1 - Yf x 3 0 * i) = Yf x 3 2 * k → Yf x 5 0 < 1 →
      (Yf x 3 1 - (1 - c0) * ((1 - Yf x 3 2) + (Yf x 3 2 - A20.a20Lam F))) *
        (Yf x 3 2 - Yf x 3 1 * (Yf x 5 2 / Yf x 5 1)) *
        (1 + (Yf x 5 2 / (Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1)) * ((1 - Yf x 5 0) / Yf x 5 2)) <
        Yf x 3 1 * (Yf x 3 2 - (Yf x 3 2 - A20.a20Lam F))) : False := by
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
  have hlam := lam_103 F
  have hV := Vq103_pos c hp1
  have hU1 := Uq103_lt_one F
  have hy3 := inc_103 F 3 (Or.inl rfl)
  have inc5 := inc_103 F 5 (Or.inr rfl)
  rw [ipV_103] at rP rA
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
  have ort : m * (1 + k) = Yf x 3 0 * (i - j) + h * (y + k) := by
    have key : Gm x 1 1 * (m * (1 + k) - (Yf x 3 0 * (i - j) + h * (y + k))) = 0 := by
      rw [hi, hj, hk, hy] at ort0; linear_combination (-1) * ort0
    have := (mul_eq_zero.1 key).resolve_left g11.ne'
    linarith only [this]
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = Yf x 3 2 - A20.a20Lam F := ⟨_, rfl⟩
  have hA : Yf x 3 0 * (g + i) ≤ (1 + i) * ((Yf x 3 1 + Yf x 3 2 - 1) - δ) - (k - j) * δ := by
    have h0 : Gm x 1 1 * (Yf x 3 0 * (g + i) - ((1 + i) * ((Yf x 3 1 + Yf x 3 2 - 1) - δ) - (k - j) * δ)) ≤ 0 := by
      rw [hδd]; rw [hg, hi, hj, hk, hy] at rA; linarith only [rA]
    have := nonpos_of_scale_103f g11 h0
    linarith only [this]
  have hδ : δ * (Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1) =
      (Yf x 3 0 + (Yf x 3 1 + Yf x 3 2 - 1)) * Yf x 5 2 := by rw [hδd]; exact hlam
  have hP5 : ipn g i j k y (Yf x 5 0 - 1) (Yf x 5 1) (Yf x 5 2) (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2) ≤ 0 := by
    apply nonpos_of_scale_103f g11
    rw [hg, hi, hj, hk, hy] at rP; unfold ipn; linarith only [rP]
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
  have hk0 : 0 ≤ k := by linarith only [hj0, hjk]
  have hμ0 : 0 ≤ mu012 x := by
    by_contra hneg; push Not at hneg
    have : 0 ≤ (1 + i) * j + (g + i) * k := by positivity
    linarith only [mul_neg_of_neg_of_pos hneg hW, hμ, this]
  have hu00 : 0 ≤ u0 := by
    have hy0 : 0 ≤ y := by linarith only [hY2, sq_nonneg k]
    have : 0 ≤ u0 * (g * y - j ^ 2) := by rw [hu0]; positivity
    exact nonneg_of_mul_nonneg_left this hΔ
  have hv00 : 0 ≤ v0 := by
    have : 0 ≤ v0 * (g * y - j ^ 2) := by rw [hv0]; have := hg0; positivity
    exact nonneg_of_mul_nonneg_left this hΔ
  have hsh := shape_103e (A95.hp3 F) c.hr1 c.hq hs ht hb hcc (yf52_pos F) ha hm hh hmh' hμ0 (ν := u0 + v0)
    (by linarith only [hu00, hv00]) hr0 hcap1 (by linarith only [hcap2]) (yf51_pos F) h5a h5b e1 e2 e3
  have hE := hE_scalar (g := g) (i := i) (j := j) (k := k) (y := y) (p := Yf x 3 0) (q := Yf x 3 1)
    (r := Yf x 3 2) (d := Yf x 5 0) (e := Yf x 5 1) (f := Yf x 5 2) (U := Uq103 F) (V := Vq103 F)
    (δ := δ) (m := m) (h := h) (μ := mu012 x) hi0 hj0 hjk hW hY2 (A95.hp3 F) (yf31_pos F) c.hq hr0 c.hr1 (yf52_pos F)
    (f_lt_r c) (yf50_pos F) (yf51_pos F) c.hde hqe hm hh hmh' ort h5b hA hδ hB5' hP5 h1 hA108' hμ hsh hU1 hy3 inc5
    (fun c0 hc0 hd1 => by rw [hδd]; exact h10 g i j k y c0 hg hi hj hk hy hc0 hd1)
  exact c.hCR.2.1.1.2.2.2.1 (A116.f1_closed_116 c hp1 hqe g i j k y hg hi hj hk hy hkk hE)

end Geo

end Minimality.A120N
