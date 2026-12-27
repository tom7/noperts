module

public import Minimality.A103
public import Minimality.G13Assembly2
public import Minimality.G10DUWire
public import Minimality.A20OrbitMirror
public import Minimality.A84
public import Minimality.A8

@[expose] public section

set_option autoImplicit false

/-!
# A103e: guard `k = j > 0`, scalar part
-/

namespace Minimality.A103e

/-- `f (y + j) < (1 + j) (d + e - 1)` from the orthogonal foot and the `n2` sign. -/
private theorem footb_103e {p K m h f d e i j y : ℝ} (hp : 0 < p) (hK : 0 < K)
    (hmh : m + h = K) (hi : 0 ≤ i) (hj : 0 < j) (hy : 0 < y) (hf : 0 < f) (hM : 0 < d + e - 1)
    (ort : m * (1 + j) = p * (i - j) + h * (y + j)) (h5b : (p + m) * f ≤ h * (d + e - 1)) :
    f * (y + j) < (1 + j) * (d + e - 1) := by
  have hn : 0 < p + K := by linarith
  have h1 : (p + K) * f ≤ h * ((d + e - 1) + f) := by
    have : p + K = p + m + h := by linarith
    rw [this]; linarith only [h5b]
  have hN : h * (1 + y + 2 * j) = K * (1 + j) - p * (i - j) := by
    subst hmh; linear_combination (-1) * ort
  have h2 : K * (1 + j) - p * (i - j) < (p + K) * (1 + j) := by
    linarith only [hp, mul_nonneg hp.le hi]
  have hMf : 0 < (d + e - 1) + f := by linarith
  have hy2 : 0 < 1 + y + 2 * j := by linarith
  have h3 : (p + K) * f * (1 + y + 2 * j) < (p + K) * (((d + e - 1) + f) * (1 + j)) := by
    nlinarith only [hmh, hj, hy, hf, hM, ort, h5b, h1, hN, mul_le_mul_of_nonneg_right h1 hy2.le, mul_lt_mul_of_pos_left h2 hMf]
  have h4 : (p + K) * (f * (1 + y + 2 * j)) < (p + K) * (((d + e - 1) + f) * (1 + j)) := by
    linarith only [h3]
  have := lt_of_mul_lt_mul_left h4 hn.le
  linarith only [this]

set_option maxHeartbeats 1000000 in
/-- `r μ' < n - 1`. -/
theorem shape_103e {p q r a b c d e f s t m h μ ν : ℝ} (hp : 0 < p) (hr1 : r < 1) (hq1 : q ≤ 1)
    (hs : 0 < s) (ht : 0 < t) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (ha : a < 1)
    (hm : 0 < m) (hh : 0 < h) (hmh : m + h = q + r - 1) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hr0 : 0 < r)
    (cap1 : 1 - a + c * μ ≤ b) (cap2 : 1 - d + e * ν ≤ f) (he : 0 < e)
    (h5a : (p + h) * b ≤ m * (a + c - 1)) (h5b : (p + m) * f ≤ h * (d + e - 1))
    (e1 : 1 - p = s * (1 - a) + t * (1 - d)) (e2 : q = s * b + t * e) (e3 : r = s * c + t * f) :
    r * μ < p + (q + r - 1) - 1 := by
  have hn : 0 < p + m + h := by linarith
  have k1 : (p + m + h) * (1 - a) ≤ (m - (p + h) * μ) * c := by
    linarith [mul_le_mul_of_nonneg_left cap1 (by linarith : 0 ≤ p + h)]
  have br1 : 0 < m - (p + h) * μ := by
    by_contra hc'
    push Not at hc'
    have : (m - (p + h) * μ) * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc' hc.le
    linarith only [k1, this, mul_pos hn (sub_pos.2 ha)]
  have k2 : (p + m + h) * (1 - d) ≤ (h - (p + m) * ν) * e := by
    linarith [mul_le_mul_of_nonneg_left cap2 (by linarith : 0 ≤ p + m)]
  have T1 := mul_le_mul_of_nonneg_left k1 hs.le
  have T2 := mul_le_mul_of_nonneg_left k2 ht.le
  have E0 : (p + m + h) * (1 - p) = s * ((p + m + h) * (1 - a)) + t * ((p + m + h) * (1 - d)) := by
    linear_combination (p + m + h) * e1
  have hsc : s * c = r - t * f := by linarith
  have hte : t * e = q - s * b := by linarith
  have E : (p + m + h) * (1 - p) ≤ (m - (p + h) * μ) * (r - t * f) + (h - (p + m) * ν) * (q - s * b) := by
    rw [← hsc, ← hte]; linarith [T1, T2, E0]
  have t1 : 0 < m * (1 - r) := mul_pos hm (by linarith)
  have t2 : 0 ≤ h * (1 - q) := mul_nonneg hh.le (by linarith)
  have t3 : 0 < (m - (p + h) * μ) * (t * f) := mul_pos br1 (mul_pos ht hf)
  have t4 : 0 < h * (s * b) := mul_pos hh (mul_pos hs hb)
  have t5 : 0 ≤ (p + m) * ν * (t * e - 0) := by
    have : 0 ≤ t * e := (mul_pos ht he).le
    simpa using mul_nonneg (mul_nonneg (by linarith : 0 ≤ p + m) hν) this
  have fin : (p + h) * μ * r < p * (p + m + h - 1) := by
    have hq' : q = 1 + (m + h) - r := by linarith only [hmh]
    have t5' : 0 ≤ (p + m) * ν * (q - s * b) := by rw [← hte]; simpa using t5
    have id : p * (p + m + h - 1) - (p + h) * μ * r =
        ((m - (p + h) * μ) * (r - t * f) + (h - (p + m) * ν) * (q - s * b) - (p + m + h) * (1 - p)) +
        m * (1 - r) + h * (1 - q) + (m - (p + h) * μ) * (t * f) + h * (s * b) +
        (p + m) * ν * (q - s * b) := by rw [hq']; ring
    linarith [E, t1, t2, t3, t4, t5', id]
  have fin2 : p * (μ * r) < p * (p + m + h - 1) := by
    have := mul_nonneg hh.le (mul_nonneg hμ hr0.le)
    linarith
  have := lt_of_mul_lt_mul_left fin2 hp.le
  linarith only [hmh, this]

/-- Monotonicity of `φ` against the A20 bound. -/
private theorem mono_103e {g i j p K δ μ : ℝ} (hW : 0 < g - i ^ 2) (hi : 0 ≤ i) (hj : 0 < j) (hp : 0 < p)
    (hμ : μ * (g - i ^ 2) = j * (1 + g + 2 * i)) (hδ : 0 ≤ δ)
    (hA : p * (g + i) ≤ (1 + i) * (K - δ)) :
    0 < K - p * i ∧ j * (p + K) ≤ μ * (K - p * i) := by
  have hK : 0 < K - p * i := by
    have h1 : p * (g + i) ≤ (1 + i) * K := by linarith only [hA, mul_nonneg (by linarith : (0:ℝ) ≤ 1 + i) hδ]
    have h2 : p * (g - i ^ 2) > 0 := mul_pos hp hW
    have h5 : 0 < (1 + i) * (K - p * i) := by linarith only [h1, h2]
    exact pos_of_mul_pos_right h5 (by linarith)
  refine ⟨hK, ?_⟩
  have key : (g - i ^ 2) * (j * (p + K)) ≤ (g - i ^ 2) * (μ * (K - p * i)) := by
    have : (g - i ^ 2) * (μ * (K - p * i)) = j * (1 + g + 2 * i) * (K - p * i) := by
      linear_combination (K - p * i) * hμ
    rw [this]
    have h3 : 0 ≤ (1 + i) * ((1 + i) * K - p * (g + i)) := by
      have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 + i)
        (by linarith only [hA, mul_nonneg (by linarith : (0:ℝ) ≤ 1 + i) hδ] : 0 ≤ (1 + i) * K - p * (g + i))
      exact this
    have h4 : (1 + g + 2 * i) * (K - p * i) - (g - i ^ 2) * (p + K) =
        (1 + i) * ((1 + i) * K - p * (g + i)) := by ring
    have h5 := mul_nonneg hj.le h3
    have h6 : j * ((1 + g + 2 * i) * (K - p * i)) ≥ j * ((g - i ^ 2) * (p + K)) := by
      have : (1 + g + 2 * i) * (K - p * i) - (g - i ^ 2) * (p + K) ≥ 0 := by rw [h4]; exact h3
      linarith only [h5]
    linarith only [h5]
  exact le_of_mul_le_mul_left key hW

/-- guard failure in normalised coordinates, `k = j` -/
def guardE (g i j y p q r : ℝ) : ℝ :=
  (p - 1) * p * g + ((p - 1) * q + q * p) * (-i) + ((p - 1) * (r - 1) + r * p) * (-j) + q ^ 2 +
    (q * (r - 1) + r * q) * (-j) + r * (r - 1) * y

/-- `P5 = (x5 - x0) . (x3 - x2)`, normalised, `k = j` -/
def p5E (g i j y p q r d e f : ℝ) : ℝ :=
  (d - 1) * p * g + ((d - 1) * (-(1 - q)) + e * p) * (-i) + ((d - 1) * r + f * p) * (-j) +
    e * (-(1 - q)) + (e * r + f * (-(1 - q))) * (-j) + f * r * y

set_option maxHeartbeats 1000000 in
/-- `Z > q`. -/
private theorem Zgt_103e {g i j y p q r d e f δ K : ℝ} (hi : 0 ≤ i) (hj : 0 < j)
    (hY2 : 0 < y - j ^ 2) (hp0 : 0 < p) (hp1 : p < 1) (hq1 : q ≤ 1)
    (hr1 : r < 1) (hf0 : 0 < f) (hd0 : 0 < d) (heq : e ≤ q) (hK : K = q + r - 1)
    (hn : 1 < p + K) (hsh : r * j * (p + K) < (K - p * i) * (p + K - 1))
    (hA : p * (g + i) ≤ (1 + i) * (K - δ)) (hδ : δ * (d + e + f - 1) = (p + K) * f)
    (hde : 1 < d + e) (hB5 : (1 - e - f) * (y - j ^ 2) + d * ((y + j) * i + (1 + j) * j) ≤ 0)
    (hG : guardE g i j y p q r ≤ 0) :
    q < r * y - p * g + (1 - q) * (j - i) + (r - p) * j := by
  subst hK
  have hd2 : 0 < d + e + f - 1 := by linarith
  have hδ0 : 0 < δ := by
    have : 0 < δ * (d + e + f - 1) := by rw [hδ]; exact mul_pos (by linarith) hf0
    exact pos_of_mul_pos_left this hd2.le
  have hfd : d * i ≤ f := by
    have h1 : d * i * (y - j ^ 2) ≤ f * (y - j ^ 2) := by
      linarith only [hB5, mul_nonneg hd0.le (mul_nonneg hi (by nlinarith only [hj] : 0 ≤ j + j ^ 2)),
        mul_nonneg hd0.le (mul_pos hj hj).le, mul_nonneg (by linarith : 0 ≤ 1 - e) hY2.le, mul_nonneg hd0.le hj.le]
    exact le_of_mul_le_mul_right h1 hY2
  have hδi : (p + (q + r - 1)) * i ≤ δ * (1 + i) := by
    have h1 : (p + (q + r - 1)) * f ≤ δ * (d + f) := by
      rw [← hδ]; linarith only [mul_nonneg hδ0.le (by linarith : 0 ≤ 1 - e)]
    have h2 : (p + (q + r - 1)) * i * (d + f) ≤ δ * (1 + i) * (d + f) := by
      linarith only [mul_le_mul_of_nonneg_left hfd (by linarith only [hp1, hq1, hr1, hn] : 0 ≤ p + (q + r - 1)),
        mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + i)]
    exact le_of_mul_le_mul_right h2 (by linarith)
  have key7 : (1 - r) * ((r * y - p * g + (1 - q) * (j - i) + (r - p) * j) - q) =
      -guardE g i j y p q r + (1 - p + (1 - r)) * ((1 + i) * ((q + r - 1) - δ) - p * (g + i)) +
        ((q + r - 1) * (p + (q + r - 1) - 1) + ((1 - r) ^ 2 - p * (p - (1 - q))) * i - r * j * (p + (q + r - 1)) +
          (1 - p + (1 - r)) * δ * (1 + i)) := by
    unfold guardE; ring
  have s1 : (1 - p + (1 - r)) * ((p + (q + r - 1)) * i) ≤ (1 - p + (1 - r)) * (δ * (1 + i)) :=
    mul_le_mul_of_nonneg_left hδi (by linarith)
  have s2 : (1 - p + (1 - r)) * i ≤ (1 - p + (1 - r)) * ((p + (q + r - 1)) * i) := by
    linarith only [mul_nonneg (mul_nonneg (by linarith only [hp1, hr1] : 0 ≤ 1 - p + (1 - r)) hi) (by linarith only [hn] : 0 ≤ p + (q + r - 1) - 1)]
  have s3 : 0 ≤ i * ((1 - p) + (1 - r) * (1 - p) + (1 - r) ^ 2) :=
    mul_nonneg hi (by nlinarith only [hp0, hp1, hr1])
  have s4 : 0 ≤ (1 - p + (1 - r)) * ((1 + i) * ((q + r - 1) - δ) - p * (g + i)) :=
    mul_nonneg (by linarith) (by linarith)
  have hpos : 0 < (1 - r) * ((r * y - p * g + (1 - q) * (j - i) + (r - p) * j) - q) := by
    rw [key7]
    linarith [hsh, s1, s2, s3, s4, hG]
  have := pos_of_mul_pos_right hpos (by linarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- `e > q`. -/
private theorem egt_103e {g i j y p q r d e f u0 v0 : ℝ} (hg : 0 < g) (hy : 0 < y) (hi : 0 ≤ i) (hj : 0 < j)
    (hY2 : 0 < y - j ^ 2) (hΔ : 0 < g * y - j ^ 2) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (he0 : 0 < e) (hu0 : u0 * (g * y - j ^ 2) = i * y + j ^ 2) (hv0 : v0 * (g * y - j ^ 2) = j * (g + i))
    (hZ : q < r * y - p * g + (1 - q) * (j - i) + (r - p) * j)
    (hA0 : 0 < p * g + (1 - q) * i - r * j) (hP5 : p5E g i j y p q r d e f ≤ 0)
    (hcap2 : 1 - d + e * (u0 + v0) ≤ f)
    (hB5 : (1 - e - f) * (y - j ^ 2) + d * ((y + j) * i + (1 + j) * j) ≤ 0) : q < e := by
  by_contra hqe
  push Not at hqe
  have hu0' : u0 = (i * y + j ^ 2) / (g * y - j ^ 2) := by rw [eq_div_iff hΔ.ne']; exact hu0
  have hv0' : v0 = (j * (g + i)) / (g * y - j ^ 2) := by rw [eq_div_iff hΔ.ne']; exact hv0
  have hu00 : 0 ≤ u0 := by rw [hu0']; positivity
  have hv00 : 0 ≤ v0 := by rw [hv0']; positivity
  have id8 : p5E g i j y p q r d e f =
      ((d - e * u0) + (f - e * v0) - 1) * (p * g + (1 - q) * i - r * j) +
      (f - e * v0) * (r * y - p * g + (1 - q) * (j - i) + (r - p) * j) -
      e * (1 - q) * (1 - u0 * i - v0 * j) := by
    unfold p5E; rw [hu0', hv0']; field_simp; ring
  have hX : 1 - u0 * i - v0 * j ≤ 1 := by linarith only [mul_nonneg hu00 hi, mul_nonneg hv00 hj.le]
  have hl : 0 ≤ 1 - q := by linarith
  have hDF : 0 ≤ (d - e * u0) + (f - e * v0) - 1 := by linarith
  have hFZ : (f - e * v0) * (r * y - p * g + (1 - q) * (j - i) + (r - p) * j) ≤ e * (1 - q) := by
    rw [id8] at hP5
    linarith [mul_nonneg hDF hA0.le, mul_nonneg (mul_nonneg he0.le hl) (sub_nonneg.2 hX)]
  have hFl : f - e * v0 ≤ 1 - q := by
    have hZ0 : 0 < r * y - p * g + (1 - q) * (j - i) + (r - p) * j := by linarith
    by_contra hc
    push Not at hc
    linarith [mul_lt_mul_of_pos_right hc hZ0, mul_nonneg hl
      (by linarith only [hZ] : 0 ≤ (r * y - p * g + (1 - q) * (j - i) + (r - p) * j) - q),
      mul_nonneg hl (sub_nonneg.2 hqe)]
  have hdd : e * (1 + u0) ≤ d := by linarith
  have hN0 : 0 ≤ (y + j) * i + (1 + j) * j := by positivity
  have hmet : 0 < (1 + u0) * ((y + j) * i + (1 + j) * j) - v0 * (y - j ^ 2) := by
    have e1 : (g * y - j ^ 2) * ((1 + u0) * ((y + j) * i + (1 + j) * j) - v0 * (y - j ^ 2)) =
        (g + i) * (y * ((y + j) * i + (1 + j) * j) - j * (y - j ^ 2)) := by
      linear_combination ((y + j) * i + (1 + j) * j) * hu0 - (y - j ^ 2) * hv0
    have e2 : 0 < (g + i) * (y * ((y + j) * i + (1 + j) * j) - j * (y - j ^ 2)) := by
      apply mul_pos (by linarith)
      nlinarith [mul_pos hy hj, mul_nonneg (mul_nonneg hy.le hi) (by linarith only [hy, hj] : 0 ≤ y + j), mul_pos (mul_pos hy hj) hj,
        mul_pos (mul_pos hj hj) hj]
    rw [← e1] at e2
    exact pos_of_mul_pos_right e2 hΔ.le
  linarith [mul_le_mul_of_nonneg_right hdd hN0, mul_pos he0 hmet,
    mul_le_mul_of_nonneg_right hFl hY2.le, mul_nonneg (sub_nonneg.2 hqe) hY2.le]

/-- `M (1 + i - N_B) <= f (M - j f)`, `M = d + e - 1`. -/
private theorem h14_103e {i j y d e f NB : ℝ} (hj : 0 < j) (hy : 0 < y) (hM : 0 < d + e - 1) (hf : 0 < f)
    (hfa : f * (y + j) < (1 + j) * (d + e - 1))
    (h13 : (y + j) * (1 + i - NB) ≤ (1 + j) * (f * y - j * (d + e - 1))) :
    (d + e - 1) * (1 + i - NB) ≤ f * ((d + e - 1) - j * f) := by
  have hX : 0 < (1 + j) * (d + e - 1) - f * (y + j) := by linarith
  have h1 := mul_le_mul_of_nonneg_left h13 hM.le
  have h2 := mul_pos (mul_pos hj (by linarith : 0 < (d + e - 1) + f)) hX
  have h3 : (y + j) * ((d + e - 1) * (1 + i - NB) - f * ((d + e - 1) - j * f)) ≤ 0 := by
    linarith only [h1, h2]
  by_contra h
  push Not at h
  have := mul_pos (by linarith : 0 < y + j) (sub_pos.2 h)
  linarith

/-- The case `d <= 1`. -/
private theorem nb15_103e {i j d e f NB : ℝ} (hi : 0 ≤ i) (hj : 0 < j) (hf : 0 < f) (he : 0 < e)
    (hM : 0 < d + e - 1) (hd1 : d ≤ 1) (hNB : NB = e + (1 - d) * i - f * j)
    (h14 : (d + e - 1) * (1 + i - NB) ≤ f * ((d + e - 1) - j * f)) :
    (1 + i) * e ≤ NB * (e + f) := by
  have h1 : (d + e - 1) * (e * (1 + i - NB) - (f * e - j * f ^ 2)) ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left h14 he.le, mul_nonneg (sq_nonneg f) hj.le,
      mul_nonneg (mul_nonneg (sq_nonneg f) hj.le) (by linarith : 0 ≤ e - (d + e - 1))]
  have h2 : e * (1 + i - NB) - (f * e - j * f ^ 2) ≤ 0 := by
    by_contra h; push Not at h; have := mul_pos hM h; linarith
  have h3 : f * e - f ^ 2 * j ≤ NB * f := by
    rw [hNB]; linarith only [mul_nonneg hf.le (mul_nonneg hi (sub_nonneg.2 hd1))]
  linarith only [h2, h3]

/-- The case `d > 1`, `f < 1`. -/
private theorem nb16_103e {i j d e f NB : ℝ} (hi : 0 ≤ i) (hf : 0 < f) (he : 0 < e)
    (hM : 0 < d + e - 1) (hd1 : 1 < d) (hf1 : f < 1) (hNB : NB = e + (1 - d) * i - f * j)
    (h14 : (d + e - 1) * (1 + i - NB) ≤ f * ((d + e - 1) - j * f)) :
    (1 + i) * e ≤ NB * (d + e + f - 1) := by
  obtain ⟨x, hx⟩ : ∃ x, x * (d + e - 1) = j * f := ⟨j * f / (d + e - 1), div_mul_cancel₀ _ hM.ne'⟩
  have hu : 1 + i - NB ≤ f * (1 - x) := by
    have : (d + e - 1) * (1 + i - NB) ≤ (d + e - 1) * (f * (1 - x)) := by nlinarith only [hf, h14, hx]
    exact le_of_mul_le_mul_left this hM
  have hNB2 : NB = e * (1 - x) - (d - 1) * (i + x) := by rw [hNB]; linear_combination hx
  have h1 : 0 ≤ NB - f * (i + x) := by nlinarith only [hi, hf1, hu]
  nlinarith only [hf, hNB, hx, mul_nonneg (sub_nonneg.2 hd1.le) h1, mul_nonneg he.le (sub_nonneg.2 hu)]

/-- The `d <= 1` half: `(1 + i)(K - δ) < q (1 - U) N_B`. -/
theorem dle1_103f {i p q r d e f U V δ NB : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hq1 : q ≤ 1) (hr1 : r < 1)
    (hV : 0 < V) (hf0 : 0 < f) (he0 : 0 < e) (hde : 1 < d + e) (hcap : 1 - d ≤ f)
    (hqe : q < e) (hf1 : f < 1) (hU1 : U < 1) (hi : 0 ≤ i)
    (inc3 : p + q * U + r * V = 1) (inc5 : d + e * U + f * V = 1)
    (hn : 1 < p + (q + r - 1)) (hδ : δ * (d + e + f - 1) = (p + (q + r - 1)) * f) (hδq : δ ≤ q)
    (hNB : (1 + i) * e ≤ NB * (e + f)) :
    (1 + i) * (q + r - 1 - δ) < q * (1 - U) * NB := by
  set F := f / e with hFdef
  set β := (1 - d) / e with hβdef
  have hfF : f = F * e := by rw [hFdef]; field_simp
  have hdβ : 1 - d = β * e := by rw [hβdef]; field_simp
  have hF0 : 0 < F := div_pos hf0 he0
  have hF : β ≤ F := by
    rw [hβdef, hFdef]; exact div_le_div_of_nonneg_right hcap he0.le
  have hβ1 : β < 1 := by
    rw [hβdef, div_lt_one he0]; linarith
  have hFq : q * F < 1 := by
    have : q * f < e := by nlinarith only [hq0, hqe, hf1]
    rw [hFdef, ← mul_div_assoc, div_lt_one he0]; exact this
  set U' := β - F * V with hU'
  have hUU : U = U' := by
    have : (U - U') * e = 0 := by
      rw [hU']; linear_combination inc5 + hdβ - V * hfF
    have := (mul_eq_zero.1 this).resolve_right he0.ne'
    linarith
  have hδ' : δ * (1 + F - β) = (p + (q + r - 1)) * F := by
    have : (δ * (1 + F - β) - (p + (q + r - 1)) * F) * e = 0 := by
      have e1 : δ * (1 + F - β) * e = δ * (d + e + f - 1) := by
        linear_combination (-δ) * hfF + δ * hdβ
      have e2 : (p + (q + r - 1)) * F * e = (p + (q + r - 1)) * f := by
        linear_combination (-(p + (q + r - 1))) * hfF
      linear_combination e1 - e2 + hδ
    have := (mul_eq_zero.1 this).resolve_right he0.ne'
    linarith only [this]
  have hinc' : p + q * U' + r * V = 1 := by rw [← hUU]; linarith
  have h5 := A103c.ineq5_103 hp0 hq0 hq1 hr1 hV hF0 hF hβ1 hFq hU' hinc' hδ' hn hδq
  rw [← hUU] at h5
  have hec : e * (1 + F) = e + f := by rw [hfF]; ring
  have h5e : (e + f) * (q + r - 1 - δ) < e * (q * (1 - U)) := by
    have := mul_lt_mul_of_pos_left h5 he0
    rw [← hec]; linarith
  have hW0 : 0 ≤ q * (1 - U) := mul_nonneg hq0.le (by linarith)
  have s1 : (1 + i) * ((e + f) * (q + r - 1 - δ)) < (1 + i) * (e * (q * (1 - U))) :=
    mul_lt_mul_of_pos_left h5e (by linarith)
  have s2 : (q * (1 - U)) * ((1 + i) * e) ≤ (q * (1 - U)) * (NB * (e + f)) :=
    mul_le_mul_of_nonneg_left hNB hW0
  have s3 : (e + f) * ((1 + i) * (q + r - 1 - δ)) < (e + f) * (q * (1 - U) * NB) := by linarith only [s1, s2]
  exact lt_of_mul_lt_mul_left s3 (by linarith)

/-- The `d > 1` half. -/
theorem dgt1_103f {i p q r d e f U V δ NB : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (hr1 : r < 1)
    (hV : 0 < V) (hf0 : 0 < f) (he0 : 0 < e) (hd1 : 1 < d) (hi : 0 ≤ i)
    (inc5 : d + e * U + f * V = 1)
    (hδ : δ * (d + e + f - 1) = (p + (q + r - 1)) * f)
    (hNB : (1 + i) * e ≤ NB * (d + e + f - 1)) :
    (1 + i) * (q + r - 1 - δ) < q * (1 - U) * NB := by
  have hM : 0 < d + e - 1 := by linarith
  have hD : 0 < d + e + f - 1 := by linarith
  have h1 : (d + e + f - 1) * (q + r - 1 - δ) < q * ((d + e - 1) + f * V) := by
    linarith only [hδ, mul_pos (sub_pos.2 hr1) hM, mul_pos hp0 hf0, mul_pos (mul_pos hq0 hf0) hV]
  have he1 : e * (1 - U) = (d + e - 1) + f * V := by linear_combination (-1) * inc5
  have hQ0 : 0 ≤ q * ((d + e - 1) + f * V) := by positivity
  have s1 : ((1 + i) * e) * ((d + e + f - 1) * (q + r - 1 - δ)) < ((1 + i) * e) * (q * ((d + e - 1) + f * V)) :=
    mul_lt_mul_of_pos_left h1 (by positivity)
  have s2 : (q * ((d + e - 1) + f * V)) * ((1 + i) * e) ≤ (q * ((d + e - 1) + f * V)) * (NB * (d + e + f - 1)) :=
    mul_le_mul_of_nonneg_left hNB hQ0
  have hid : (e * (d + e + f - 1)) * (q * (1 - U) * NB) = (q * ((d + e - 1) + f * V)) * (NB * (d + e + f - 1)) := by
    rw [← he1]; ring
  have s3 : (e * (d + e + f - 1)) * ((1 + i) * (q + r - 1 - δ)) < (e * (d + e + f - 1)) * (q * (1 - U) * NB) := by
    rw [hid]; linarith only [s1, s2]
  exact lt_of_mul_lt_mul_left s3 (by positivity)

set_option maxHeartbeats 1000000 in
/-- first half of the scalar closer of the `k = j > 0` branch: `q < e`, `n > 1`, `footb`, cap. -/
theorem qe_103f {g i j y p q r d e f s t a b c m h δ μ u0 v0 : ℝ}
    (hi : 0 ≤ i) (hj : 0 < j) (hY2 : 0 < y - j ^ 2) (hW : 0 < g - i ^ 2) (hΔ : 0 < g * y - j ^ 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q ≤ 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hd0 : 0 < d) (he0 : 0 < e) (hf0 : 0 < f) (hfr : f < r) (hde : 1 < d + e)
    (hs : 0 < s) (ht : 0 < t) (hb : 0 < b) (hc : 0 < c) (ha : a < 1)
    (hm : 0 < m) (hh : 0 < h) (hmh : m + h = q + r - 1)
    (ort : m * (1 + j) = p * (i - j) + h * (y + j))
    (h5a : (p + h) * b ≤ m * (a + c - 1)) (h5b : (p + m) * f ≤ h * (d + e - 1))
    (e1 : 1 - p = s * (1 - a) + t * (1 - d)) (e2 : q = s * b + t * e) (e3 : r = s * c + t * f)
    (cap1 : 1 - a + c * μ ≤ b) (hμ : μ * (g - i ^ 2) = j * (1 + g + 2 * i))
    (cap2 : 1 - d + e * (u0 + v0) ≤ f) (hu0 : u0 * (g * y - j ^ 2) = i * y + j ^ 2)
    (hv0 : v0 * (g * y - j ^ 2) = j * (g + i))
    (hA : p * (g + i) ≤ (1 + i) * ((q + r - 1) - δ)) (hδ : δ * (d + e + f - 1) = (p + (q + r - 1)) * f)
    (hB5 : (1 - e - f) * (y - j ^ 2) + d * ((y + j) * i + (1 + j) * j) ≤ 0)
    (hG : guardE g i j y p q r ≤ 0) (hP5 : p5E g i j y p q r d e f ≤ 0)
    (hA0 : 0 < p * g + (1 - q) * i - r * j) :
    q < e ∧ 1 < p + (q + r - 1) ∧ f * (y + j) < (1 + j) * (d + e - 1) ∧ 1 - d ≤ f := by
  have hg0 : 0 < g := by have := sq_nonneg i; linarith
  have hy0 : 0 < y := by have := sq_nonneg j; linarith only [hY2, this]
  have hgi : 0 < g + i := by linarith
  have hμ0 : 0 ≤ μ := by
    by_contra hneg; push Not at hneg
    have : 0 ≤ j * (1 + g + 2 * i) := mul_nonneg hj.le (by linarith)
    linarith [mul_neg_of_neg_of_pos hneg hW]
  have hu0p : 0 < u0 := by
    have : 0 < u0 * (g * y - j ^ 2) := by rw [hu0]; positivity
    exact pos_of_mul_pos_left this hΔ.le
  have hv0p : 0 < v0 := by
    have : 0 < v0 * (g * y - j ^ 2) := by rw [hv0]; positivity
    exact pos_of_mul_pos_left this hΔ.le
  have hν : 0 ≤ u0 + v0 := by linarith
  have hshape := shape_103e hp0 hr1 hq1 hs ht hb hc hf0 ha hm hh hmh hμ0 hν hr0 cap1 cap2 he0 h5a h5b e1 e2 e3
  have hn : 1 < p + (q + r - 1) := by linarith [mul_nonneg hr0.le hμ0]
  have hM : 0 < d + e - 1 := by linarith
  have hKpos : 0 < q + r - 1 := by linarith
  have hfa := footb_103e hp0 hKpos hmh hi hj hy0 hf0 hM ort h5b
  have hd2 : 0 < d + e + f - 1 := by linarith
  have hδ0 : 0 < δ := by
    have : 0 < δ * (d + e + f - 1) := by rw [hδ]; exact mul_pos (by linarith) hf0
    exact pos_of_mul_pos_left this hd2.le
  obtain ⟨hKpi, hmono⟩ := mono_103e hW hi hj hp0 hμ hδ0.le hA
  have hsh : r * j * (p + (q + r - 1)) < ((q + r - 1) - p * i) * (p + (q + r - 1) - 1) := by
    have a1 : r * (j * (p + (q + r - 1))) ≤ r * (μ * ((q + r - 1) - p * i)) :=
      mul_le_mul_of_nonneg_left hmono hr0.le
    have a2 : r * μ * ((q + r - 1) - p * i) < (p + (q + r - 1) - 1) * ((q + r - 1) - p * i) :=
      mul_lt_mul_of_pos_right hshape hKpi
    linarith [a1, a2]
  have hqe : q < e := by
    by_contra hc'; push Not at hc'
    have hZ := Zgt_103e hi hj hY2 hp0 hp1 hq1 hr1 hf0 hd0 hc' rfl hn hsh hA hδ hde hB5 hG
    have := egt_103e hg0 hy0 hi hj hY2 hΔ hq0 hq1 he0 hu0 hv0 hZ hA0 hP5 cap2 hB5
    linarith
  exact ⟨hqe, hn, hfa, by linarith [mul_nonneg he0.le hν]⟩

set_option maxHeartbeats 1000000 in
theorem fin_103f {g i j y p q r d e f U V δ : ℝ}
    (hi : 0 ≤ i) (hj : 0 < j) (hY2 : 0 < y - j ^ 2) (hW : 0 < g - i ^ 2)
    (hp0 : 0 < p) (hq0 : 0 < q) (hq1 : q ≤ 1) (hr0 : 0 < r) (hr1 : r < 1)
    (he0 : 0 < e) (hf0 : 0 < f) (hfr : f < r) (hde : 1 < d + e)
    (hA : p * (g + i) ≤ (1 + i) * ((q + r - 1) - δ)) (hδ : δ * (d + e + f - 1) = (p + (q + r - 1)) * f)
    (hB5 : (1 - e - f) * (y - j ^ 2) + d * ((y + j) * i + (1 + j) * j) ≤ 0)
    (hP5 : p5E g i j y p q r d e f ≤ 0)
    (heq4 : e * (1 + i) ≤ d * (g + i))
    (hU1 : U < 1) (hV : 0 < V) (inc3 : p + q * U + r * V = 1) (inc5 : d + e * U + f * V = 1)
    (hqe : q < e) (hn : 1 < p + (q + r - 1)) (hfa : f * (y + j) < (1 + j) * (d + e - 1))
    (hcap : 1 - d ≤ f) :
    (f * y - d * j - (e - 1) * j) < V * (d * g - (e - 1) * i - f * j) := by
  have hg0 : 0 < g := by have := sq_nonneg i; linarith
  have hy0 : 0 < y := by have := sq_nonneg j; linarith
  have hgi : 0 < g + i := by linarith
  have hM : 0 < d + e - 1 := by linarith
  have hd2 : 0 < d + e + f - 1 := by linarith
  have hf1 : f < 1 := lt_trans hfr hr1
  have hδK : δ ≤ q + r - 1 := by
    have : (1 + i) * δ ≤ (1 + i) * (q + r - 1) := by linarith [mul_pos hp0 hgi]
    exact le_of_mul_le_mul_left this (by linarith)
  have hδq : δ ≤ q := by linarith
  obtain ⟨NB, hNB⟩ : ∃ NB, NB = e + (1 - d) * i - f * j := ⟨_, rfl⟩
  obtain ⟨NA, hNA⟩ : ∃ NA, NA = d * g - (e - 1) * i - f * j := ⟨_, rfl⟩
  obtain ⟨NC, hNC⟩ : ∃ NC, NC = f * y - d * j - (e - 1) * j := ⟨_, rfl⟩
  have id13 : (y + j) * (1 + i - NB) - (1 + j) * (f * y - j * (d + e - 1)) =
      (1 - e - f) * (y - j ^ 2) + d * ((y + j) * i + (1 + j) * j) := by rw [hNB]; ring
  have h13 : (y + j) * (1 + i - NB) ≤ (1 + j) * (f * y - j * (d + e - 1)) := by linarith
  have h14 := h14_103e hj hy0 hM hf0 hfa h13
  have hid12 : p * (g + i) - p * NA + (1 - q) * NB - r * NC = - p5E g i j y p q r d e f := by
    rw [hNA, hNB, hNC]; unfold p5E; ring
  have hkey : (1 + i) * (q + r - 1 - δ) < q * (1 - U) * NB := by
    rcases le_or_gt d 1 with hd1 | hd1
    · have hnb := nb15_103e hi hj hf0 he0 hM hd1 hNB h14
      exact dle1_103f hp0 hq0 hq1 hr1 hV hf0 he0 hde hcap hqe hf1 hU1 hi inc3 inc5 hn hδ hδq hnb
    · have hnb := nb16_103e hi hf0 he0 hM hd1 hf1 hNB h14
      have hNB0 : 0 ≤ NB := by
        have : 0 ≤ NB * (d + e + f - 1) := le_trans (by positivity) hnb
        by_contra hneg; push Not at hneg
        linarith only [this, mul_neg_of_neg_of_pos hneg hd2]
      exact dgt1_103f hp0 hq0 hr1 hV hf0 he0 hd1 hi inc5 hδ hnb
  have hkey2 : p * (g + i) < q * (1 - U) * NB := lt_of_le_of_lt hA hkey
  have hNAB : NB ≤ NA := by rw [hNA, hNB]; linarith
  have hpv : p + r * V = 1 - q * U := by linarith only [inc3]
  have h1 : (1 - q * U) * NB ≤ (1 - q * U) * NA :=
    mul_le_mul_of_nonneg_left hNAB (by rw [← hpv]; positivity)
  have h2 : p * NA + r * V * NA = (1 - q * U) * NA := by rw [← hpv]; ring
  have hrNC : r * NC ≤ p * (g + i) - p * NA + (1 - q) * NB := by linarith
  have hfin : 0 < r * (V * NA - NC) := by linarith [h1, h2, hrNC, hkey2]
  have := pos_of_mul_pos_right hfin hr0.le
  rw [hNA, hNC] at this
  linarith

private theorem scalar_103f {g i j y p q r d e f s t a b c m h U V δ μ u0 v0 : ℝ}
    (hi : 0 ≤ i) (hj : 0 < j) (hY2 : 0 < y - j ^ 2) (hW : 0 < g - i ^ 2) (hΔ : 0 < g * y - j ^ 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q ≤ 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hd0 : 0 < d) (he0 : 0 < e) (hf0 : 0 < f) (hfr : f < r) (hde : 1 < d + e)
    (hs : 0 < s) (ht : 0 < t) (hb : 0 < b) (hc : 0 < c) (ha : a < 1)
    (hm : 0 < m) (hh : 0 < h) (hmh : m + h = q + r - 1)
    (ort : m * (1 + j) = p * (i - j) + h * (y + j))
    (h5a : (p + h) * b ≤ m * (a + c - 1)) (h5b : (p + m) * f ≤ h * (d + e - 1))
    (e1 : 1 - p = s * (1 - a) + t * (1 - d)) (e2 : q = s * b + t * e) (e3 : r = s * c + t * f)
    (cap1 : 1 - a + c * μ ≤ b) (hμ : μ * (g - i ^ 2) = j * (1 + g + 2 * i))
    (cap2 : 1 - d + e * (u0 + v0) ≤ f) (hu0 : u0 * (g * y - j ^ 2) = i * y + j ^ 2)
    (hv0 : v0 * (g * y - j ^ 2) = j * (g + i))
    (hA : p * (g + i) ≤ (1 + i) * ((q + r - 1) - δ)) (hδ : δ * (d + e + f - 1) = (p + (q + r - 1)) * f)
    (hB5 : (1 - e - f) * (y - j ^ 2) + d * ((y + j) * i + (1 + j) * j) ≤ 0)
    (hG : guardE g i j y p q r ≤ 0) (hP5 : p5E g i j y p q r d e f ≤ 0)
    (hA0 : 0 < p * g + (1 - q) * i - r * j) (heq4 : e * (1 + i) ≤ d * (g + i))
    (hU1 : U < 1) (hV : 0 < V) (inc3 : p + q * U + r * V = 1) (inc5 : d + e * U + f * V = 1) :
    q < e ∧ (f * y - d * j - (e - 1) * j) < V * (d * g - (e - 1) * i - f * j) := by
  obtain ⟨hqe, hn, hfa, hcap⟩ := qe_103f hi hj hY2 hW hΔ hp0 hp1 hq0 hq1 hr0 hr1 hd0 he0 hf0 hfr hde hs ht hb hc ha
    hm hh hmh ort h5a h5b e1 e2 e3 cap1 hμ cap2 hu0 hv0 hA hδ hB5 hG hP5 hA0
  exact ⟨hqe, fin_103f hi hj hY2 hW hp0 hq0 hq1 hr0 hr1 he0 hf0 hfr hde hA hδ hB5 hP5 heq4 hU1 hV inc3 inc5
    hqe hn hfa hcap⟩

section Geo

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym
open Minimality.B17 Minimality.Res236K
open Minimality.A59 Minimality.A46 Minimality.A88 Minimality.A65 Minimality.A95 Minimality.T24.ViewGen
open Minimality.A97 Minimality.A66 Minimality.A99
open Minimality.A103 Minimality.A103c

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

theorem nonpos_of_scale_103f {G E : ℝ} (hG : 0 < G) (h : G * E ≤ 0) : E ≤ 0 := by
  by_contra hE; push Not at hE; nlinarith [mul_pos hG hE]

/-! ### raw bridge facts (no `k = j` needed) -/

theorem guard_raw_kj (c : Ctx F s t) :
    ⟪V3_103 x (Yf x 3 0 - 1) (Yf x 3 1) (Yf x 3 2), V3_103 x (Yf x 3 0) (Yf x 3 1) (Yf x 3 2 - 1)⟫ ≤ 0 := by
  have hG := c.hG
  rw [Minimality.A88.guard_iff F c.hCR c.hq c.hr] at hG
  push Not at hG
  have e30 : x 3 - x 0 = V3_103 x (Yf x 3 0 - 1) (Yf x 3 1) (Yf x 3 2) := by
    unfold V3_103; rw [show x 3 - x 0 = (x 3 - x 1) - (x 0 - x 1) by abel, a88_xi_eq F 3]; module
  have e36 : x 3 - x 6 = V3_103 x (Yf x 3 0) (Yf x 3 1) (Yf x 3 2 - 1) := by
    unfold V3_103; rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, a88_xi_eq F 3]; module
  rw [e30, e36] at hG
  exact hG

theorem p5_raw_kj (c : Ctx F s t) :
    ⟪V3_103 x (Yf x 5 0 - 1) (Yf x 5 1) (Yf x 5 2), V3_103 x (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2)⟫ ≤ 0 := by
  have hP := c.hP5
  have e50 : x 5 - x 0 = V3_103 x (Yf x 5 0 - 1) (Yf x 5 1) (Yf x 5 2) := by
    unfold V3_103; rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, a88_xi_eq F 5]; module
  have e32 : x 3 - x 2 = V3_103 x (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2) := by
    unfold V3_103; rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, a88_xi_eq F 3]; module
  unfold P5 at hP
  rw [e50, e32] at hP
  exact hP

theorem a20_raw_kj (c : Ctx F s t) :
    ⟪V3_103 x 1 (-1) 0, V3_103 x (Yf x 3 0) (Yf x 3 1 - 1 + A20.a20Lam F) (Yf x 3 2 - A20.a20Lam F)⟫ ≤ 0 := by
  have hA := c.e3
  push Not at hA
  have eV : A20.a20View F = V3_103 x (Yf x 3 0) (Yf x 3 1 - 1 + A20.a20Lam F)
      (Yf x 3 2 - A20.a20Lam F) := by
    unfold A20.a20View V3_103
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel,
      show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, a88_xi_eq F 3]; module
  have e02 : x 0 - x 2 = V3_103 x 1 (-1) 0 := by unfold V3_103; module
  have hA' : ⟪x 0 - x 2, A20.a20View F⟫ ≤ 0 := by rw [inner_sub_left]; linarith
  rw [e02, eV] at hA'
  exact hA'

theorem A0_raw_kj (c : Ctx F s t) :
    0 < ⟪V3_103 x 1 0 0, V3_103 x (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2)⟫ := by
  have h := (guard_order F c.hCR c.hq c.hr).2
  have e01 : x 0 - x 1 = V3_103 x 1 0 0 := by unfold V3_103; module
  have e32 : x 3 - x 2 = V3_103 x (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2) := by
    unfold V3_103; rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, a88_xi_eq F 3]; module
  rwa [e01, e32] at h

/-- the foot `W = (p, m, h)`, oblique orthogonality -/
theorem foot_kj (c : Ctx F s t) :
    ∃ m h : ℝ, 0 < m ∧ 0 < h ∧
      -(Yf x 3 0) * Gm x 0 1 + Yf x 3 0 * Gm x 0 2 - m * Gm x 1 1 + (m - h) * Gm x 1 2 + h * Gm x 2 2 = 0 ∧
      m + h = Yf x 3 1 + Yf x 3 2 - 1 ∧
      (Yf x 3 0 + h) * Yf x 4 1 ≤ m * (Yf x 4 0 + Yf x 4 2 - 1) ∧
      (Yf x 3 0 + m) * Yf x 5 2 ≤ h * (Yf x 5 0 + Yf x 5 1 - 1) := by
  obtain ⟨hm, hh, -, -⟩ := Minimality.A84.lam_range F c.hCR c.hq c.hr
  obtain ⟨-, -, w2, -, w4, -, -, -, -⟩ := Minimality.A84.W_signs F c.hCR c.hq c.hr c.hR
  rw [Minimality.A84.Wv_eq, WallEdges.Wv_rep F, Minimality.A84.N_frame] at w2 w4
  have y3 := TailK1aClose.yf_obl F 3
  have hp3 : oblX0 x 3 = Yf x 3 0 := y3.1.symm
  refine ⟨WallEdges.mm x, WallEdges.hh x, hm, hh, ?_, ?_, ?_, ?_⟩
  · have hWE := WallEdges.hWE F
    rw [WallEdges.Wv_rep F] at hWE
    have e6 : x 6 - x 2 = V3_103 x 0 (-1) 1 := by unfold V3_103; module
    rw [e6] at hWE
    have : ⟪V3_103 x (oblX0 x 3) (WallEdges.mm x) (WallEdges.hh x), V3_103 x 0 (-1) 1⟫ = 0 := hWE
    rw [ipV_103, hp3] at this
    linarith only [this]
  · unfold WallEdges.mm WallEdges.hh; rw [← y3.2.1, ← y3.2.2]; ring
  · have z40 := F.zero 4 0 (by decide)
    have z44 := F.zero 4 4 (by decide)
    have z46 := F.zero 4 6 (by decide)
    have n41 := F.neg 4 1 (by decide)
    have E := ex_103 F 4 4
    rw [z44, z40, z46] at E
    rw [z40, z46] at w4
    exact foot4_pure (A := -F.f 4 (x 1)) (p := Yf x 3 0) (m := WallEdges.mm x) (h := WallEdges.hh x)
      (b := Yf x 4 1) (a := Yf x 4 0) (c := Yf x 4 2) (β := F.f 4 (x 2) - F.f 4 (x 1))
      (by linarith) (by linarith [E]) (by rw [hp3] at w4; linarith [w4])
      (by have := (M4.type24OfFac F).X2_pos (v := 4) (by decide)
          rw [(TailK1aClose.yf_obl F 4).2.1]; exact this)
  · have z20 := F.zero 2 0 (by decide)
    have z22 := F.zero 2 2 (by decide)
    have z25 := F.zero 2 5 (by decide)
    have n21 := F.neg 2 1 (by decide)
    have E := ex_103 F 2 5
    rw [z25, z20, z22] at E
    rw [z20, z22] at w2
    exact foot2_pure (A := -F.f 2 (x 1)) (p := Yf x 3 0) (m := WallEdges.mm x) (h := WallEdges.hh x)
      (f := Yf x 5 2) (d := Yf x 5 0) (e := Yf x 5 1) (γ := F.f 2 (x 6) - F.f 2 (x 1))
      (by linarith) (by linarith [E]) (by rw [hp3] at w2; linarith [w2]) (yf52_pos F)

/-- the reflected cap -/
theorem cap2_kj (c : Ctx F s t) (hΔ : 0 < Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2) :
    ∃ μ' : ℝ, μ' * (Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2) =
        (Gm x 2 2 - Gm x 0 2) * (-Gm x 0 1) + (Gm x 0 0 - Gm x 0 2) * (-Gm x 1 2) ∧
      1 ≤ Yf x 5 0 + Yf x 5 2 - Yf x 5 1 * μ' := by
  have hm := Minimality.G13Assembly2.coreRest_mirror c.hCR (Minimality.G10DUWire.notRupert_of_coreRest c.hCR)
  have hY3 : Yf (x ∘ pi24) 3 2 ≤ 1 := by
    rw [(TailK1aClose.yf_obl (sym24 F) 3).2.2, Minimality.A20Mirror.oblX6_pi24_3,
      ← (TailK1aClose.yf_obl F 3).2.1]
    exact c.hq
  obtain ⟨-, h4, -, -⟩ := Minimality.A8.pkg2 hm hY3
  have g00 : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := by simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have g11 : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := by simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have g01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := by simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have g02 : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := by simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have g12 : Gm (x ∘ pi24) 1 2 = Gm x 1 2 := by
    simp [Gm, Minimality.CoverOB1.frameGram, pi24, real_inner_comm]
  have hMp : 0 < Gm (x ∘ pi24) 0 0 * Gm (x ∘ pi24) 1 1 - Gm (x ∘ pi24) 0 1 ^ 2 := by
    rw [g00, g11, g01]; exact hΔ
  have hM : M22_012 (x ∘ pi24) ≠ 0 := by rw [M22_012_eq]; exact hMp.ne'
  rw [h012_eq (sym24 F) hM 4] at h4
  obtain ⟨y0, y1, y2⟩ := TailK1aClose.yf_obl (sym24 F) 4
  rw [y0, y1, y2, oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_4] at h4
  have hμM : mu012 (x ∘ pi24) * (Gm (x ∘ pi24) 0 0 * Gm (x ∘ pi24) 1 1 - Gm (x ∘ pi24) 0 1 ^ 2) =
      (Gm (x ∘ pi24) 1 1 - Gm (x ∘ pi24) 0 1) * (-Gm (x ∘ pi24) 0 2) +
      (Gm (x ∘ pi24) 0 0 - Gm (x ∘ pi24) 0 1) * (-Gm (x ∘ pi24) 1 2) := by
    rw [mu012_eq (x ∘ pi24)]; exact div_mul_cancel₀ _ hMp.ne'
  rw [g00, g11, g01, g02, g12] at hμM
  refine ⟨mu012 (x ∘ pi24), hμM, ?_⟩
  obtain ⟨z0, z1, z2⟩ := TailK1aClose.yf_obl F 5
  rw [z0, z1, z2]
  linarith [h4]

/-! ### small geometric facts -/

/-- `a < 1` -/
theorem a_lt_one_103f (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) :
    Yf x 4 0 < 1 := by
  obtain ⟨e1, -, -⟩ := quad_103 c
  have hs : 0 < s := c.hCR.2.2.2.2.1
  have ht : 0 < t := c.hCR.2.2.2.2.2.1
  have hV := Vq103_pos c hp1
  have hU1 := Uq103_lt_one F
  have inc3 := inc_103 F 3 (Or.inl rfl)
  have inc5 := inc_103 F 5 (Or.inr rfl)
  have inc4 : Yf x 4 0 + Yf x 4 1 * Uq103 F + Yf x 4 2 * Vq103 F = 1 := by
    have h3 := F.neg 3 1 (by decide)
    have z30 := F.zero 3 0 (by decide)
    have zv : F.f 3 (x 4) = 0 := F.zero 3 4 (by decide)
    have E := ex_103 F 3 4
    rw [zv, z30] at E
    have ha : 0 < -F.f 3 (x 1) := by linarith
    have e1 : (F.f 3 (x 2) - F.f 3 (x 1)) / (-F.f 3 (x 1)) * (-F.f 3 (x 1)) =
        F.f 3 (x 2) - F.f 3 (x 1) := div_mul_cancel₀ _ ha.ne'
    have e2 : (F.f 3 (x 6) - F.f 3 (x 1)) / (-F.f 3 (x 1)) * (-F.f 3 (x 1)) =
        F.f 3 (x 6) - F.f 3 (x 1) := div_mul_cancel₀ _ ha.ne'
    unfold Uq103 Vq103
    apply mul_right_cancel₀ ha.ne'
    linear_combination (-1) * E + Yf x 4 1 * e1 + Yf x 4 2 * e2
  have hb : 0 < Yf x 4 1 := by
    have := (M4.type24OfFac F).X2_pos (v := 4) (by decide)
    rwa [(TailK1aClose.yf_obl F 4).2.1]
  have hcc : 0 < Yf x 4 2 := by
    have := (M4.type24OfFac F).X6_pos (v := 4) (by decide)
    rwa [(TailK1aClose.yf_obl F 4).2.2]
  have hf := yf52_pos F
  have hd := yf50_pos F
  have hde := c.hde
  -- facet 025 sign at x4
  have z20 := F.zero 2 0 (by decide)
  have z22 := F.zero 2 2 (by decide)
  have z25 := F.zero 2 5 (by decide)
  have n21 := F.neg 2 1 (by decide)
  have n24 := F.neg 2 4 (by decide)
  have E5 := ex_103 F 2 5
  have E4 := ex_103 F 2 4
  rw [z25, z20, z22] at E5
  rw [z20, z22] at E4
  have hX : 0 < Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1) + Yf x 5 2 * (1 - Yf x 4 0 - Yf x 4 1) := by
    have hA : 0 < -F.f 2 (x 1) := by linarith
    have key : (-F.f 2 (x 1)) * (Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1) + Yf x 5 2 * (1 - Yf x 4 0 - Yf x 4 1)) =
        -Yf x 5 2 * F.f 2 (x 4) := by
      linear_combination (Yf x 5 2) * E4 - (Yf x 4 2) * E5
    have : 0 < (-F.f 2 (x 1)) * (Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1) + Yf x 5 2 * (1 - Yf x 4 0 - Yf x 4 1)) := by
      rw [key]; linarith only [mul_pos hf (neg_pos.2 n24)]
    exact pos_of_mul_pos_right this hA.le
  have hΔ : 0 < Yf x 4 2 * Yf x 5 1 - Yf x 4 1 * Yf x 5 2 := by
    have hh : (1 - Uq103 F) * (Yf x 4 2 * Yf x 5 1 - Yf x 4 1 * Yf x 5 2) =
        Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1) + Yf x 5 2 * (1 - Yf x 4 0 - Yf x 4 1) := by
      linear_combination (Yf x 5 2) * inc4 - (Yf x 4 2) * inc5
    rw [← hh] at hX
    exact pos_of_mul_pos_right hX (by linarith)
  have hVΔ : (1 - Yf x 4 0) * Yf x 5 1 - (1 - Yf x 5 0) * Yf x 4 1 =
      Vq103 F * (Yf x 4 2 * Yf x 5 1 - Yf x 4 1 * Yf x 5 2) := by
    linear_combination (-(Yf x 5 1)) * inc4 + (Yf x 4 1) * inc5
  have hpos := mul_pos hV hΔ
  by_contra hneg; push Not at hneg
  have he := yf51_pos F
  have hd1 : 1 < Yf x 5 0 := by
    nlinarith only [hb, hVΔ, hpos, mul_nonneg (sub_nonneg.2 hneg) he.le]
  have hp := A95.hp3 F
  have hsum : 1 - Yf x 3 0 = s * (1 - Yf x 4 0) + t * (1 - Yf x 5 0) := e1
  linarith only [hp1, e1, mul_nonneg hs.le (sub_nonneg.2 hneg), mul_pos ht (sub_pos.2 hd1)]

theorem det02_103f (F : S0xFac 9 s0x_S24 x) : 0 < Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2 := by
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram]
  have g22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram]
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram]
  have nA0 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub 0 0 1, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; ring
  have nC0 : ⟪F.N 0, x 6 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 0 6 1, F.zero 0 1 (by decide)]; linarith [F.neg 0 6 (by decide)]
  have nA5 : ⟪F.N 5, x 0 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 5 0 1, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nA5 (by rw [h0, inner_zero_right]))
  have cAC := Minimality.A54.cs_strict nA0 nC0 hg
  rw [g00, g22, g02]; linarith

/-- `i = j = 0`, `k > 0`: `A99.ineq5` gives `p g k <= 0` -/
theorem ij_zero_closed (c : Ctx F s t) (hi : Gm x 0 1 = 0) (hj : Gm x 0 2 = 0) (hk : ¬ Gm x 1 2 = 0) :
    False := by
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F c.hCR.1
  have hk' : Gm x 1 2 < Gm x 0 2 := by rw [hj]; exact lt_of_le_of_ne g12 (by rw [hj] at *; exact hk)
  have h := ineq5 c hk'
  rw [hi, hj] at h
  linarith only [h, mul_pos (mul_pos (A95.hp3 F) g00) (neg_pos.2 (by rw [hj] at hk'; exact hk' : Gm x 1 2 < 0))]

theorem lexany_kj_103f (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) (hqe : Yf x 3 1 < Yf x 5 1)
    (hK : 1 < Yf x 3 1 + Yf x 3 2)
    (h1 : ⟪x 1, V3_103 x (Vq103 F) 0 (-1)⟫ < ⟪x 0, V3_103 x (Vq103 F) 0 (-1)⟫)
    (h2 : ⟪x 2, V3_103 x (Vq103 F) 0 (-1)⟫ < ⟪x 5, V3_103 x (Vq103 F) 0 (-1)⟫) : Gen.LexAny F := by
  have hV := Vq103_pos c hp1
  have hV1 := Vq103_lt_one F
  have hU1 := Uq103_lt_one F
  have n2C : F.f 2 (x 6) - F.f 2 (x 1) < 0 := by
    have := n2_C_neg F c.hde (yf52_pos F); rwa [F.inner_sub] at this
  have A3 : 0 < -F.f 3 (x 1) := neg_pos.2 (F.neg 3 1 (by decide))
  have V3a : Vq103 F * (-F.f 3 (x 1)) = F.f 3 (x 6) - F.f 3 (x 1) := by
    unfold Vq103; exact div_mul_cancel₀ _ A3.ne'
  have inc3 := inc_103 F 3 (Or.inl rfl)
  have inc5 := inc_103 F 5 (Or.inr rfl)
  have U0 := fU0_103 F (Vq103 F) (Yf x 5 0) (Yf x 5 2)
  have U2 := fU2_103 F (Vq103 F) (Yf x 5 0) (Yf x 5 2) hV n2C
  have D1 := fD1_103 F (Vq103 F) (Yf x 5 0) (Yf x 5 2)
  have D3 := fD3_103 F (Vq103 F) (Yf x 5 0) (Yf x 5 2) hV (yf50_pos F) (yf52_pos F) V3a
  have D4 := fD4_103 F (Vq103 F) (Yf x 5 0) (Yf x 5 2) hV1
  have D5 := fD5_103 F (Vq103 F) (Yf x 5 0) (Yf x 5 2) hV
  have D7 := fD7_103 F (Vq103 F) (Yf x 5 0) (Yf x 5 2) hV (A95.hp3 F) hK
  have D8 := fD8_103 F (Vq103 F) (Yf x 5 0) (Yf x 5 2) hV hV1
  have D6 := fD6_103 F (Vq103 F) (Uq103 F) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) (yf50_pos F) (yf52_pos F)
    (f_lt_r c) c.dp hU1 hqe inc3 inc5 (ex_103 F 6 3) (ex_103 F 6 5)
  refine ⟨4, inferInstance, rim4_103, {0, 2}, {1, 3, 4, 5, 6, 7, 8}, V3_103 x (Vq103 F) 0 (-1),
    V3_103 x (-(Yf x 5 0)) 0 (-(Yf x 5 2)), V3_103 x 0 1 0, by norm_num, rim4_103_inj,
    rim4_103_cyc, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · refine robUniLex_four_of_mixed ?_ ?_
    · exact ⟨((2 : ZMod 4), (3 : ZMod 4)), by decide,
        Or.inl (by dsimp only [rim4_103, Matrix.cons_val]; linarith)⟩
    · exact ⟨((0 : ZMod 4), (1 : ZMod 4)), by decide,
        Or.inl (by dsimp only [rim4_103, Matrix.cons_val]; linarith)⟩

set_option maxHeartbeats 1000000 in
theorem kj_closed (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) (hkj : Gm x 1 2 = Gm x 0 2)
    (hk0 : ¬ Gm x 1 2 = 0) (hB5 : B5x x ≤ 0) : False := by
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
  -- caps
  have h4 := (Minimality.A8.pkg2 c.hCR c.hr).2.1
  rw [h012_eq F hM22] at h4
  have hμM : mu012 x * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) =
      (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) := by
    rw [mu012_eq]; exact div_mul_cancel₀ _ det01.ne'
  obtain ⟨μ', hμ'M, h4'⟩ := cap2_kj c det02
  -- raw facts
  have rG := guard_raw_kj c
  have rP := p5_raw_kj c
  have rA := a20_raw_kj c
  have rA0 := A0_raw_kj c
  have rE4 := eq4_of_kj c hkj
  have hlam := lam_103 F
  have hy3 := inc_103 F 3 (Or.inl rfl)
  have inc5 := inc_103 F 5 (Or.inr rfl)
  have hV := Vq103_pos c hp1
  have hU1 := Uq103_lt_one F
  have hf1 : Yf x 5 2 < 1 := lt_trans (f_lt_r c) c.hr1
  have T1 : ⟪V3_103 x 1 0 0, V3_103 x (Vq103 F) 0 (-1)⟫ = _ := ipV_103 x 1 0 0 (Vq103 F) 0 (-1)
  have T2 : ⟪V3_103 x (Yf x 5 0) (Yf x 5 1 - 1) (Yf x 5 2), V3_103 x (Vq103 F) 0 (-1)⟫ = _ :=
    ipV_103 x (Yf x 5 0) (Yf x 5 1 - 1) (Yf x 5 2) (Vq103 F) 0 (-1)
  have e01 : x 0 - x 1 = V3_103 x 1 0 0 := by unfold V3_103; module
  have e25 : x 5 - x 2 = V3_103 x (Yf x 5 0) (Yf x 5 1 - 1) (Yf x 5 2) := by
    unfold V3_103
    rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, a88_xi_eq F 5]; module
  have hxo := A0_raw_kj c
  rw [ipV_103] at rG rP rA rA0
  -- normalise
  obtain ⟨g, hg⟩ : ∃ g, Gm x 0 0 = g * Gm x 1 1 := ⟨Gm x 0 0 / Gm x 1 1, (div_mul_cancel₀ _ g11.ne').symm⟩
  obtain ⟨y, hy⟩ : ∃ y, Gm x 2 2 = y * Gm x 1 1 := ⟨Gm x 2 2 / Gm x 1 1, (div_mul_cancel₀ _ g11.ne').symm⟩
  obtain ⟨i, hi⟩ : ∃ i, Gm x 0 1 = -(i * Gm x 1 1) :=
    ⟨-(Gm x 0 1 / Gm x 1 1), by rw [neg_mul, div_mul_cancel₀ _ g11.ne', neg_neg]⟩
  obtain ⟨j, hj⟩ : ∃ j, Gm x 0 2 = -(j * Gm x 1 1) :=
    ⟨-(Gm x 0 2 / Gm x 1 1), by rw [neg_mul, div_mul_cancel₀ _ g11.ne', neg_neg]⟩
  have hj2 : Gm x 1 2 = -(j * Gm x 1 1) := by rw [hkj, hj]
  have hi0 : 0 ≤ i := by
    by_contra hn; push Not at hn
    rw [hi] at g01; linarith only [g01, mul_pos (neg_pos.2 hn) g11]
  have hj0 : 0 < j := by
    by_contra hn; push Not at hn
    rw [hj2] at hk0 g12
    apply hk0
    linarith only [g12, mul_nonneg (neg_nonneg.2 hn) g11.le]
  have hG2 : 0 < Gm x 1 1 ^ 2 := by positivity
  have hW : 0 < g - i ^ 2 := by
    have : 0 < Gm x 1 1 ^ 2 * (g - i ^ 2) := by
      have e : Gm x 1 1 ^ 2 * (g - i ^ 2) = Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := by rw [hg, hi]; ring
      rw [e]; exact det01
    exact pos_of_mul_pos_right this hG2.le
  have hY2 : 0 < y - j ^ 2 := by
    have : 0 < Gm x 1 1 ^ 2 * (y - j ^ 2) := by
      have e : Gm x 1 1 ^ 2 * (y - j ^ 2) = Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2 := by rw [hj2, hy]; ring
      rw [e]; exact det12
    exact pos_of_mul_pos_right this hG2.le
  have hΔ : 0 < g * y - j ^ 2 := by
    have : 0 < Gm x 1 1 ^ 2 * (g * y - j ^ 2) := by
      have e : Gm x 1 1 ^ 2 * (g * y - j ^ 2) = Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2 := by rw [hg, hy, hj]; ring
      rw [e]; exact det02
    exact pos_of_mul_pos_right this hG2.le
  -- cap1
  have hμ : mu012 x * (g - i ^ 2) = j * (1 + g + 2 * i) := by
    have : Gm x 1 1 ^ 2 * (mu012 x * (g - i ^ 2) - j * (1 + g + 2 * i)) = 0 := by
      rw [hg, hi, hj, hj2] at hμM; linear_combination hμM
    have := (mul_eq_zero.1 this).resolve_left hG2.ne'
    linarith only [this]
  -- cap2
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 * (g * y - j ^ 2) = i * y + j ^ 2 := ⟨_, div_mul_cancel₀ _ hΔ.ne'⟩
  obtain ⟨v0, hv0⟩ : ∃ v0, v0 * (g * y - j ^ 2) = j * (g + i) := ⟨_, div_mul_cancel₀ _ hΔ.ne'⟩
  have hμ'eq : μ' = u0 + v0 := by
    have h1 : Gm x 1 1 ^ 2 * (μ' * (g * y - j ^ 2) - ((y + j) * i + (g + j) * j)) = 0 := by
      rw [hg, hy, hi, hj, hj2] at hμ'M; linear_combination hμ'M
    have h2 := (mul_eq_zero.1 h1).resolve_left hG2.ne'
    have h3 : (μ' - (u0 + v0)) * (g * y - j ^ 2) = 0 := by linear_combination h2 - hu0 - hv0
    have := (mul_eq_zero.1 h3).resolve_right hΔ.ne'
    linarith only [this]
  rw [hμ'eq] at h4'
  -- orthogonality
  have ort : m * (1 + j) = Yf x 3 0 * (i - j) + h * (y + j) := by
    have key : Gm x 1 1 * (m * (1 + j) - (Yf x 3 0 * (i - j) + h * (y + j))) = 0 := by
      rw [hi, hj, hj2, hy] at ort0; linear_combination (-1) * ort0
    have := (mul_eq_zero.1 key).resolve_left g11.ne'
    linarith only [this]
  -- A20, guard, P5, A0
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = Yf x 3 2 - A20.a20Lam F := ⟨_, rfl⟩
  have hA : Yf x 3 0 * (g + i) ≤ (1 + i) * ((Yf x 3 1 + Yf x 3 2 - 1) - δ) := by
    have h0 : Gm x 1 1 * (Yf x 3 0 * (g + i) - (1 + i) * ((Yf x 3 1 + Yf x 3 2 - 1) - δ)) ≤ 0 := by
      rw [hδd]; rw [hg, hi, hj, hj2, hy] at rA; linarith only [rA]
    have := nonpos_of_scale_103f g11 h0
    linarith only [this]
  have hδ : δ * (Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1) =
      (Yf x 3 0 + (Yf x 3 1 + Yf x 3 2 - 1)) * Yf x 5 2 := by rw [hδd]; exact hlam
  have hG : guardE g i j y (Yf x 3 0) (Yf x 3 1) (Yf x 3 2) ≤ 0 := by
    apply nonpos_of_scale_103f g11
    rw [hg, hi, hj, hj2, hy] at rG; unfold guardE; linarith only [rG]
  have hP5 : p5E g i j y (Yf x 3 0) (Yf x 3 1) (Yf x 3 2) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) ≤ 0 := by
    apply nonpos_of_scale_103f g11
    rw [hg, hi, hj, hj2, hy] at rP; unfold p5E; linarith only [rP]
  have hA0 : 0 < Yf x 3 0 * g + (1 - Yf x 3 1) * i - Yf x 3 2 * j := by
    have : 0 < Gm x 1 1 * (Yf x 3 0 * g + (1 - Yf x 3 1) * i - Yf x 3 2 * j) := by
      rw [hg, hi, hj, hj2, hy] at rA0; linarith only [rA0]
    exact pos_of_mul_pos_right this g11.le
  have hB5' : (1 - Yf x 5 1 - Yf x 5 2) * (y - j ^ 2) + Yf x 5 0 * ((y + j) * i + (1 + j) * j) ≤ 0 := by
    apply nonpos_of_scale_103f hG2
    unfold B5x at hB5; rw [hi, hj, hj2, hy] at hB5; linarith only [hB5]
  have heq4 : Yf x 5 1 * (1 + i) ≤ Yf x 5 0 * (g + i) := by
    apply le_of_mul_le_mul_left _ g11
    rw [hg, hi] at rE4; linarith only [rE4]
  have hcap1 : 1 - Yf x 4 0 + Yf x 4 2 * mu012 x ≤ Yf x 4 1 := by linarith only [h4]
  have hcap2 : 1 - Yf x 5 0 + Yf x 5 1 * (u0 + v0) ≤ Yf x 5 2 := by linarith only [h4']
  have hmh' : m + h = Yf x 3 1 + Yf x 3 2 - 1 := hmh
  obtain ⟨hqe, hcmp⟩ := scalar_103f (g := g) (i := i) (j := j) (y := y) (p := Yf x 3 0) (q := Yf x 3 1)
    (r := Yf x 3 2) (d := Yf x 5 0) (e := Yf x 5 1) (f := Yf x 5 2) (s := s) (t := t) (a := Yf x 4 0)
    (b := Yf x 4 1) (c := Yf x 4 2) (m := m) (h := h) (U := Uq103 F) (V := Vq103 F) (δ := δ)
    (μ := mu012 x) (u0 := u0) (v0 := v0) hi0 hj0 hY2 hW hΔ (A95.hp3 F) hp1 (yf31_pos F) c.hq hr0 c.hr1 (yf50_pos F) (yf51_pos F) (yf52_pos F)
    (f_lt_r c) c.hde hs ht hb hcc ha hm hh hmh' ort h5a h5b e1 e2 e3 hcap1 hμ hcap2 hu0 hv0 hA hδ hB5' hG hP5
    hA0 heq4 hU1 hV hy3 inc5
  have hK : 1 < Yf x 3 1 + Yf x 3 2 := by linarith only [hmh', hm, hh]
  have hg0 : 0 < g := by have := sq_nonneg i; linarith only [hW, this]
  have l1 : ⟪x 1, V3_103 x (Vq103 F) 0 (-1)⟫ < ⟪x 0, V3_103 x (Vq103 F) 0 (-1)⟫ := by
    have : 0 < ⟪x 0 - x 1, V3_103 x (Vq103 F) 0 (-1)⟫ := by
      rw [e01, T1, hg, hj]
      linarith only [mul_pos (mul_pos hV hg0) g11, mul_pos hj0 g11]
    rw [inner_sub_left] at this; linarith only [this]
  have l2 : ⟪x 2, V3_103 x (Vq103 F) 0 (-1)⟫ < ⟪x 5, V3_103 x (Vq103 F) 0 (-1)⟫ := by
    have : 0 < ⟪x 5 - x 2, V3_103 x (Vq103 F) 0 (-1)⟫ := by
      rw [e25, T2, hg, hi, hj, hj2, hy]
      linarith only [mul_pos g11 (sub_pos.2 hcmp)]
    rw [inner_sub_left] at this; linarith only [this]
  exact c.hCR.2.1.1.2.2.2.1 (lexany_kj_103f c hp1 hqe hK l1 l2)

/-- the residue after the `k = j > 0` and `i = j = 0` branches: `Gm x 1 2 ≠ 0`, `Gm x 1 2 ≠ Gm x 0 2`,
and not `i = j = 0` -/
def GuardRes7 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → P5 x ≤ 0 →
    ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ →
    ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫ →
    P4 x ≤ 0 → J8 F < 0 → ⟪x 3 - x 2, x 3 - x 6⟫ ≤ 0 →
    ¬ EdgeOrbitMirror.OrientA x s → ¬ EdgeOrbitMirror.OrientB x t →
    0 ≤ J8 (Sym.sym24 F) → t < 1 → Yf x 3 2 < 1 → ¬ Guard x →
    B5x x ≤ 0 → tau x ≤ 0 → Yf x 3 0 < 1 → ¬ Gm x 1 2 = 0 → ¬ Gm x 1 2 = Gm x 0 2 →
    ¬ (Gm x 0 1 = 0 ∧ Gm x 0 2 = 0) → False

theorem guardRes6_of (h : GuardRes7) : A103c.GuardRes6 := by
  intro x F s t hCR hq hr hR hP5 e3 e4 hP4 hJ huv oA oB hJ' ht1 hr1 hG hB hτ hp1 hk
  have c : Ctx F s t := ⟨hCR, hq, hr, hR, hP5, e3, e4, hP4, hJ, huv, oA, oB, hJ', ht1, hr1, hG⟩
  by_cases hkj : Gm x 1 2 = Gm x 0 2
  · exact kj_closed c hp1 hkj hk hB
  · by_cases hij : Gm x 0 1 = 0 ∧ Gm x 0 2 = 0
    · exact ij_zero_closed c hij.1 hij.2 hk
    · exact h x F s t hCR hq hr hR hP5 e3 e4 hP4 hJ huv oA oB hJ' ht1 hr1 hG hB hτ hp1 hk hkj hij

end Geo

end Minimality.A103e
