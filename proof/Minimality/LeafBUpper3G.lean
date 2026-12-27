module

public import MathlibSubset
public import Minimality.LeafBRows2
public import Minimality.LeafBE05

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB.Upper3S

/-- From `R5 >= th + B1 u`, `R5 <= h Z1`, `th > h + (1-h) t B1 / p` -/
private theorem step22 {p t h B1 u Z1 R5 θ : ℝ} (hp : 0 < p)
    (hθ : p * h + (1 - h) * t * B1 < p * θ)
    (hneg : θ + B1 * u ≤ R5) (h19 : R5 ≤ h * Z1) :
    B1 * ((1 - h) * t + p * u) < p * h * (Z1 - 1) := by
  linarith only [hθ, mul_le_mul_of_nonneg_left hneg hp.le, mul_le_mul_of_nonneg_left h19 hp.le]

/-- d>1, i<=j (first branch) -/
theorem case_le {p t h n B1 u Z1 R5 θ : ℝ} (hp : 0 < p) (hpn : p < n) (hn : 1 < n) (hh : 0 < h) (h1h : h < 1)
    (ht : 0 < t) (hB : 0 < B1) (hu : 0 ≤ u)
    (hθ : p * h + (1 - h) * t * B1 < p * θ)
    (hneg : θ + B1 * u ≤ R5) (h19 : R5 ≤ h * Z1)
    (hZ : n * Z1 ≤ B1 + 1) (hq : h ≤ t * (1 - R5)) : False := by
  have hθh : h < θ := by
    have : 0 < (1 - h) * t * B1 := by positivity
    nlinarith only [hp, hθ, this]
  have hR : h < R5 := by linarith only [hneg, hθh, mul_nonneg hB.le hu]
  have h22 := step22 hp hθ hneg h19
  have ht1 : h < (1 - h) * t := by nlinarith only [ht, hq, hR]
  have hT : B1 < p * (Z1 - 1) := by
    have : B1 * h < h * (p * (Z1 - 1)) := by nlinarith only [hp, h22, mul_nonneg hB.le hu, mul_pos hB (sub_pos.2 ht1)]
    nlinarith only [hpn, hn, hh, h19, hZ, hR, this]
  nlinarith only [hp, hZ, mul_pos hB (sub_pos.2 hpn), mul_lt_mul_of_pos_left hT (by linarith : (0:ℝ) < n), mul_pos hp (sub_pos.2 hn)]

/-- d>1, i>j, `p u < h (n-1)` -/
theorem case_gt1 {p t h n B1 u Z1 R5 θ K : ℝ} (hp : 0 < p) (hp1 : p < 1) (hh : 0 < h)
    (ht : 0 < t) (hB : 0 < B1) (hu : 0 ≤ u)
    (hθ : p * h + (1 - h) * t * B1 < p * θ)
    (hneg : θ + B1 * u ≤ R5) (h19 : R5 ≤ h * Z1) (hnK : n = p + K) (hK : 0 < K - p * u)
    (h20 : p * (Z1 - 1) < n * B1 * (1 - t * Z1))
    (h26 : n * h < t * (n + n * h * (Z1 - 1) - (B1 + 1) * (K - p * u)))
    (hsub : p * u < h * (n - 1)) : False := by
  have h22 := step22 hp hθ hneg h19
  have hd : K - h * (n - 1) < (B1 + 1) * (K - p * u) := by linarith only [hsub, mul_pos hB hK]
  have hδ : K - h * (n - 1) = (n - 1) * (1 - h) + (1 - p) := by rw [hnK]; ring
  -- n h < t[(1-h) + n h Z1]
  have h1 : n * h < t * ((1 - h) + n * h * Z1) := by
    nlinarith only [hp, hp1, ht, hnK, h26, mul_lt_mul_of_pos_left (by linarith : K - h * (n - 1) < (B1 + 1) * (K - p * u)) ht,
      mul_pos ht (sub_pos.2 hp1)]
  have h2 : n * h * (1 - t * Z1) < (1 - h) * t := by linarith only [h1]
  have h3 : p * h * (Z1 - 1) < B1 * ((1 - h) * t) := by
    linarith only [mul_lt_mul_of_pos_left h20 hh, mul_lt_mul_of_pos_left h2 hB]
  linarith only [h22, h3, mul_nonneg hB.le (mul_nonneg hp.le hu)]

/-- d>1, i>j, `p u >= h (n-1)` -/
private theorem case_gt2 {p t h n B1 u Z1 R5 θ K : ℝ} (hp : 0 < p) (hn : 1 < n) (hh : 0 < h) (h1h : h < 1)
    (ht : 0 < t) (hB : 0 < B1) (hu : 0 ≤ u)
    (hθ : p * h + (1 - h) * t * B1 < p * θ)
    (hneg : θ + B1 * u ≤ R5) (h19 : R5 ≤ h * Z1) (hK : 0 < K - p * u)
    (h20 : p * (Z1 - 1) < n * B1 * (1 - t * Z1))
    (h26 : n * h < t * (n + n * h * (Z1 - 1) - (B1 + 1) * (K - p * u)))
    (hsub : h * (n - 1) ≤ p * u) : False := by
  have h22 := step22 hp hθ hneg h19
  have hT : 0 < Z1 - 1 := by
    have : 0 < B1 * ((1 - h) * t + p * u) := by
      have : 0 < (1 - h) * t := mul_pos (by linarith) ht
      have : 0 ≤ p * u := mul_nonneg hp.le hu
      positivity
    have : 0 < p * h * (Z1 - 1) := by linarith
    have hph : 0 < p * h := mul_pos hp hh
    exact (pos_iff_pos_of_mul_pos this).1 hph
  have hZ0 : 0 < Z1 := by linarith
  have hs0 : 0 < 1 + h * (Z1 - 1) := by positivity
  have h1 : h < t * (1 + h * (Z1 - 1)) := by
    have : n * h < t * (n + n * h * (Z1 - 1)) := by
      linarith only [h26, mul_pos ht (mul_pos (by linarith : (0:ℝ) < B1 + 1) hK)]
    have h' : n * h < n * (t * (1 + h * (Z1 - 1))) := by linarith only [this]
    exact lt_of_mul_lt_mul_left h' (by linarith)
  have h2 : (1 - t * Z1) * (1 + h * (Z1 - 1)) < 1 - h := by linarith only [mul_lt_mul_of_pos_right h1 hZ0]
  have h3 : h * (1 - t * Z1) < (1 - h) * t := by
    have : h * (1 - t * Z1) * (1 + h * (Z1 - 1)) < ((1 - h) * t) * (1 + h * (Z1 - 1)) := by
      nlinarith only [hh, mul_lt_mul_of_pos_left h2 hh, mul_lt_mul_of_pos_left h1 (mul_pos (sub_pos.2 h1h) hh)]
    exact lt_of_mul_lt_mul_right this hs0.le
  have h4 : (n - 1) * h * (1 - t * Z1) ≤ (n - 1) * h := by
    have : 1 - t * Z1 ≤ 1 := by linarith only [mul_pos ht hZ0]
    have := mul_nonneg (sub_nonneg.2 hn.le) hh.le
    nlinarith
  have h5 : n * h * (1 - t * Z1) < (1 - h) * t + p * u := by linarith only [hsub, h1, h4]
  have h6 : p * h * (Z1 - 1) < B1 * ((1 - h) * t + p * u) := by
    linarith only [h22, mul_lt_mul_of_pos_left h20 hh, mul_lt_mul_of_pos_left h5 hB]
  linarith

/-- `R5 <= h Z1` and `n Z1 <= C5` -/
private theorem step19 {n x h f d v σ A1 J C5 R5 Z1 : ℝ} (hn : 0 < n) (hx : 0 < x) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hσ : 0 ≤ σ) (hhn : h < n) (hhx : h < n * x) (hJ : J = A1 * x - v) (hC5 : C5 = d * A1 + σ)
    (hR5 : R5 = f - d * v - σ) (hf : n * f ≤ h * C5) (hZ : n * x * Z1 = d * J) :
    R5 ≤ h * Z1 ∧ n * Z1 ≤ C5 := by
  constructor
  · have hnx : 0 < n * x := mul_pos hn hx
    have : n * x * R5 ≤ n * x * (h * Z1) := by
      have e1 : n * x * (h * Z1) = h * (d * J) := by rw [← hZ]; ring
      rw [e1, hJ, hR5]
      have h1 : n * x * (f - d * v - σ) = x * (n * f) - n * x * d * v - n * x * σ := by ring
      rw [h1]
      rw [hC5] at hf
      linarith only [mul_le_mul_of_nonneg_left hf hx.le, mul_nonneg hσ (mul_nonneg hx.le (sub_nonneg.2 hhn.le)),
        mul_nonneg (mul_nonneg hd hv) (sub_nonneg.2 hhx.le)]
    exact le_of_mul_le_mul_left this hnx
  · have hx' : 0 < x := hx
    have : x * (n * Z1) ≤ x * C5 := by
      have e1 : x * (n * Z1) = d * J := by rw [← hZ]; ring
      rw [e1, hJ, hC5]; linarith only [mul_nonneg hd hv, mul_nonneg hx.le hσ]
    exact le_of_mul_le_mul_left this hx'

/-- assembly of the `d > 1` contradiction: `R5 >= θ + B1 u` is impossible. -/
theorem assemble_gt1 {p t h n B1 u Z1 R5 θ K m C5 e x J : ℝ} (hp : 0 < p) (hp1 : p < 1) (hpn : p < n) (hn : 1 < n)
    (hh : 0 < h) (h1h : h < 1) (ht : 0 < t) (hB : 0 < B1) (hu : 0 ≤ u) (hx : 0 < x)
    (hθ : p * h + (1 - h) * t * B1 < p * θ) (hneg : θ + B1 * u ≤ R5) (h19 : R5 ≤ h * Z1)
    (hnK : n = p + K) (hKu : 0 < K - p * u) (h20 : p * (Z1 - 1) < n * B1 * (1 - t * Z1))
    (hZdef : n * x * Z1 = (B1 + 1) * J)
    (he : e = 1 - R5 + (B1 + 1) * u)
    (h23 : n * h ≤ t * (n * e - m * C5))
    (hcase : (J ≤ x ∧ n * ((B1 + 1) * u) ≤ m * C5) ∨
      (n * ((B1 + 1) * u) - m * C5 ≤ n * h * Z1 - (B1 + 1) * (K - p * u))) : False := by
  have hθh : h < θ := by
    have : 0 < (1 - h) * t * B1 := by
      have : 0 < 1 - h := by linarith
      positivity
    nlinarith only [hp, hθ, this]
  have hR : h < R5 := by linarith only [hneg, hθh, mul_nonneg hB.le hu]
  rcases hcase with ⟨hJx, hdu⟩ | hdu
  · have hq : h ≤ t * (1 - R5) := by
      have h1 : n * h ≤ n * (t * (1 - R5)) := by
        have : n * e - m * C5 ≤ n * (1 - R5) := by rw [he]; linarith only [hdu]
        linarith only [h23, mul_le_mul_of_nonneg_left this ht.le]
      exact le_of_mul_le_mul_left h1 (by linarith)
    have hZ : n * Z1 ≤ B1 + 1 := by
      have : x * (n * Z1) ≤ x * (B1 + 1) := by linarith only [hZdef, mul_le_mul_of_nonneg_left hJx (by linarith : (0:ℝ) ≤ B1 + 1)]
      exact le_of_mul_le_mul_left this hx
    exact case_le hp hpn hn hh h1h ht hB hu hθ hneg h19 hZ hq
  · have h26 : n * h < t * (n + n * h * (Z1 - 1) - (B1 + 1) * (K - p * u)) := by
      have : n * e - m * C5 < n * (1 - h) + n * h * Z1 - (B1 + 1) * (K - p * u) := by
        rw [he]; nlinarith only [hp, hpn, hR, hdu]
      linarith only [h23, mul_lt_mul_of_pos_left this ht]
    rcases lt_or_ge (p * u) (h * (n - 1)) with hs | hs
    · exact case_gt1 hp hp1 hh ht hB hu hθ hneg h19 hnK hKu h20 h26 hs
    · exact case_gt2 hp hn hh h1h ht hB hu hθ hneg h19 hKu h20 h26 hs

/-! ### d > 1: scalar steps (homogeneous variables; `xh = X + k`, `Jh = X + i - j + k`, `S = X + Y + 2k`) -/

theorem exists_uv {X Y i j k μ : ℝ} (hX : 0 < X) (hY : 0 < Y) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hXY : k ^ 2 < X * Y) (hμ : μ * (X * Y - k ^ 2) = (Y + k) * i + (X + k) * j) :
    ∃ u v : ℝ, u * X - v * k = i ∧ v * Y - u * k = j ∧ 0 ≤ u ∧ 0 ≤ v ∧ u + v = μ := by
  have H : 0 < X * Y - k ^ 2 := by linarith
  refine ⟨(Y * i + k * j) / (X * Y - k ^ 2), (X * j + k * i) / (X * Y - k ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff H.ne']; ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff H.ne']; ring
  · exact div_nonneg (by positivity) H.le
  · exact div_nonneg (by positivity) H.le
  · rw [← add_div, div_eq_iff H.ne']; linear_combination (-1 : ℝ) * hμ

/-- theta bound (`θ > h + (1-h) t B1 / p`), `pθ = p(1-b) - a(1-q)` -/
theorem th_bound {p q r a b s t h m B1 d θ : ℝ} (ha0 : 0 < a) (hap : a < p) (hp1 : p < 1)
    (hs1 : s < 1) (hh1 : h < 1) (hr1 : r ≤ 1) (hB1 : B1 = d - 1)
    (hqp : p = 1 + s * (a - 1) + t * (d - 1)) (hmh : m + h = q + r - 1)
    (hpb : p * b < m * a) (hθ : p * θ = p * (1 - b) - a * (1 - q)) :
    p * h + (1 - h) * t * B1 < p * θ := by
  have e : p - a - t * B1 = (1 - s) * (1 - a) := by rw [hB1]; linear_combination hqp
  have e2 : (1 - h) * (p - a - t * B1) = (1 - h) * ((1 - s) * (1 - a)) := by rw [e]
  nlinarith only [ha0, hmh, hpb, hθ, e2, mul_pos (mul_pos (sub_pos.2 hh1) (sub_pos.2 hs1)) (sub_pos.2 (hap.trans hp1)),
    mul_nonneg ha0.le (sub_nonneg.2 hr1)]

/-- `p(n-1) > h + n t B1` -/
private theorem lem12 {p n K h m s t a b c f r B1 : ℝ} (hp : 0 < p) (hh : 0 < h) (hm : 0 < m)
    (hn : n = p + K) (hmh : m + h = K) (hnb : n * b ≤ m * (b + c - (1 - a))) (hbα : 1 - a ≤ b)
    (hs : 0 < s) (ht : 0 < t) (hf : 0 < f) (hqp : p = 1 - s * (1 - a) + t * B1)
    (hqr : r = s * c + t * f) (hr1 : r ≤ 1) :
    h + n * t * B1 < p * (n - 1) := by
  have hnm : 0 < n - m := by linarith
  have hc : n * (1 - a) ≤ m * c := by
    linarith only [hnb, mul_le_mul_of_nonneg_left hbα hnm.le]
  have hmr : n * (s * (1 - a)) < m * r := by
    nlinarith only [hm, hqr, mul_le_mul_of_nonneg_left hc hs.le, mul_pos (mul_pos hm ht) hf]
  have hsa : s * (1 - a) = (1 - p) + t * B1 := by linarith
  rw [hsa] at hmr
  linarith only [hn, hmh, hmr, mul_le_mul_of_nonneg_left hr1 hm.le]

/-- `p (Z1 - 1) < n B1 (1 - t Z1)` -/
private theorem lem20 {p n K h t B1 Z1 : ℝ} (hh : 0 < h) (hK1 : K ≤ 1)
    (hZ : 0 < Z1) (hZb : (p * n - K * h) * Z1 < p + n * B1) (h12' : h + n * t * B1 < p * (n - 1)) :
    p * (Z1 - 1) < n * B1 * (1 - t * Z1) := by
  have h1 : p + n * t * B1 ≤ p * n - K * h := by nlinarith
  linarith only [hZb, mul_le_mul_of_nonneg_right h1 hZ.le]

/-- (Zbound): `(p n - K h) Z1 < p + n B1`  -/
theorem lem_Zbound {p n K w h Z1 B1 C5 f e i j g X Y k Jh xh : ℝ} (hp : 0 < p) (hK : 0 < K)
    (hwK : p * w = K) (hn : n = p + K) (hB1 : 0 < B1) (hZ1 : 0 < Z1)
    (hC5def : C5 = e + f + B1) (he : 0 < e) (hf : 0 < f) (hnf : n * f ≤ h * C5)
    (h19b : n * Z1 ≤ C5) (hZdef : n * xh * Z1 = (B1 + 1) * Jh) (hJx : Jh = xh + (i - j))
    (hxh : xh = X + k) (hJ : 0 < Jh) (hX : 0 < X) (hXi : 0 < X + i) (hk : 0 ≤ k) (hj : 0 ≤ j) (hi : 0 ≤ i)
    (hg : 0 < g) (hY : 0 < Y)
    (c1f : e * ((Y + j) * i + (g + j) * k) ≤ (f + B1) * (g * Y - j ^ 2))
    (h4a : (1 + w) * f * Jh + C5 * (g + i) ≤ C5 * w * (X + i)) (hw : 0 < w) :
    (p * n - K * h) * Z1 < p + n * B1 := by
  have hC5 : 0 < C5 := by rw [hC5def]; linarith
  have hfB : 0 < f + B1 := by linarith
  have hYj : 0 < Y + j := by linarith
  have s1 : e * i ≤ (f + B1) * g := by
    have : (Y + j) * (e * i) ≤ (Y + j) * ((f + B1) * g) := by
      linarith only [c1f, mul_nonneg (mul_nonneg he.le hk) hg.le, mul_nonneg (mul_nonneg he.le hk) hj,
        mul_nonneg hfB.le (mul_nonneg hj hg.le), mul_nonneg hfB.le (sq_nonneg j)]
    exact le_of_mul_le_mul_left this hYj
  have s2 : C5 * i < (f + B1) * w * (X + i) := by
    have h1 : C5 * i ≤ (f + B1) * (g + i) := by rw [hC5def]; linarith only [s1]
    have h2 : C5 * (C5 * i) < C5 * ((f + B1) * w * (X + i)) := by
      linarith only [mul_le_mul_of_nonneg_left h1 hC5.le, mul_le_mul_of_nonneg_left h4a hfB.le,
        mul_pos (mul_pos (mul_pos hfB hf) hJ) (by linarith only [hw] : (0:ℝ) < 1 + w)]
    exact lt_of_mul_lt_mul_left h2 hC5.le
  have hq1 : (n * Z1 - (B1 + 1)) * Jh = n * Z1 * (i - j) := by
    linear_combination hZdef + (n * Z1) * hJx
  have hq2 : (i - j) * (X + i) ≤ i * Jh := by
    rw [hJx, hxh]; linarith only [mul_nonneg hi hk, mul_nonneg hj hX.le]
  have hnZ : 0 < n * Z1 := by
    have : 0 < n := by rw [hn]; linarith
    positivity
  have s3 : (n * Z1 - (B1 + 1)) * C5 < n * Z1 * w * (f + B1) := by
    have h3 : (n * Z1 - (B1 + 1)) * C5 * (Jh * (X + i)) < n * Z1 * w * (f + B1) * (Jh * (X + i)) := by
      have a1 : (n * Z1 - (B1 + 1)) * C5 * (Jh * (X + i)) = n * Z1 * C5 * ((i - j) * (X + i)) := by
        linear_combination (C5 * (X + i)) * hq1
      rw [a1]
      have t1 := mul_le_mul_of_nonneg_left hq2 (mul_pos hnZ hC5).le
      have t2 := mul_lt_mul_of_pos_left s2 (mul_pos hnZ hJ)
      linarith [t1, t2]
    exact lt_of_mul_lt_mul_right h3 (mul_pos hJ hXi).le
  have s4 : p * ((n * Z1 - (B1 + 1)) * C5) < K * (n * Z1) * (f + B1) := by
    have e : p * (n * Z1 * w * (f + B1)) = K * (n * Z1) * (f + B1) := by rw [← hwK]; ring
    have := mul_lt_mul_of_pos_left s3 hp
    linarith
  have hKn : K * (Z1 * (n * f)) ≤ K * (Z1 * (h * C5)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnf hZ1.le) hK.le
  have hKB : K * (n * Z1) * B1 ≤ K * B1 * C5 := by
    have := mul_le_mul_of_nonneg_left h19b (mul_pos hK hB1).le
    linarith
  have s5 : p * ((n * Z1 - (B1 + 1)) * C5) < (K * h * Z1 + K * B1) * C5 := by linarith [s4, hKn, hKB]
  have s6 : p * (n * Z1 - (B1 + 1)) < K * h * Z1 + K * B1 := by
    have : C5 * (p * (n * Z1 - (B1 + 1))) < C5 * (K * h * Z1 + K * B1) := by linarith [s5]
    exact lt_of_mul_lt_mul_left this hC5.le
  have e3 : n * B1 = p * B1 + K * B1 := by rw [hn]; ring
  linarith [s6, e3]

/-- `u ν ≤ d g0` -/
private theorem lem21 {g X Y i j k e f d u v g0 E D F0 : ℝ}
    (hE : E = e * X + (1 - d) * i - f * k) (hD : D = f * Y + (1 - d) * j - e * k)
    (hF : F0 = (1 - d) * g + e * i + f * j)
    (hu : u * X - v * k = i) (hv : v * Y - u * k = j) (hg0 : g0 = g - u * i - v * j)
    (hg0p : 0 ≤ g0) (hu0 : 0 ≤ u) (hDp : 0 < D) (hJp : 0 < Y + j - i + k) (hYj : 0 < Y + j)
    (c1f : e * ((Y + j) * i + (g + j) * k) ≤ (f - (1 - d)) * (g * Y - j ^ 2))
    (hf1 : f ≤ 1) (he : 0 < e) (hk : 0 ≤ k) (hj : 0 ≤ j) (hd0 : 0 ≤ d) (hY : 0 < Y) :
    u * (E - D) ≤ d * g0 := by
  have cap : (Y + j) * F0 ≤ (g + j) * D := by rw [hF, hD]; linarith only [c1f]
  have hF0 : F0 = (u + v) * D + u * (E - D) + (1 - d) * g0 := by
    rw [hF, hE, hD, hg0]; linear_combination (-e) * hu + (-f) * hv
  have hgj : g + j = g0 + (u + v) * (Y + j) - u * (Y + j - i + k) := by
    rw [hg0]; linear_combination (-1 : ℝ) * hv
  rw [hF0, hgj] at cap
  have h1 : u * (E - D) * (Y + j) ≤ g0 * (D + (d - 1) * (Y + j)) := by
    linarith only [cap, mul_nonneg hu0 (mul_nonneg hJp.le hDp.le)]
  have h2 : D + (d - 1) * (Y + j) ≤ d * (Y + j) := by
    rw [hD]; linarith only [mul_nonneg he.le hk, mul_nonneg hd0 hj, mul_nonneg (sub_nonneg.2 hf1) hY.le]
  have h3 : u * (E - D) * (Y + j) ≤ d * g0 * (Y + j) := by
    linarith only [h1, mul_le_mul_of_nonneg_left h2 hg0p]
  exact le_of_mul_le_mul_right h3 hYj

/-- `n h <= t (n e - m C5)` -/
private theorem lem23 {p q r a b c d e f s t n h m : ℝ} (hs : 0 < s) (hr1 : r ≤ 1)
    (hqp : p = 1 + s * (a - 1) + t * (d - 1)) (hqq : q = s * b + t * e) (hqr : r = s * c + t * f)
    (hmh : m + h = q + r - 1) (hn : n = p + (q + r - 1)) (hnb : n * b ≤ m * (b + c - (1 - a))) (hn0 : 0 < n) :
    n * h ≤ t * (n * e - m * (e + f - (1 - d))) := by
  have hn' : n = s * (b + c - (1 - a)) + t * (e + f - (1 - d)) := by
    rw [hn, hqq, hqr, hqp]; ring
  have h1 : n * h ≤ n * (q - m) := by nlinarith only [hmh, hn0, mul_nonneg hn0.le (sub_nonneg.2 hr1)]
  have h2 : n * (q - m) = n * s * b + n * t * e - n * m := by rw [hqq]; ring
  have h3 : n * m = m * (s * (b + c - (1 - a)) + t * (e + f - (1 - d))) := by rw [← hn']; ring
  linarith only [h1, h2, h3, mul_le_mul_of_nonneg_left hnb hs.le]

/-- `m f < h e` for `d > 1` -/
theorem lem_mf {p q r a b d e f s t n h m B1 : ℝ} (hp : 0 < p) (ha0 : 0 < a) (hap : a < p) (hb : 0 < b)
    (hs1 : s < 1) (hh : 0 < h) (hm : 0 < m) (he : 0 < e) (hr1 : r ≤ 1)
    (hp1 : p < 1) (hB1p : 0 < B1) (hB1 : B1 = d - 1)
    (hqp : p = 1 + s * (a - 1) + t * (d - 1)) (hqq : q = s * b + t * e)
    (hmh : m + h = q + r - 1) (hn : n = p + (q + r - 1))
    (hnf : n * f ≤ h * (e + f - (1 - d))) (hpb : p * b < m * a) : m * f < h * e := by
  have hmq : m ≤ q := by linarith
  have hbm : b < m := by
    have : p * b < p * m := by linarith only [hpb, mul_lt_mul_of_pos_left hap hm]
    exact lt_of_mul_lt_mul_left this hp.le
  have hqb : 0 < q - b := by linarith
  have e0 : p - a - t * B1 = (1 - s) * (1 - a) := by rw [hB1]; linear_combination hqp
  have h1 : t * B1 < p - a := by linarith only [e0, mul_pos (sub_pos.2 hs1) (sub_pos.2 (hap.trans hp1))]
  have h2 : q - b < t * e := by nlinarith only [hb, hs1, hqq]
  have h3 : B1 * (q - b) < e * (p - a) := by
    linarith only [mul_lt_mul_of_pos_left h2 hB1p, mul_lt_mul_of_pos_left h1 he]
  have h4 : q * (p - a) < p * (q - b) := by linarith only [hpb, mul_le_mul_of_nonneg_right hmq ha0.le]
  have h5 : B1 * q < p * e := by
    have : (q - b) * (B1 * q) < (q - b) * (p * e) := by
      linarith only [mul_lt_mul_of_pos_left h3 (by linarith : (0:ℝ) < q), mul_lt_mul_of_pos_left h4 he]
    exact lt_of_mul_lt_mul_left this hqb.le
  have h6 : m * B1 < p * e := by linarith only [h5, mul_le_mul_of_nonneg_right hmq hB1p.le]
  have h7 : (p + m) * f ≤ h * (e + B1) := by
    have hn' : n = p + m + h := by linarith
    have h0 : n * f ≤ h * (e + f + B1) := by rw [hB1]; linarith [hnf]
    rw [hn'] at h0
    linarith only [h0]
  have h8 : m * ((p + m) * f) ≤ m * (h * (e + B1)) := mul_le_mul_of_nonneg_left h7 hm.le
  have h9 : (p + m) * (m * f) < (p + m) * (h * e) := by linarith only [h8, mul_lt_mul_of_pos_left h6 hh]
  exact lt_of_mul_lt_mul_left h9 (by linarith)

/-- `i <= j` branch: `n d u <= m C5` -/
theorem lem_case1 {p K h m u v μ X Y k i j n d σ C5 : ℝ}
    (hu : u * X - v * k = i) (hv : v * Y - u * k = j) (hμ : μ = u + v)
    (hh : h * (X + Y + 2 * k) = n * (X + k) - p * (X + i - j + k)) (hn : n = p + K)
    (hmh : m + h = K) (hm : 0 < m) (hμK : p * μ < K) (hij : i ≤ j) (hσ : 0 ≤ σ)
    (hC5 : C5 = d * (1 + μ) + σ) (hd0 : 0 ≤ d) (hS : 0 < X + Y + 2 * k) (hYk : 0 < Y + k) :
    n * (d * u) ≤ m * C5 := by
  subst hμ; subst hn; obtain rfl : K = m + h := hmh.symm
  have A : (X + Y + 2 * k) * (m - p * u) = (Y + k) * ((m + h) - p * (u + v)) := by
    linear_combination (-1 : ℝ) * hh - p * hu + p * hv
  have B : (X + Y + 2 * k) * (m * v - h * u) = -(i - j) * ((m + h) - p * (u + v)) := by
    linear_combination (-(u + v)) * hh + (m + h) * hv - (m + h) * hu
  have A' : 0 ≤ m - p * u := by
    by_contra hneg; push Not at hneg
    linarith only [A, mul_pos hS (neg_pos.2 (sub_neg.2 (by linarith only [hneg] : m < p * u) )), mul_pos hYk (sub_pos.2 hμK)]
  have B' : 0 ≤ m * v - h * u := by
    by_contra hneg; push Not at hneg
    linarith only [B, mul_pos hS (neg_pos.2 hneg), mul_nonneg (sub_nonneg.2 hij) (sub_pos.2 hμK).le]
  have C : (p + (m + h)) * u ≤ m * (1 + (u + v)) := by linarith only [A', B']
  rw [hC5]
  linarith only [mul_le_mul_of_nonneg_left C hd0, mul_nonneg hm.le hσ]

/-- `i > j` branch -/
private theorem lem_case2 {p K h m u v μ X Y k i j n d σ C5 Z1 : ℝ}
    (hu : u * X - v * k = i) (hv : v * Y - u * k = j) (hv0 : 0 ≤ v) (hp0 : 0 ≤ p) (hμ : μ = u + v)
    (hh : h * (X + Y + 2 * k) = n * (X + k) - p * (X + i - j + k)) (hn : n = p + K)
    (hmh : m + h = K) (hm : 0 < m) (hij : j ≤ i) (hσ : 0 ≤ σ)
    (hC5 : C5 = d * (1 + μ) + σ) (hd0 : 0 ≤ d)
    (hZdef : n * (X + k) * Z1 = d * (X + k + (i - j))) (hxh : 0 < X + k) :
    n * (d * u) - m * C5 ≤ n * h * Z1 - d * (K - p * u) := by
  subst hμ; subst hn; obtain rfl : K = m + h := hmh.symm
  have key : (X + k) * ((p + (m + h)) * u - m * (1 + (u + v)) + ((m + h) - p * u)) =
      h * (X + k + (i - j)) - v * p * (i - j) := by
    linear_combination v * hh + h * hu - h * hv
  have e : (X + k) * (p + (m + h)) * h * Z1 = h * d * (X + k + (i - j)) := by
    linear_combination h * hZdef
  have fin : (X + k) * ((p + (m + h)) * h * Z1 - d * ((m + h) - p * u) - ((p + (m + h)) * (d * u) - m * C5)) =
      d * v * p * (i - j) + (X + k) * m * σ := by
    linear_combination e + (-d) * key + ((X + k) * m) * hC5
  have : 0 ≤ (X + k) * ((p + (m + h)) * h * Z1 - d * ((m + h) - p * u) - ((p + (m + h)) * (d * u) - m * C5)) := by
    rw [fin]
    have t1 := mul_nonneg (mul_nonneg (mul_nonneg hd0 hv0) hp0) (sub_nonneg.2 hij)
    have t2 := mul_nonneg (mul_nonneg hxh.le hm.le) hσ
    linarith
  have h2 := nonneg_of_mul_nonneg_right this hxh
  linarith

/-- `1 - a ≤ b` from the 012 cap -/
theorem alpha_b {g X i j k a b c : ℝ} (hc0 : 0 < c) (hg : 0 < g) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hX : 0 < X) (hgX : i ^ 2 < g * X)
    (c1b : c * ((X + i) * j + (g + i) * k) ≤ (b - (1 - a)) * (g * X - i ^ 2)) : 1 - a ≤ b := by
  have h0 : 0 ≤ c * ((X + i) * j + (g + i) * k) := by positivity
  by_contra hneg; push Not at hneg
  linarith only [c1b, h0, mul_pos (sub_pos.2 hneg) (sub_pos.2 hgX)]

/-- the cap `(Y + j) F0 ≤ (g + j) D` from the 012 cap -/
theorem lem_cap {g Y j k e f d i D F0 : ℝ}
    (hD : D = f * Y + (1 - d) * j - e * k)
    (hF : F0 = (1 - d) * g + e * i + f * j)
    (c1f : e * ((Y + j) * i + (g + j) * k) ≤ (f - (1 - d)) * (g * Y - j ^ 2)) :
    (Y + j) * F0 ≤ (g + j) * D := by
  rw [hF, hD]; linarith only [c1f]

set_option maxHeartbeats 1600000 in
/-- **the pure scalar form of `Upper3` for `d > 1`**:
`T1 = z5 - z4 = N.N - M.N`, `T2 = z5 - z6`, `T3 = z5` at the view `N = x5 - x0`. -/
theorem upper3_pure_gt1 {g X Y i j k p q r a b c d e f s t w μ h m E D F0 : ℝ}
    (hE : E = e * X + (1 - d) * i - f * k) (hD : D = f * Y + (1 - d) * j - e * k)
    (hF : F0 = (1 - d) * g + e * i + f * j)
    (hg : 0 < g) (hX : 0 < X) (hY : 0 < Y) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hXY : k ^ 2 < X * Y) (hgX : i ^ 2 < g * X)
    (hdet : Y * i ^ 2 + 2 * k * i * j + X * j ^ 2 < g * (X * Y - k ^ 2))
    (ha0 : 0 < a) (hap : a < p) (hp1 : p < 1) (hb : 0 < b) (he : 0 < e) (hf : 0 < f)
    (hfr : f < r) (hrc : r ≤ c) (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t)
    (hqp : p = 1 + s * (a - 1) + t * (d - 1)) (hqq : q = s * b + t * e) (hqr : r = s * c + t * f)
    (hr1 : r ≤ 1) (hq1 : q ≤ 1) (hd1 : 1 < d)
    (hμ : μ * (X * Y - k ^ 2) = (Y + k) * i + (X + k) * j) (hwμ : μ < w) (hw : 0 < w)
    (cap5 : 1 + d * μ ≤ e + f)
    (c1b : c * ((X + i) * j + (g + i) * k) ≤ (b - (1 - a)) * (g * X - i ^ 2))
    (c1f : e * ((Y + j) * i + (g + j) * k) ≤ (f - (1 - d)) * (g * Y - j ^ 2))
    (h4a : (1 + w) * f * (X + i - j + k) + (e + f - (1 - d)) * (g + i) ≤
      (e + f - (1 - d)) * w * (X + i))
    (hJ : 0 < X + i - j + k) (hJ2 : 0 < Y + j - i + k) (hν : 0 < E - D) (hE0 : 0 < E)
    (hh : h * (X + Y + 2 * k) = p * (1 + w) * (X + k) - p * (X + i - j + k))
    (hnf : p * (1 + w) * f ≤ h * (e + f - (1 - d)))
    (hnb : p * (1 + w) * b ≤ m * (b + c - (1 - a)))
    (hm : 0 < m) (hh0 : 0 < h) (hh1 : h < 1) (hmh : m + h = q + r - 1) (hpb : p * b < m * a)
    (hG4 : 0 < 1 + a * w - b - c) (hP5 : -p * F0 + (q - 1) * E + r * D ≤ 0)
    (hwK : p * w = q + r - 1) (hN2 : 0 < -(d - 1) * F0 + e * E + f * D) :
    0 < -(d - a) * F0 + (e - b) * E + (f - c) * D ∧ 0 < -d * F0 + e * E + (f - 1) * D ∧
      0 < -d * F0 + e * E + f * D := by
  have hp : 0 < p := ha0.trans hap
  have hB1p : 0 < d - 1 := by linarith only [hd1]
  have hd0 : 0 ≤ d := by linarith only [ha0, hap, hp1, hd1]
  obtain ⟨u, v, hu, hv, hu0, hv0, huv⟩ := exists_uv hX hY hi hj hk hXY hμ
  obtain ⟨K, hK⟩ : ∃ K, K = q + r - 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by linarith only [hm, hh0, hmh, hK]
  have hK1 : K ≤ 1 := by linarith only [hr1, hq1, hK]
  have hnK : p * (1 + w) = p + K := by linear_combination hwK - hK
  have hn0 : 0 < p + K := by linarith only [ha0, hap, hm, hh0, hmh, hK]
  rw [hnK] at hh hnf hnb
  have hmhK : m + h = K := by linarith only [hmh, hK]
  have hH0 : 0 < X * Y - k ^ 2 := by linarith
  have hu' : u * (X * Y - k ^ 2) = Y * i + k * j := by linear_combination Y * hu + k * hv
  have hv' : v * (X * Y - k ^ 2) = X * j + k * i := by linear_combination X * hv + k * hu
  obtain ⟨g0, hg0⟩ : ∃ g0, g0 = g - u * i - v * j := ⟨_, rfl⟩
  have hg0p : 0 < g0 := by
    have : g0 * (X * Y - k ^ 2) = g * (X * Y - k ^ 2) - (Y * i ^ 2 + 2 * k * i * j + X * j ^ 2) := by
      rw [hg0]; linear_combination (-i) * hu' + (-j) * hv'
    exact (pos_iff_pos_of_mul_pos (by rw [this]; linarith only [hdet])).2 hH0
  have hf1 : f ≤ 1 := by linarith only [hfr, hr1]
  have hYj : 0 < Y + j := by linarith only [hY, hj]
  have hmf : m * f < h * e :=
    lem_mf hp ha0 hap hb hs1 hh0 hm he hr1 hp1 hB1p rfl hqp hqq hmh (by rw [hK]) hnf hpb
  have hc0 : 0 < c := by linarith only [hf, hfr, hrc]
  have hbm : b < m := by
    have : p * b < p * m := by have := mul_lt_mul_of_pos_left hap hm; linarith only [hpb, this]
    exact lt_of_mul_lt_mul_left this hp.le
  have hμ0 : 0 ≤ μ := by rw [← huv]; linarith only [hu0, hv0]
  have hQ : 1 ≤ e + f := by have := mul_nonneg hd0 hμ0; linarith only [cap5, this]
  have hKe : m < K * e := by
    have h1 : K * e = m * e + h * e := by rw [← hmhK]; ring
    have h2 := mul_le_mul_of_nonneg_left hQ hm.le
    linarith only [hmf, h1, h2]
  have heb : b < e := by
    have := mul_le_mul_of_nonneg_right hK1 he.le
    linarith only [hbm, hKe, this]
  have cap := lem_cap hD hF c1f
  have hF0 : F0 = (u + v) * D + u * (E - D) + (1 - d) * g0 := by
    rw [hF, hE, hD, hg0]; linear_combination (-e) * hu + (-f) * hv
  by_cases hD0 : D ≤ 0
  · have hF0le : F0 ≤ 0 := by
      by_contra hneg; push Not at hneg
      have := mul_pos hYj hneg
      have := mul_nonneg (by linarith only [hg, hj] : (0:ℝ) ≤ g + j) (neg_nonneg.2 hD0)
      linarith
    refine ⟨?_, ?_, ?_⟩
    · have t1 := mul_nonneg (sub_nonneg.2 (show a ≤ d by linarith only [hap, hp1, hd1])) (neg_nonneg.2 hF0le)
      have t2 := mul_pos (sub_pos.2 heb) hE0
      have t3 := mul_nonneg (sub_nonneg.2 (hfr.le.trans hrc)) (neg_nonneg.2 hD0)
      linarith only [t1, t2, t3]
    · linarith only [hN2, hD0, hF0le]
    · linarith only [hN2, hF0le]
  · push Not at hD0
    have hS : 0 < X + Y + 2 * k := by linarith only [hX, hY, hk]
    have hxh : 0 < X + k := by linarith only [hX, hk]
    obtain ⟨σ, hσdef⟩ : ∃ σ, σ = e + f - 1 - d * (u + v) := ⟨_, rfl⟩
    have hσ : 0 ≤ σ := by rw [hσdef, huv]; linarith only [cap5]
    obtain ⟨R5, hR5def⟩ : ∃ R5, R5 = f - d * v - σ := ⟨_, rfl⟩
    obtain ⟨θ, hθ⟩ : ∃ θ, p * θ = p * (1 - b) - a * (1 - q) := ⟨(p * (1 - b) - a * (1 - q)) / p, by field_simp⟩
    obtain ⟨C5, hC5def⟩ : ∃ C5, C5 = e + f - (1 - d) := ⟨_, rfl⟩
    have hC5A : C5 = d * (1 + (u + v)) + σ := by rw [hC5def, hσdef]; ring
    have hC5p : 0 < C5 := by rw [hC5def]; linarith only [hb, hf, hd1, heb]
    have hnf' : (p + K) * f ≤ h * C5 := by rw [hC5def]; exact hnf
    have hnb' : (p + K) * b ≤ m * (b + c - (1 - a)) := hnb
    obtain ⟨Z1, hZ1def⟩ : ∃ Z1, Z1 = d * (X + i - j + k) / ((p + K) * (X + k)) := ⟨_, rfl⟩
    have hZ1 : 0 < Z1 := by rw [hZ1def]; positivity
    have hZdef : (p + K) * (X + k) * Z1 = d * (X + i - j + k) := by
      rw [hZ1def]; field_simp
    have hJx : X + i - j + k = (X + k) + (i - j) := by ring
    have hJA : X + i - j + k = (1 + (u + v)) * (X + k) - v * (X + Y + 2 * k) := by
      linear_combination (-1 : ℝ) * hu + hv
    have h1920 : R5 ≤ h * Z1 ∧ (p + K) * Z1 ≤ C5 := by
      have hxn : 0 < (X + k) / (X + Y + 2 * k) := by positivity
      have hhK : h < p + K := by linarith only [ha0, hap, hb, hmh, hK, hbm]
      have hhx : h < (p + K) * ((X + k) / (X + Y + 2 * k)) := by
        rw [mul_div_assoc', lt_div_iff₀ hS]; have := mul_pos hp hJ; linarith only [hh, this]
      refine step19 (x := (X + k) / (X + Y + 2 * k)) (J := (X + i - j + k) / (X + Y + 2 * k))
        (A1 := 1 + (u + v)) hn0 hxn hd0 hv0 hσ hhK hhx ?_ hC5A hR5def hnf' ?_
      · rw [div_eq_iff hS.ne']; rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hS.ne']
        linarith only [hu, hv]
      · calc (p + K) * ((X + k) / (X + Y + 2 * k)) * Z1 = ((p + K) * (X + k) * Z1) / (X + Y + 2 * k) := by ring
          _ = d * ((X + i - j + k) / (X + Y + 2 * k)) := by rw [hZdef]; ring
    obtain ⟨h19, h19b⟩ := h1920
    have hZb := lem_Zbound (n := p + K) (w := w) (h := h) (Z1 := Z1) (B1 := d - 1) (C5 := C5) (Jh := X + i - j + k)
      (xh := X + k) hp hK0 (by linarith only [hwK, hK]) rfl hB1p hZ1 (by rw [hC5def]; ring) he hf hnf' h19b
      (by rw [hZdef]; ring) hJx rfl hJ hX (by linarith only [hX, hi]) hk hj hi hg hY (by linarith only [c1f])
      (by rw [hC5def] at *; linarith only [h4a]) hw
    have h12 := lem12 (n := p + K) (K := K) (h := h) (m := m) (s := s) (t := t) (a := a) (b := b) (c := c)
      (f := f) (r := r) (B1 := d - 1) hp hh0 hm rfl hmhK hnb'
      (alpha_b hc0 hg hi hj hk hX hgX c1b) hs ht hf (by linarith only [hqp]) hqr hr1
    have hθb := th_bound (B1 := d - 1) ha0 hap hp1 hs1 hh1 hr1 rfl hqp hmh hpb hθ
    have h20 := lem20 (n := p + K) hh0 hK1 hZ1 hZb h12
    have hn1 : 1 < p + K := by
      by_contra hneg; push Not at hneg
      have : p * (p + K - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith only [hneg])
      have := mul_pos (mul_pos hn0 ht) hB1p
      linarith [h12]
    have hμK : p * μ < K := by have := mul_lt_mul_of_pos_left hwμ hp; linarith only [hwK, hK, this]
    have hpu : p * u ≤ p * μ := mul_le_mul_of_nonneg_left (by linarith only [hv0, huv]) hp.le
    have hKu : 0 < K - p * u := by linarith only [hμK, hpu]
    have h23 := lem23 (n := p + K) hs hr1 hqp hqq hqr hmh (by rw [hK]) hnb' hn0
    rw [← hC5def] at h23
    have hC5' : C5 = d * (1 + μ) + σ := by rw [hC5A, huv]
    have hYk : 0 < Y + k := by linarith only [hY, hk]
    have hcase : ((X + i - j + k) ≤ (X + k) ∧ (p + K) * ((d - 1 + 1) * u) ≤ m * C5) ∨
        ((p + K) * ((d - 1 + 1) * u) - m * C5 ≤ (p + K) * h * Z1 - (d - 1 + 1) * (K - p * u)) := by
      by_cases hij : i ≤ j
      · left
        refine ⟨by linarith only [hij], ?_⟩
        have := lem_case1 (μ := μ) (n := p + K) hu hv huv.symm hh rfl hmhK hm hμK hij hσ hC5' hd0 hS hYk
        simpa only [sub_add_cancel] using this
      · right
        have := lem_case2 (μ := μ) (n := p + K) (Z1 := Z1) hu hv hv0 hp.le huv.symm hh rfl hmhK hm
          (not_le.1 hij).le hσ hC5' hd0 (by linarith only [hZdef]) hxh
        simpa only [sub_add_cancel] using this
    have hR16 : R5 * (E - D) + d * (1 - d) * g0 < θ * (E - D) := by
      by_contra hneg; push Not at hneg
      have h21 := lem21 hE hD hF hu hv hg0 hg0p.le hu0 hD0 hJ2 hYj c1f hf1 he hk hj hd0 hY
      have hge : θ + (d - 1) * u ≤ R5 := by
        by_contra hlt; push Not at hlt
        have a1 := mul_lt_mul_of_pos_right hlt hν
        have a2 := mul_le_mul_of_nonneg_left h21 hB1p.le
        linarith only [hneg, a1, a2]
      exact assemble_gt1 (B1 := d - 1) (e := e) (x := X + k) (J := X + i - j + k) (m := m) (C5 := C5) (K := K)
        hp hp1 (by linarith only [hb, hh0, hmh, hK, hbm]) hn1 hh0 hh1 ht hB1p hu0 hxh hθb hge h19 rfl hKu h20
        (by simpa only [sub_add_cancel] using hZdef) (by rw [hR5def, hσdef]; linarith only [])
        (by simpa only [sub_add_cancel] using h23) hcase
    have hθ1 : θ < 1 := by
      have h1 := mul_pos hp hb
      have h2 := mul_nonneg ha0.le (sub_nonneg.2 hq1)
      have : 0 < p * (1 - θ) := by linarith only [hθ, h1, h2]
      have := (pos_iff_pos_of_mul_pos this).1 hp
      linarith only [this]
    have hT2 : -d * F0 + e * E + (f - 1) * D = (1 - R5) * (E - D) + σ * D - d * (1 - d) * g0 := by
      rw [hR5def, hσdef, hF0]; ring
    have hT2p : 0 < (1 - R5) * (E - D) + σ * D - d * (1 - d) * g0 := by
      have h1 := mul_pos (sub_pos.2 hθ1) hν
      have h2 := mul_nonneg hσ hD0.le
      linarith only [hR16, h1, h2]
    have hT1 : p * (-(d - a) * F0 + (e - b) * E + (f - c) * D) =
        p * (θ * (E - D) - (R5 * (E - D) + d * (1 - d) * g0)) + p * σ * D +
        p * (1 + a * w - b - c) * D - a * (-p * F0 + (q - 1) * E + r * D) := by
      rw [hR5def, hσdef]
      linear_combination (-(d * p)) * hF0 + (-(E - D)) * hθ + (-(a * D)) * hwK
    refine ⟨?_, ?_, ?_⟩
    · have h1 := mul_pos hp (sub_pos.2 hR16)
      have h2 := mul_nonneg (mul_nonneg hp.le hσ) hD0.le
      have h3 := mul_pos (mul_pos hp hG4) hD0
      have h4 := mul_nonneg ha0.le (neg_nonneg.2 hP5)
      have : 0 < p * (-(d - a) * F0 + (e - b) * E + (f - c) * D) := by rw [hT1]; linarith only [h1, h2, h3, h4]
      exact (pos_iff_pos_of_mul_pos this).1 hp
    · rw [hT2]; exact hT2p
    · have : -d * F0 + e * E + f * D = (-d * F0 + e * E + (f - 1) * D) + D := by ring
      rw [this, hT2]; linarith only [hD0, hT2p]

/-! ### bridge from `PW` (d > 1) -/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC Minimality.T24.Corner
  Minimality.TailK2Close Minimality.Res236K Minimality.CoverOB1 Minimality.C2E36 Minimality.LeafB
  Minimality.LeafB.B2

theorem inner_frame {x : Fin 7 → ℝ³} (P Q R : ℝ) (w : ℝ³) :
    ⟪b2vec x P Q R, w⟫ = P * ⟪x 0 - x 1, w⟫ + Q * ⟪x 2 - x 1, w⟫ + R * ⟪x 6 - x 1, w⟫ := by
  unfold b2vec; simp only [inner_add_left, real_inner_smul_left]

set_option maxHeartbeats 1600000 in
theorem upper3_gt1 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t)
    (hd1 : 1 < oblX0 x 5) : E05.Upper3 x := by
  have hCR := h.cr
  have hq := h.q1
  have hr := h.r1
  have Tt := M4.type24OfFac F
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  obtain ⟨hp0, hr0, g11, g00, i0, j0, k0, e3', hwi, hrow1, hjJ, hiJ, -⟩ :=
    A81.ingredients F hCR hq hr
  obtain ⟨-, -, hY, -, -, -, hXY'⟩ := A590.gram_facts F hCR.1
  obtain ⟨-, -, hgX', -⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
  have hgY' := b2gY_pos hCR
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  obtain ⟨hq1, hq2, hq3⟩ := A61.quad_obl F hs ht hx3
  have hqp : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by linarith
  have pa := P4c.pa_of h
  have hcap5 := A84.cap126_5 F hCR hq hr h.res h.s1 h.t1 h.tau hCR.2.1.1.2.2.2.1
  have hQ1 := q_lt F
  have hw : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have hwμ : A84.muCap x < omega3 x := by
    have hd0 : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
    exact lt_of_mul_lt_mul_left (by linarith : oblX0 x 5 * A84.muCap x < oblX0 x 5 * omega3 x) hd0.le
  have hH : 0 < Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2 := by rw [neg_sq]; exact hXY'
  have hμ : A84.muCap x * (Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2) =
      (Gm x 2 2 + -Gm x 1 2) * (-Gm x 0 1) + (Gm x 1 1 + -Gm x 1 2) * (-Gm x 0 2) := by
    unfold A84.muCap; exact div_mul_cancel₀ _ hH.ne'
  have c1b := JE.cap4v hCR hr
  have c1f := cap5v hCR hq
  obtain ⟨-, hA20⟩ := a20row hCR hq hr h.res
  have hν := A46b.nu_pos F hCR hq hr h.res (HB.hB_of_core hCR hq hr).2
  have hP5' := b2_p5 F h.p5
  obtain ⟨hE0, hD0, hF0, hE1, hD1, hF1, hLA, hLB, hLC⟩ := b2_frameEq F
  have hnuE := b2_nuE x
  have hFoot := Rows.foot_h F
  have hnf := Rows.foot_nf F h
  have hnb := Rows.foot_nb F h
  obtain ⟨hm, hh0, -, -⟩ := A84.lam_range F hCR hq hr
  have hmh := Rows.m_add_h (x := x)
  have hpb := Rows.row_pb h
  have hhp := Rows.row_hp h
  have hs7 := Rows.supp7 F 4 (by decide)
  have hwK := omega3_mul_X0 F
  have hEpos : 0 < ⟪x 2 - x 1, x 5 - x 0⟫ := JE.sixIn_PW h |>.1
  have hinj := H24.SAT.inj_of_fac F
  have hN2 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))
  have hN5 : x 5 - x 0 = b2vec x (oblX0 x 5 - 1) (oblX2 x 5) (oblX6 x 5) := b2vN F 5
  have hN2e : ⟪x 5 - x 0, x 5 - x 0⟫ = (oblX0 x 5 - 1) * ⟪x 0 - x 1, x 5 - x 0⟫ +
      oblX2 x 5 * ⟪x 2 - x 1, x 5 - x 0⟫ + oblX6 x 5 * ⟪x 6 - x 1, x 5 - x 0⟫ := by
    have := inner_frame (x := x) (oblX0 x 5 - 1) (oblX2 x 5) (oblX6 x 5) (x 5 - x 0)
    rw [← hN5] at this
    exact this
  have hK := Tt
  have key := upper3_pure_gt1 (g := Gm x 0 0) (X := Gm x 1 1) (Y := Gm x 2 2) (i := -Gm x 0 1)
    (j := -Gm x 0 2) (k := -Gm x 1 2) (p := oblX0 x 3) (q := oblX2 x 3) (r := oblX6 x 3)
    (a := oblX0 x 4) (b := oblX2 x 4) (c := oblX6 x 4) (d := oblX0 x 5) (e := oblX2 x 5)
    (f := oblX6 x 5) (s := s) (t := t) (w := omega3 x) (μ := A84.muCap x)
    (h := Rows.hF x) (m := Rows.mF x)
    (E := ⟪x 2 - x 1, x 5 - x 0⟫) (D := ⟪x 6 - x 1, x 5 - x 0⟫)
    (F0 := -⟪x 0 - x 1, x 5 - x 0⟫)
    hE0 hD0 hF0
    g00 g11 hY i0 j0 k0 (by rw [neg_sq]; linarith only [hXY']) (by rw [neg_sq]; linarith only [hgX'])
    (b2hdet_of F) (Tt.X0_pos (v := 4) (by decide)) pa h.p1 (Tt.X2_pos (v := 4) (by decide))
    (Tt.X2_pos (v := 5) (by decide)) (Tt.X6_pos (v := 5) (by decide)) (P4c.fr_of h)
    (A61.r_le_c F h.j8 pa hr') hs h.s1 ht hqp hq2 hq3 hr' hq' hd1 hμ hwμ hw hcap5
    (by linarith only [c1b]) (by linarith only [c1f]) (by linarith only [hA20]) (by linarith only [k0, hjJ])
      (by linarith only [k0, hiJ])
    (by rw [← hnuE]; exact hν) hEpos hFoot hnf hnb hm hh0
    (lt_of_lt_of_le hhp (pow_lt_one₀ (Tt.X0_pos (v := 3) (by decide)).le h.p1 (by norm_num)).le) hmh hpb
    (by
      have hp3 := Tt.X0_pos (v := 3) (by decide)
      have e : oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1) = oblX0 x 3 * (oblX0 x 4 * omega3 x) := by
        rw [← hwK]; ring
      have h2 : oblX0 x 3 * (oblX2 x 4 + oblX6 x 4 - 1) < oblX0 x 3 * (oblX0 x 4 * omega3 x) := by
        rw [← e]; exact hs7
      have := lt_of_mul_lt_mul_left h2 hp3.le
      linarith only [this])
    hP5' (by linarith only [hwK]) (by rw [hN2e] at hN2; linarith only [hN2])
  obtain ⟨T1, T2, T3⟩ := key
  have hx54 : x 5 - x 4 = b2vec x (oblX0 x 5 - oblX0 x 4) (oblX2 x 5 - oblX2 x 4) (oblX6 x 5 - oblX6 x 4) :=
    b2vD F 5 4
  have hx51 : x 5 - x 1 = b2vec x (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) := by
    unfold b2vec; rw [A66.coord_eq F 5]
  have hx61 : x 6 - x 1 = b2vec x 0 0 1 := b2vC x
  refine ⟨?_, ?_, ?_⟩
  · have e : ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 4, x 5 - x 0⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [hx54, inner_frame] at e
    linarith only [T1, e]
  · have e : ⟪x 5 - x 6, x 5 - x 0⟫ = ⟪x 5 - x 1, x 5 - x 0⟫ - ⟪x 6 - x 1, x 5 - x 0⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [e, hx51, inner_frame]
    linarith only [T2]
  · rw [hx51, inner_frame]; linarith only [T3]

end Minimality.LeafB.Upper3S
