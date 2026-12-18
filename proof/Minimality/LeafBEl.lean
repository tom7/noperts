module

public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB.SingleJK

/-- A148 1b: strict n4 support at 3 and strict n7 support at 4 give `a q > p b`.
`PW = p + q + r - 1 = p W`, `C4 = b + c - α > 0`. -/
theorem aq_pb_pos {a b p q PW C4 : ℝ} (ha : 0 < a) (hb : 0 < b) (hC4 : 0 < C4)
    (h1 : b * PW < q * C4) (h2 : C4 * p < a * PW) : p * b < a * q := by
  have h3 : b * (C4 * p) < b * (a * PW) := mul_lt_mul_of_pos_left h2 hb
  have h4 : a * (b * PW) < a * (q * C4) := mul_lt_mul_of_pos_left h1 ha
  have : C4 * (p * b) < C4 * (a * q) := by nlinarith
  exact lt_of_mul_lt_mul_left this hC4.le

/-- A148 1b (9): `f ≤ u` where `u = (1-s)/t` (written `1 - s = t u`). -/
theorem u_ge_f {a b c d e f s t u p q r J8 I8 : ℝ} (ha : 0 < a) (hf : 0 < f)
    (hs : 0 < s) (ht : 0 < t) (hca : 1 - a < c) (hfb : 1 - d ≤ f)
    (hu : 1 - s = t * u)
    (hp : p = 1 - s * (1 - a) - t * (1 - d)) (hr : r = s * c + t * f)
    (hq : q = s * b + t * e)
    (hr1 : r ≤ 1) (hJ8 : 0 ≤ J8)
    (inc1 : p * I8 + q * J8 = 1 - r) (inc2 : a * I8 + b * J8 = 1 - c)
    (hapb : 0 < a * q - p * b) : f ≤ u := by
  by_contra hlt
  push Not at hlt
  have hfu : 0 < f - u := by linarith
  -- (aq - pb) J8 = a(1-r) - p(1-c)
  have e1 : (a * q - p * b) * J8 = a * (1 - r) - p * (1 - c) := by
    linear_combination a * inc1 - p * inc2
  have e2 : a * (1 - r) - p * (1 - c)
      = t * (a * (u - f) + ((1 - d) - u) * (1 - c)) := by
    have hs' : s = 1 - t * u := by linarith
    subst hp hr; rw [hs']; ring
  have h0 : 0 ≤ a * (u - f) + ((1 - d) - u) * (1 - c) := by
    have : 0 ≤ t * (a * (u - f) + ((1 - d) - u) * (1 - c)) := by
      rw [← e2, ← e1]; exact mul_nonneg hapb.le hJ8
    by_contra hneg; push Not at hneg
    nlinarith [mul_neg_of_pos_of_neg ht hneg]
  -- 1 - r = s(1-c) + t(u - f) ≥ 0
  have e3 : 1 - r = s * (1 - c) + t * (u - f) := by
    have hs' : s = 1 - t * u := by linarith
    rw [hr, hs']; ring
  have hc1 : 0 < 1 - c := by
    by_contra hh; push Not at hh
    have : s * (1 - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le hh
    nlinarith [mul_pos ht hfu]
  have hb1 : 0 < (1 - d) - u := by
    by_contra hh; push Not at hh
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hc1.le hh, mul_pos ha hfu]
  have : a * (f - u) ≤ (f - u) * (1 - c) := by
    nlinarith [mul_le_mul_of_nonneg_right hfb hc1.le, mul_pos hb1 hc1]
  have hmul : a * (f - u) ≤ (f - u) * (1 - c) := this
  have : a ≤ 1 - c := by
    by_contra hh; push Not at hh
    nlinarith [mul_lt_mul_of_pos_right hh hfu]
  linarith

/-- A148 1b: `B0 ≥ 0` and `A0 ≥ 0` from (1), (2), facet-8 incidence at 4, `0 ≤ J8 < 1`. -/
theorem B0_A0 {a b c l I8 J8 : ℝ} (ha : 0 < a) (hl : 0 < l) (hJ0 : 0 ≤ J8) (hJ1 : J8 < 1)
    (h1 : 0 ≤ I8 + l * J8) (h2 : b ≤ l * (c - (1 - a)))
    (inc2 : a * I8 + b * J8 = 1 - c) :
    0 ≤ a * l - b ∧ 0 ≤ a * l - b - (c - 1) := by
  have hC0 : c - 1 = (a * l - b) * J8 - a * (I8 + l * J8) := by linear_combination inc2
  have hB : 0 ≤ a * l - b := by
    by_contra hh; push Not at hh
    have hle : c - 1 ≤ (a * l - b) * J8 := by nlinarith [mul_nonneg ha.le h1]
    have : (a * l - b) + l * (c - 1) ≥ 0 := by nlinarith
    nlinarith [mul_nonneg hl.le hJ0, mul_neg_of_neg_of_pos hh (show 0 < 1 + l * J8 by positivity)]
  refine ⟨hB, ?_⟩
  have hle : c - 1 ≤ (a * l - b) * J8 := by nlinarith [mul_nonneg ha.le h1]
  nlinarith [mul_nonneg hB (sub_nonneg.2 hJ1.le)]

/-- A148 (10): `t (n - L u) ≥ s S` from row (4) multiplied by `p`.
Variables: `y C5 = f`, `p w = q + r - 1`, `W = 1 + w`, `n = e + l β + f h`, `J = 1 - h`. -/
theorem t_n_Lu {a b c d e f l h s t u p q r w y : ℝ}
    (hp0 : 0 < p) (hs : 1 - s = t * u)
    (hp : p = 1 - s * (1 - a) - t * (1 - d)) (hr : r = s * c + t * f)
    (hq : q = s * b + t * e) (hpw : p * w = q + r - 1)
    (hy : y * (e + f - (1 - d)) = f)
    (h4 : l ≤ w - (1 + w) * y * (1 - h)) :
    s * ((a * (1 + l) - (b + c - (1 - a))) + (1 - h) * y * (b + c - (1 - a)))
      ≤ t * ((e + l * (1 - d) + f * h) - (1 + l) * u) := by
  have key : 0 ≤ p * (w - (1 + w) * y * (1 - h) - l) := mul_nonneg hp0.le (by linarith)
  have hs' : s = 1 - t * u := by linarith
  have e1 : p * (w - (1 + w) * y * (1 - h) - l)
      = t * ((e + l * (1 - d) + f * h) - (1 + l) * u)
        - s * ((a * (1 + l) - (b + c - (1 - a))) + (1 - h) * y * (b + c - (1 - a))) := by
    have e2 : p * (1 + w) = s * (b + c - (1 - a)) + t * (e + f - (1 - d)) := by
      have : p * (1 + w) = p + (q + r - 1) := by linear_combination hpw
      rw [this, hq, hr, hp]; ring
    have : p * (w - (1 + w) * y * (1 - h) - l)
        = (q + r - 1) - (p * (1 + w)) * y * (1 - h) - p * l := by linear_combination hpw
    rw [this, e2, hq, hr, hp, hs']
    linear_combination (-(t * (1 - h))) * hy
  linarith

/-- A148 (20) determinant estimate: `G0 Δ = Δ² (M0-μ)² + L det G`, hence `G0 ≥ Δ (M0-μ)²`
for `Δ, det G > 0`.  `R0` is formula (17), `X = 1 - i`, `g = l - i`. -/
theorem gram_identity {l i j k Y E B Δ μ R0 z G0 det : ℝ}
    (hΔ : Δ = (l - i) * (1 - i) - i ^ 2) (hμ : μ * Δ = j + l * k)
    (hR0 : R0 = E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
    (hz : z = E + l * B + (j - k)) (hG0 : G0 = (1 + l) * R0 - z ^ 2)
    (hdet : det = (l - i) * ((1 - i) * Y - k ^ 2) - i ^ 2 * Y - 2 * i * j * k - j ^ 2 * (1 - i)) :
    G0 * Δ = Δ ^ 2 * ((E - B) - μ) ^ 2 + (1 + l) * det := by
  subst hG0 hR0 hz hdet
  have hμ' : μ * Δ = j + l * k := hμ
  have : Δ ^ 2 * ((E - B) - μ) ^ 2 = (Δ * (E - B) - (j + l * k)) ^ 2 := by
    have : Δ * ((E - B) - μ) = Δ * (E - B) - (j + l * k) := by linear_combination -hμ'
    rw [← this]; ring
  rw [this]; subst hΔ
  ring

theorem eq25 {M0 D δ L : ℝ} (hL : 1 ≤ L) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hM : M0 = D - 1 + L * δ)
    (hD : 0 ≤ D) : M0 + 1 ≤ L * (D + 1) := by
  subst hM; nlinarith [mul_nonneg (sub_nonneg.2 hL) hD, mul_nonneg (sub_nonneg.2 hδ1) (by linarith : (0:ℝ) ≤ L)]

/-- A148 (24). -/
theorem ineq24 {l E B M0 δ D A1 B1 : ℝ} (hl : 0 < l) (hB : 0 < B) (hB1 : B ≤ 1)
    (hδ : δ = 1 - B) (hM0 : M0 = E - B) (hD : D = E - l * δ) (hMl : l < M0)
    (hA1 : A1 = M0 * (D + 1) / (M0 + 1)) (hB1' : B1 = E * (E + l * B) / M0) :
    (1 + l) * ((1 + l) * E - l * δ * M0) < (l ^ 2 + 2 * l) * A1 + B1 := by
  have hM0p : 0 < M0 := by linarith
  have hE : M0 ≤ E := by linarith
  have hδ0 : 0 ≤ δ := by linarith
  have hW : 0 < M0 + 1 := by linarith
  have key : (l ^ 2 + 2 * l) * A1 + B1 - (1 + l) * ((1 + l) * E - l * δ * M0)
      = l * δ * M0 * ((1 + l) - l * (l + 2) / (M0 + 1))
        + B * ((1 + l) * E / M0 - l * (l + 2) / (M0 + 1)) := by
    rw [hA1, hB1']; subst hδ hD hM0
    field_simp
    ring
  have c1 : l * (l + 2) / (M0 + 1) < 1 + l := by
    rw [div_lt_iff₀ hW]; nlinarith
  have c2 : l * (l + 2) / (M0 + 1) < (1 + l) * E / M0 := by
    have : l * (l + 2) / (M0 + 1) < 1 + l := c1
    have h3 : 1 + l ≤ (1 + l) * E / M0 := by
      rw [le_div_iff₀ hM0p]; nlinarith
    linarith
  have t1 : 0 ≤ l * δ * M0 * ((1 + l) - l * (l + 2) / (M0 + 1)) :=
    mul_nonneg (by positivity) (by linarith)
  have t2 : 0 < B * ((1 + l) * E / M0 - l * (l + 2) / (M0 + 1)) :=
    mul_pos hB (by linarith)
  linarith


/-! ## Elimination (A150 interface): derive the scaled premises -/

/-- A150 1c: `k ≤ μ`, `Q > 0`, `T0 ≥ Q y C4`, `T0 > 0` (T4 is redundant). -/
theorem Q_pos_T0 {a b c d e f l j k μ Δ y : ℝ}
    (ha1 : a < 1) (hc : 0 < c) (hl : 0 < l) (hΔ : 0 < Δ) (hΔl : Δ ≤ l)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (hμ : μ * Δ = j + l * k)
    (hC5 : 0 < e + f - (1 - d)) (hy : y * (e + f - (1 - d)) = f) (hy0 : 0 < y)
    (hcap4 : μ * c ≤ b - (1 - a)) (hf2 : f * (b - (1 - a)) < c * (e - (1 - d)))
    (hTR : (1 + l) * b ≤ (l - (l + (j - k)) * y) * (b + c - (1 - a))) :
    k ≤ μ ∧ 0 < l + (j - k) ∧
      (l + (j - k)) * y * (b + c - (1 - a)) ≤ l * (c - (1 - a)) - b ∧
      0 < l * (c - (1 - a)) - b := by
  have hkμ : k ≤ μ := by
    by_contra hh; push Not at hh
    nlinarith [mul_lt_mul_of_pos_right hh hΔ, mul_le_mul_of_nonneg_left hΔl hk]
  have hμ0 : 0 ≤ μ := le_trans hk hkμ
  have hC4 : 0 < b + c - (1 - a) := by nlinarith [mul_nonneg hμ0 hc.le]
  have hyC : y * (b + c - (1 - a)) < c := by
    have e1 : (e + f - (1 - d)) * (y * (b + c - (1 - a))) = f * (b + c - (1 - a)) := by
      linear_combination (b + c - (1 - a)) * hy
    have : (e + f - (1 - d)) * (y * (b + c - (1 - a))) < (e + f - (1 - d)) * c := by
      rw [e1]; nlinarith
    exact lt_of_mul_lt_mul_left this hC5.le
  have hT : (l + (j - k)) * y * (b + c - (1 - a)) ≤ l * (c - (1 - a)) - b := by nlinarith [hTR]
  have hQ : 0 < l + (j - k) := by
    by_contra hQ; push Not at hQ
    have hkc : k * c ≤ μ * c := mul_le_mul_of_nonneg_right hkμ hc.le
    have h1 : l * (c - (1 - a)) - b ≤ (l + (j - k)) * c - (1 + l) * (1 - a) := by
      nlinarith [mul_nonneg hj hc.le]
    have h2 : (l + (j - k)) * c ≤ (l + (j - k)) * (y * (b + c - (1 - a))) := by
      nlinarith [mul_nonneg (neg_nonneg.2 hQ) (sub_nonneg.2 hyC.le)]
    nlinarith
  refine ⟨hkμ, hQ, hT, ?_⟩
  have : 0 < (l + (j - k)) * y * (b + c - (1 - a)) := by positivity
  linarith

/-- A150 1d (K8 version): `f ≤ u`. -/
theorem u_ge_f_K8 {a c d f s t u p r : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hca : 1 - a < c) (hfb : 1 - d ≤ f)
    (hu : 1 - s = t * u) (hp : p = 1 - s * (1 - a) - t * (1 - d)) (hr : r = s * c + t * f)
    (hr1 : r ≤ 1) (hK8 : p * (1 - c) ≤ a * (1 - r)) : f ≤ u := by
  by_contra hlt; push Not at hlt
  have hs' : s = 1 - t * u := by linarith
  have e1 : a * (1 - r) - p * (1 - c)
      = t * ((c - (1 - a)) * (u - f) + ((1 - d) - f) * (1 - c)) := by
    subst hp hr; rw [hs']; ring
  have e3 : 1 - r = s * (1 - c) + t * (u - f) := by rw [hr, hs']; ring
  have hc1 : 0 < 1 - c := by
    by_contra hh; push Not at hh
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le hh, mul_pos ht (sub_pos.2 hlt)]
  nlinarith [mul_pos ht (mul_pos (sub_pos.2 hca) (sub_pos.2 hlt)),
    mul_nonneg ht.le (mul_nonneg (sub_nonneg.2 hfb) hc1.le)]

/-- A150 1d: the two forms of the (T8p) left side. -/
theorem t8p_id {a b c d e f l p q r s t u w : ℝ} (hu : 1 - s = t * u)
    (hp : p = 1 - s * (1 - a) - t * (1 - d)) (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (hpw : p * w = q + r - 1) :
    (q - p * l) * (1 - c) + (a * l - b) * (1 - r)
        = (1 - r) * (a * l - b - (c - 1)) - p * (w - l) * (c - 1) ∧
    (q - p * l) * (1 - c) + (a * l - b) * (1 - r)
        = t * ((u - f) * ((a * l - b) + l * (c - 1)) - (e + l * (1 - d) - l * f) * (c - 1)) := by
  constructor
  · linear_combination (c - 1) * hpw
  · have hs' : s = 1 - t * u := by linarith
    subst hp hq hr; rw [hs']; ring

/-- A150 1d: `A0 ≥ 0`. -/
theorem A0_nonneg {a b c l p r w : ℝ} (hl : 0 < l) (hp : 0 < p) (hr1 : r ≤ 1) (hwl : l < w)
    (hT0 : 0 ≤ (a * l - b) + l * (c - 1))
    (h8 : 0 ≤ (1 - r) * (a * l - b - (c - 1)) - p * (w - l) * (c - 1)) :
    0 ≤ a * l - b - (c - 1) := by
  by_contra hneg; push Not at hneg
  have hC0 : 0 < c - 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hr1) (neg_nonneg.2 hneg.le),
    mul_pos (mul_pos hp (sub_pos.2 hwl)) hC0]

/-- `S > 0` and `n > L u`. -/
theorem n_gt_Lu {s t n L u S A0 J y C4 : ℝ} (hs : 0 < s) (ht : 0 < t) (hA0 : 0 ≤ A0)
    (hJ : 0 < J) (hy : 0 < y) (hC4 : 0 < C4) (hS : S = A0 + J * y * C4)
    (h : s * S ≤ t * (n - L * u)) : 0 < S ∧ L * u < n := by
  have hS0 : 0 < S := by rw [hS]; have : 0 < J * y * C4 := by positivity
                         linarith
  refine ⟨hS0, ?_⟩
  have : 0 < t * (n - L * u) := lt_of_lt_of_le (mul_pos hs hS0) h
  have := pos_of_mul_pos_right this ht.le
  linarith

/-- `R < n`, `n < L`. -/
theorem R_n_L {s t R n L : ℝ} (h1 : 1 < s + t)
    (hR : (s + t) * R ≤ n) (hcs : n ^ 2 < L * R) (hL : 0 < L) : R < n ∧ n < L := by
  have hR0 : 0 < R := by
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg hL.le (neg_nonneg.2 hh), sq_nonneg n]
  have hRn : R < n := by nlinarith
  refine ⟨hRn, ?_⟩
  by_contra hh; push Not at hh
  nlinarith [mul_le_mul_of_nonneg_right hh (by linarith : (0:ℝ) ≤ n), mul_lt_mul_of_pos_left hRn hL]

/-- A148 (12) cleared. -/
theorem S12 {n Q f u L J T0 C0 A0 S y C4 : ℝ} (hL : 0 ≤ L) (hJ : 0 ≤ J) (hLQJ : L = Q + J)
    (hA : A0 = T0 - L * C0) (hS : S = A0 + J * y * C4)
    (hnf : 0 < n - Q * f) (hnum : 0 < n + J * f - L * u)
    (h9 : (n - Q * f) * C0 ≤ (u - f) * T0) (hT : Q * y * C4 ≤ T0) (hyC : 0 ≤ y * C4) :
    L * y * C4 * (n - Q * u) ≤ (n - Q * f) * S := by
  have s1 := mul_le_mul_of_nonneg_left h9 hL
  have s2 := mul_le_mul_of_nonneg_right hT hnum.le
  have s3 : 0 ≤ J * y * C4 * (n - Q * f) := by
    have := mul_nonneg hyC hJ
    nlinarith [mul_nonneg this hnf.le]
  subst hA hS hLQJ
  nlinarith



/-- A148 (13): `S ≥ L (1 - c + y C4)`. -/
theorem S13 {Q J L T0 C0 A0 S y C4 c : ℝ} (hLQJ : L = Q + J) (hC0 : C0 = c - 1)
    (hA : A0 = T0 - L * C0) (hS : S = A0 + J * y * C4) (hT : Q * y * C4 ≤ T0) :
    L * (1 - c + y * C4) ≤ S := by
  subst hA hS hLQJ hC0
  nlinarith

/-- `y (1+μ) < 1` (A148 (14), `m' > 0`). -/
theorem theta_pos {L S s t n u y C4 c μ : ℝ} (hL : 0 < L) (hs : 0 < s) (ht : 0 < t)
    (ht1 : t < 1) (hn0 : 0 < n) (hnL : n < L) (hsu : 1 - s = t * u)
    (h10 : s * S ≤ t * (n - L * u)) (h13 : L * (1 - c + y * C4) ≤ S)
    (hcμ : c * (1 + μ) ≤ C4) (hμ : 0 ≤ μ) (hC4 : 0 < C4) (_hy : 0 < y) : y * (1 + μ) < 1 := by
  by_contra hh; push Not at hh
  have h1 : c ≤ y * C4 := by
    have : (1 + μ) * c ≤ (1 + μ) * (y * C4) := by nlinarith [mul_le_mul_of_nonneg_right hh hC4.le]
    exact le_of_mul_le_mul_left this (by linarith)
  have hSL : L ≤ S := by nlinarith
  have h2 : s * L ≤ s * S := mul_le_mul_of_nonneg_left hSL hs.le
  have h3 : t * n < L := by nlinarith [mul_lt_mul_of_pos_right ht1 hn0]
  nlinarith

/-- A148 (16) cleared, from (10), (12), (13) and `t e < 1`. -/
theorem elim16 {s t n u Q f L S y C4 C5 μ θ e : ℝ}
    (hL : 0 < L) (hs : 0 < s) (ht : 0 < t) (hsu : 1 - s = t * u) (hte : t * e < 1)
    (hy0 : 0 < y) (hyC : y * C5 = f) (hC5 : 0 < C5) (hμ : 0 ≤ μ) (hθ : 0 < θ)
    (hθd : θ = 1 - y * (1 + μ)) (hnf : 0 < n - Q * f) (hnu : 0 < n - Q * u) (hf : 0 < f)
    (h10 : s * S ≤ t * (n - L * u)) (h12 : L * y * C4 * (n - Q * u) ≤ (n - Q * f) * S)
    (h13 : L * ((1 + μ) - θ * C4) ≤ (1 + μ) * S) :
    s * (L * f * (n - Q * u) * (1 + μ))
        ≤ t * (n - L * u) * ((C5 - f * (1 + μ)) * (n - Q * f) + (1 + μ) * f * (n - Q * u)) ∧
    (1 + μ) * f * (n - Q * u) * (L * e - n) < (C5 - f * (1 + μ)) * (n - Q * f) * (n - L * u) := by
  have hmq : C5 - f * (1 + μ) = C5 * θ := by rw [hθd, ← hyC]; ring
  have hmq0 : 0 < C5 - f * (1 + μ) := by rw [hmq]; positivity
  have a1 := mul_le_mul_of_nonneg_left h12 hθ.le
  have a2 := mul_le_mul_of_nonneg_left h13 (mul_nonneg hy0.le hnu.le)
  have sum : L * y * (n - Q * u) * (1 + μ) ≤ S * (θ * (n - Q * f) + (1 + μ) * y * (n - Q * u)) := by
    nlinarith
  have sum2 : L * f * (n - Q * u) * (1 + μ)
      ≤ S * ((C5 - f * (1 + μ)) * (n - Q * f) + (1 + μ) * f * (n - Q * u)) := by
    have := mul_le_mul_of_nonneg_left sum hC5.le
    rw [hmq]; subst hyC; linarith
  set Bk := (C5 - f * (1 + μ)) * (n - Q * f) + (1 + μ) * f * (n - Q * u) with hBk
  have hBk0 : 0 < Bk := by
    have := mul_pos hmq0 hnf; have := mul_pos (mul_pos (by linarith : (0:ℝ) < 1 + μ) hf) hnu
    linarith
  have b1 : s * (L * f * (n - Q * u) * (1 + μ)) ≤ t * (n - L * u) * Bk := by
    have := mul_le_mul_of_nonneg_left sum2 hs.le
    have h2 := mul_le_mul_of_nonneg_right h10 hBk0.le
    nlinarith
  have hpos : 0 < L * f * (n - Q * u) * (1 + μ) := by
    have : 0 < 1 + μ := by linarith
    positivity
  have hs2 : t * (e - u) < s := by nlinarith
  have b2 : t * ((e - u) * (L * f * (n - Q * u) * (1 + μ))) < t * ((n - L * u) * Bk) := by
    have h1 := mul_lt_mul_of_pos_right hs2 hpos
    have h2 : t * (e - u) * (L * f * (n - Q * u) * (1 + μ)) < t * (n - L * u) * Bk :=
      lt_of_lt_of_le h1 b1
    calc t * ((e - u) * (L * f * (n - Q * u) * (1 + μ)))
        = t * (e - u) * (L * f * (n - Q * u) * (1 + μ)) := by ring
      _ < t * (n - L * u) * Bk := h2
      _ = t * ((n - L * u) * Bk) := by ring
  have b3 := lt_of_mul_lt_mul_left b2 ht.le
  refine ⟨b1, ?_⟩
  rw [hBk] at b3
  linarith

/-- Scaled (21): from the scaled (16) get `D - J > l (1+μ)`. -/
theorem scaled_21 {M0 μ D V z Q J L l h v : ℝ} (hzD : z = D + Q) (hL : L = Q + J)
    (hV : V = z - L * v) (hv : 1 ≤ v) (hJ : 0 < J) (hQ : 0 < Q) (hzQ : 0 < z - Q * v)
    (hM : μ < M0) (hμ : 0 ≤ μ) (hhl : h ≤ l * μ)
    (h16 : (1 + μ) * (z - Q * v) * (l * M0 - h) < (M0 - μ) * D * V) :
    l * (1 + μ) < D - J := by
  have hz0 : 0 < z := by nlinarith
  have key : D * V ≤ (D - J) * (z - Q * v) := by
    have : (D - J) * (z - Q * v) - D * V = J * z * (v - 1) := by
      subst hV hL; rw [hzD]; ring
    nlinarith [mul_nonneg (mul_nonneg hJ.le hz0.le) (sub_nonneg.2 hv)]
  have hM0 : 0 < M0 - μ := by linarith
  have h2 : (1 + μ) * (z - Q * v) * (l * M0 - h) < (M0 - μ) * ((D - J) * (z - Q * v)) := by
    nlinarith [mul_le_mul_of_nonneg_left key hM0.le]
  have h3 : (1 + μ) * (l * M0 - h) < (M0 - μ) * (D - J) := by
    have : (z - Q * v) * ((1 + μ) * (l * M0 - h)) < (z - Q * v) * ((M0 - μ) * (D - J)) := by
      nlinarith
    exact lt_of_mul_lt_mul_left this hzQ.le
  have h4 : (1 + μ) * (l * (M0 - μ)) ≤ (1 + μ) * (l * M0 - h) := by nlinarith
  have : (M0 - μ) * (l * (1 + μ)) < (M0 - μ) * (D - J) := by nlinarith
  exact lt_of_mul_lt_mul_left this hM0.le


/-- Scaling of (16). -/
theorem scale16 {e β u f E B v l h μ : ℝ} (hf : 0 < f) (hE : e = f * E) (hB : β = f * B)
    (hv : u = f * v)
    (hh16 : (1 + μ) * f * ((e + l * β + f * h) - (l + h) * u) * ((1 + l) * e - (e + l * β + f * h))
      < ((e + f - β) - f * (1 + μ)) * ((e + l * β + f * h) - (l + h) * f)
          * ((e + l * β + f * h) - (1 + l) * u)) :
    (1 + μ) * ((E + l * B + h) - (l + h) * v) * (l * (E - B) - h)
      < ((E - B) - μ) * (E - l * (1 - B)) * ((E + l * B + h) - (1 + l) * v) := by
  subst hE hB hv
  have : f ^ 3 * ((1 + μ) * ((E + l * B + h) - (l + h) * v) * (l * (E - B) - h))
      < f ^ 3 * (((E - B) - μ) * (E - l * (1 - B)) * ((E + l * B + h) - (1 + l) * v)) := by
    convert hh16 using 1 <;> ring
  exact lt_of_mul_lt_mul_left this (by positivity)

/-- Gram bridge: `n² < L R` and `G0 > 0` (A150 3a). -/
theorem gram_pos_el {l i j k Y e β f E B R Δ μ det : ℝ} (hf : 0 < f) (hE : e = f * E) (hB : β = f * B)
    (hΔ : Δ = (l - i) * (1 - i) - i ^ 2) (hΔ0 : 0 < Δ) (hμ : μ * Δ = j + l * k)
    (hdet : det = (l - i) * ((1 - i) * Y - k ^ 2) - i ^ 2 * Y - 2 * i * j * k - j ^ 2 * (1 - i))
    (hdet0 : 0 < det) (hl : 0 < l)
    (hR : R = β ^ 2 * (l - i) + e ^ 2 * (1 - i) + f ^ 2 * Y + 2 * β * e * i + 2 * β * f * j
      - 2 * e * f * k) :
    0 < (1 + l) * (E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
        - (E + l * B + (j - k)) ^ 2 ∧
    (e + l * β + f * (j - k)) ^ 2 < (1 + l) * R := by
  have hg := gram_identity (l := l) (i := i) (j := j) (k := k) (Y := Y) (E := E) (B := B)
    (Δ := Δ) (μ := μ) (R0 := E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
    (z := E + l * B + (j - k))
    (G0 := (1 + l) * (E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
        - (E + l * B + (j - k)) ^ 2) (det := det) hΔ hμ rfl rfl rfl hdet
  have hpos : 0 < (1 + l) * (E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
        - (E + l * B + (j - k)) ^ 2 := by
    by_contra hh; push Not at hh
    have h1 := mul_nonpos_of_nonpos_of_nonneg hh hΔ0.le
    nlinarith [mul_pos (by linarith : (0:ℝ) < 1 + l) hdet0,
      mul_nonneg (sq_nonneg Δ) (sq_nonneg (E - B - μ))]
  refine ⟨hpos, ?_⟩
  subst hE hB hR
  have := mul_pos (pow_pos hf 2) hpos
  nlinarith [this]


/-- Scaling of (15c): `L P1 ≤ t f W`. -/
theorem scale15 {e β u f E B v l h μ s t : ℝ} (hf : 0 < f) (hE : e = f * E) (hB : β = f * B)
    (hv : u = f * v) (hs : s = 1 - t * u)
    (hh : s * ((1 + l) * f * (((e + l * β + f * h)) - (l + h) * u) * (1 + μ))
      ≤ t * ((e + l * β + f * h) - (1 + l) * u) *
        (((e + f - β) - f * (1 + μ)) * ((e + l * β + f * h) - (l + h) * f)
          + (1 + μ) * f * ((e + l * β + f * h) - (l + h) * u))) :
    (1 + l) * (((E + l * B + h) - (l + h) * v) * (1 + μ))
      ≤ t * f * ((((E + l * B + h) - (1 + l) * v) * (((E - B) - μ) * (E - l * (1 - B))))
        + (((E + l * B + h) - (l + h) * v) * (1 + μ)) * (E + l * B + h)) := by
  subst hE hB hv hs
  have : f ^ 2 * ((1 + l) * (((E + l * B + h) - (l + h) * v) * (1 + μ)))
      ≤ f ^ 2 * (t * f * ((((E + l * B + h) - (1 + l) * v) * (((E - B) - μ) * (E - l * (1 - B))))
        + (((E + l * B + h) - (l + h) * v) * (1 + μ)) * (E + l * B + h))) := by
    linarith [hh]
  exact le_of_mul_le_mul_left this (by positivity)

set_option maxHeartbeats 1000000 in
/-- The one-variable bound h19 from the two scaled rows. -/
theorem h19_core {f t v z R0 G0 L Q J D M0 μ V P1 W c0 : ℝ} (hf : 0 < f) (hτ : 0 ≤ 1 - f * v)
    (hL : L = Q + J) (hV : V = z - L * v) (hP1 : P1 = (z - Q * v) * (1 + μ))
    (hW : W = V * ((M0 - μ) * D) + P1 * z) (hG0 : G0 = L * R0 - z ^ 2)
    (hii : L * P1 ≤ t * f * W) (hi : (1 + t * (1 - f * v)) * f * R0 ≤ z)
    (hR0 : 0 < R0) (hW0 : 0 < W) (hV0 : 0 < V) (hP10 : 0 < P1) (hM : 0 < M0 - μ) (hD : 0 ≤ D)
    (hμ : 0 ≤ μ) (hc : 1 ≤ c0 * f) (hLp : 0 < L) :
    (c0 * G0 + R0 * V) * (J * z + Q * V)
      ≤ L * (c0 * z - R0) * ((M0 - μ) / (1 + μ)) * D * V := by
  have hc0 : 0 ≤ c0 := by
    by_contra hh; push Not at hh; nlinarith [mul_neg_of_neg_of_pos hh hf]
  have a1 := mul_le_mul_of_nonneg_right hi (mul_nonneg hf.le hW0.le)
  have a2 := mul_le_mul_of_nonneg_right hii hτ
  have a3 := mul_le_mul_of_nonneg_left a2 (mul_nonneg hf.le hR0.le)
  have s1 : f * (R0 * (f * W + L * P1 * (1 - f * v))) ≤ f * (z * W) := by nlinarith
  have s1' := le_of_mul_le_mul_left s1 hf
  have idn : P1 * (G0 + f * V * R0) - (M0 - μ) * D * V * (z - f * R0)
      = R0 * (f * W + L * P1 * (1 - f * v)) - z * W := by
    subst hG0 hW hV; ring
  have E2 : P1 * (G0 + f * V * R0) ≤ (M0 - μ) * D * V * (z - f * R0) := by linarith
  have hcf : 0 ≤ c0 * f - 1 := by linarith
  have e2c := mul_le_mul_of_nonneg_left E2 hc0
  have p1 := mul_nonneg (mul_nonneg hP10.le (mul_nonneg hV0.le hR0.le)) hcf
  have p2 := mul_nonneg (mul_nonneg (mul_nonneg hM.le hD) hV0.le) (mul_nonneg hR0.le hcf)
  have E3 : P1 * (c0 * G0 + V * R0) ≤ (M0 - μ) * D * V * (c0 * z - R0) := by nlinarith
  have hM1 : (1 + μ) * ((M0 - μ) / (1 + μ)) = M0 - μ := by field_simp
  have hμ1 : 0 < 1 + μ := by linarith
  have e4 : (1 + μ) * (L * (c0 * z - R0) * ((M0 - μ) / (1 + μ)) * D * V)
      = L * (c0 * z - R0) * (M0 - μ) * D * V := by
    linear_combination (L * (c0 * z - R0) * D * V) * hM1
  have e5 : (1 + μ) * ((c0 * G0 + R0 * V) * (J * z + Q * V))
      = L * (P1 * (c0 * G0 + V * R0)) := by
    have : J * z + Q * V = L * (z - Q * v) := by subst hV hL; ring
    rw [this, hP1]; ring
  have : (1 + μ) * ((c0 * G0 + R0 * V) * (J * z + Q * V))
      ≤ (1 + μ) * (L * (c0 * z - R0) * ((M0 - μ) / (1 + μ)) * D * V) := by
    rw [e4, e5]; linarith [mul_le_mul_of_nonneg_left E3 hLp.le]
  exact le_of_mul_le_mul_left this hμ1

set_option maxHeartbeats 4000000 in
/-- The elimination (A146 1c / A148 1b-1c / A150 1c-1d): from the leaf's scalar rows to the
scaled premises of the cores.  `X = 1 - i`, `g = l - i`; `E = e/f`, `B = (1-d)/f`, `v = u/f`
are given by `hE hB hv`. -/
theorem scaled_premises {l i j k Y a b c d e f p q r s t w u y μ Δ det E B v R c0 : ℝ}
    (hl : 0 < l) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hj1 : j < 1)
    (hΔ : Δ = (l - i) * (1 - i) - i ^ 2) (hΔ0 : 0 < Δ) (hμ : μ * Δ = j + l * k)
    (hdet : det = (l - i) * ((1 - i) * Y - k ^ 2) - i ^ 2 * Y - 2 * i * j * k - j ^ 2 * (1 - i))
    (hdet0 : 0 < det)
    (ha1 : a < 1) (hb : 0 < b) (hc : 0 < c) (hd1 : d < 1) (hp0 : 0 < p)
    (hca : 1 - a < c) (hed : 1 - d < e) (hfd : 1 - d ≤ f) (hq1 : q ≤ 1) (hr1 : r ≤ 1)
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hst : 1 < s + t)
    (hp : p = 1 - s * (1 - a) - t * (1 - d)) (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (hu : 1 - s = t * u) (hw0 : 0 < w) (hpw : p * w = q + r - 1)
    (hy : y * (e + f - (1 - d)) = f)
    (hcap4 : c * (j + l * k) ≤ (b - (1 - a)) * Δ)
    (hA20 : (e + f - (1 - d)) * l ≤ (e + f - (1 - d)) * w - (1 + w) * f * (1 - (j - k)))
    (hK8 : p * (1 - c) ≤ a * (1 - r))
    (hT8p : 0 ≤ (q - p * l) * (1 - c) + (a * l - b) * (1 - r))
    (hf2 : f * (b - (1 - a)) < c * (e - (1 - d)))
    (hTR : (1 + l) * b ≤ (l - (l + (j - k)) * y) * (b + c - (1 - a)))
    (hR : R = (1 - d) ^ 2 * (l - i) + e ^ 2 * (1 - i) + f ^ 2 * Y + 2 * (1 - d) * e * i
      + 2 * (1 - d) * f * j - 2 * e * f * k)
    (hPN : (s + t) * R ≤ e + l * (1 - d) + f * (j - k))
    (hE : e = f * E) (hB : 1 - d = f * B) (hv : u = f * v) (hc0f : 1 ≤ c0 * f) :
    0 < B ∧ B ≤ 1 ∧ μ < E - B ∧ 1 ≤ v ∧ 0 < (E + l * B + (j - k)) - (1 + l) * v ∧
    0 < 1 - (j - k) ∧ 1 - (j - k) < E - l * (1 - B) ∧
    0 < (E + l * B + (j - k)) - (l + (j - k)) * v ∧
    0 < (1 + l) * (E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)
        - (E + l * B + (j - k)) ^ 2 ∧
    0 < l + (j - k) ∧ k ≤ μ ∧ l * (1 + μ) < (E - l * (1 - B)) - (1 - (j - k)) ∧
    (c0 * ((1 + l) * (E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y) - (E + l * B + (j - k)) ^ 2) + (E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y) * ((E + l * B + (j - k)) - (1 + l) * v)) * ((1 - (j - k)) * (E + l * B + (j - k)) + (l + (j - k)) * ((E + l * B + (j - k)) - (1 + l) * v)) ≤ (1 + l) * (c0 * (E + l * B + (j - k)) - (E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)) * (((E - B) - μ) / (1 + μ)) * (E - l * (1 - B)) * ((E + l * B + (j - k)) - (1 + l) * v) := by
  have hf0 : 0 < f := by linarith
  have hC5 : 0 < e + f - (1 - d) := by linarith
  have hy0 : 0 < y := by
    by_contra hh; push Not at hh
    have := mul_nonpos_of_nonpos_of_nonneg hh hC5.le
    linarith
  have hΔl : Δ ≤ l := by rw [hΔ]; linarith [mul_nonneg hl.le hi]
  have hcap4' : μ * c ≤ b - (1 - a) := by
    by_contra hh; push Not at hh
    have e : μ * c * Δ = c * (j + l * k) := by linear_combination c * hμ
    linarith [mul_lt_mul_of_pos_right hh hΔ0]
  obtain ⟨hkμ, hQ, hT, hT0⟩ := Q_pos_T0 ha1 hc hl hΔ0 hΔl hj hk hμ hC5 hy hy0 hcap4' hf2 hTR
  have hμ0 : 0 ≤ μ := le_trans hk hkμ
  have hC4 : 0 < b + c - (1 - a) := by nlinarith [mul_nonneg hμ0 hc.le]
  have hJ : 0 < 1 - (j - k) := by linarith
  have hfu : f ≤ u := u_ge_f_K8 hs ht hca hfd hu hp hr hr1 hK8
  have hu0 : 0 < u := lt_of_lt_of_le hf0 hfu
  obtain ⟨t8a, t8b⟩ := t8p_id (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) (l := l)
    (p := p) (q := q) (r := r) (s := s) (t := t) (u := u) (w := w) hu hp hq hr hpw
  have hwl : l < w := by
    have h1 : 0 < (1 + w) * f * (1 - (j - k)) := by positivity
    have : (e + f - (1 - d)) * l < (e + f - (1 - d)) * w := by linarith
    exact lt_of_mul_lt_mul_left this hC5.le
  have hA0 : 0 ≤ a * l - b - (c - 1) :=
    A0_nonneg hl hp0 hr1 hwl (by linarith) (by rw [← t8a]; exact hT8p)
  have h4 : l ≤ w - (1 + w) * y * (1 - (j - k)) := by
    have e1 : (e + f - (1 - d)) * ((1 + w) * y * (1 - (j - k))) = (1 + w) * f * (1 - (j - k)) := by
      linear_combination ((1 + w) * (1 - (j - k))) * hy
    by_contra hh; push Not at hh
    linarith [mul_neg_of_pos_of_neg hC5 (sub_neg.2 hh)]
  have hts := t_n_Lu hp0 hu hp hr hq hpw hy h4
  obtain ⟨S, hSdef⟩ : ∃ S, S = (a * l - b - (c - 1)) + (1 - (j - k)) * y * (b + c - (1 - a)) :=
    ⟨_, rfl⟩
  have h10 : s * S ≤ t * ((e + l * (1 - d) + f * (j - k)) - (1 + l) * u) := by
    rw [hSdef]; linarith [hts]
  obtain ⟨hS0, hnLu⟩ := n_gt_Lu hs ht hA0 hJ hy0 hC4 hSdef h10
  obtain ⟨hG0, hcs⟩ := gram_pos_el hf0 hE hB hΔ hΔ0 hμ hdet hdet0 hl hR
  obtain ⟨hRn, hnL⟩ := R_n_L hst hPN hcs (by linarith)
  have hn0 : 0 < e + l * (1 - d) + f * (j - k) := by have := mul_pos hl hu0; linarith
  have hnf : 0 < (e + l * (1 - d) + f * (j - k)) - (l + (j - k)) * f := by
    have h1 := mul_le_mul_of_nonneg_left hfu (by linarith : (0:ℝ) ≤ 1 + l)
    have h2 := mul_pos hJ hf0
    linarith
  have hnu : 0 < (e + l * (1 - d) + f * (j - k)) - (l + (j - k)) * u := by
    have := mul_pos hJ hu0
    linarith
  have hnum : 0 < (e + l * (1 - d) + f * (j - k)) + (1 - (j - k)) * f - (1 + l) * u := by
    have := mul_pos hJ hf0
    linarith
  have hX : 0 ≤ (u - f) * ((a * l - b) + l * (c - 1)) - (e + l * (1 - d) - l * f) * (c - 1) := by
    by_contra hh; push Not at hh
    have := mul_neg_of_pos_of_neg ht hh
    linarith
  have h9 : ((e + l * (1 - d) + f * (j - k)) - (l + (j - k)) * f) * (c - 1)
      ≤ (u - f) * ((a * l - b) + l * (c - 1)) := by linarith [hX]
  have hLQJ : (1 + l) = (l + (j - k)) + (1 - (j - k)) := by ring
  have hAd : a * l - b - (c - 1) = ((a * l - b) + l * (c - 1)) - (1 + l) * (c - 1) := by ring
  have hT' : (l + (j - k)) * y * (b + c - (1 - a)) ≤ (a * l - b) + l * (c - 1) := by linarith
  have h12 := S12 (n := e + l * (1 - d) + f * (j - k)) (by linarith) hJ.le hLQJ hAd hSdef hnf hnum
    h9 hT' (by positivity)
  have h13 := S13 (Q := l + (j - k)) (J := 1 - (j - k)) hLQJ rfl hAd hSdef hT'
  have hcμ : c * (1 + μ) ≤ b + c - (1 - a) := by linarith [hcap4']
  have hy1 := theta_pos (L := 1 + l) (by linarith) hs ht ht1 hn0 hnL hu h10 h13 hcμ hμ0 hC4 hy0
  have h13' : (1 + l) * ((1 + μ) - (1 - y * (1 + μ)) * (b + c - (1 - a))) ≤ (1 + μ) * S := by
    linarith [mul_le_mul_of_nonneg_left h13 (by linarith : (0:ℝ) ≤ 1 + μ),
      mul_le_mul_of_nonneg_left hcμ (by linarith : (0:ℝ) ≤ 1 + l)]
  have hte : t * e < 1 := by linarith [mul_pos hs hb]
  obtain ⟨b1, h16⟩ := elim16 (L := 1 + l) (by linarith) hs ht hu hte hy0 hy hC5 hμ0 (by linarith) rfl
    hnf hnu hf0 h10 h12 h13'
  have h16s := scale16 hf0 hE hB hv h16
  have hV : f * ((E + l * B + (j - k)) - (1 + l) * v) =
      (e + l * (1 - d) + f * (j - k)) - (1 + l) * u := by rw [hE, hB, hv]; ring
  have hV' : f * ((E + l * B + (j - k)) - (l + (j - k)) * v) =
      (e + l * (1 - d) + f * (j - k)) - (l + (j - k)) * u := by rw [hE, hB, hv]; ring
  have hD : f * ((E - l * (1 - B)) - (1 - (j - k))) =
      (e + l * (1 - d) + f * (j - k)) - (1 + l) * f := by rw [hE, hB]; ring
  have hMμ : f * ((E - B) - μ) = (e + f - (1 - d)) * (1 - y * (1 + μ)) := by
    have : (e + f - (1 - d)) * (1 - y * (1 + μ)) = (e + f - (1 - d)) - f * (1 + μ) := by
      linear_combination (-(1 + μ)) * hy
    rw [this, hE, hB]; ring
  have hv1 : 1 ≤ v := by
    by_contra hh; push Not at hh; linarith [mul_lt_mul_of_pos_left hh hf0]
  have hVp : 0 < (E + l * B + (j - k)) - (1 + l) * v := by
    have : 0 < f * ((E + l * B + (j - k)) - (1 + l) * v) := by rw [hV]; linarith
    exact pos_of_mul_pos_right this hf0.le
  have hDp : 1 - (j - k) < E - l * (1 - B) := by
    have : 0 < f * ((E - l * (1 - B)) - (1 - (j - k))) := by
      rw [hD]; linarith [mul_le_mul_of_nonneg_left hfu (by linarith : (0:ℝ) ≤ 1 + l)]
    have := pos_of_mul_pos_right this hf0.le
    linarith
  have hzQ : 0 < (E + l * B + (j - k)) - (l + (j - k)) * v := by
    have : 0 < f * ((E + l * B + (j - k)) - (l + (j - k)) * v) := by rw [hV']; exact hnu
    exact pos_of_mul_pos_right this hf0.le
  have hMp : μ < E - B := by
    have : 0 < f * ((E - B) - μ) := by
      rw [hMμ]; exact mul_pos hC5 (by linarith)
    have := pos_of_mul_pos_right this hf0.le
    linarith
  have hlμ : j - k ≤ l * μ := by
    have : Δ * μ ≤ l * μ := mul_le_mul_of_nonneg_right hΔl hμ0
    linarith [mul_nonneg hl.le hk]
  have h21 := scaled_21 (M0 := E - B) (D := E - l * (1 - B)) (Q := l + (j - k))
    (J := 1 - (j - k)) (L := 1 + l) (l := l) (h := j - k) (z := E + l * B + (j - k))
    (V := (E + l * B + (j - k)) - (1 + l) * v) (v := v) (by ring) (by ring) rfl hv1 hJ hQ hzQ hMp
    hμ0 hlμ h16s
  have hB0 : 0 < B := by
    have : 0 < f * B := by rw [← hB]; linarith
    exact pos_of_mul_pos_right this hf0.le
  have hB1 : B ≤ 1 := by
    by_contra hh; push Not at hh; linarith [mul_lt_mul_of_pos_left hh hf0]
  have hs' : s = 1 - t * u := by linarith
  have b1s := scale15 (h := j - k) hf0 hE hB hv hs' b1
  have hu1 : u < 1 := by
    by_contra hh; push Not at hh
    have := mul_le_mul_of_nonneg_left hh ht.le
    linarith
  have hτ : 0 ≤ 1 - f * v := by rw [← hv]; linarith
  have hRf : R = f ^ 2 * (E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y) := by rw [hR, hE, hB]; ring
  have hnz : e + l * (1 - d) + f * (j - k) = f * (E + l * B + (j - k)) := by rw [hE, hB]; ring
  have hi' : (1 + t * (1 - f * v)) * f * (E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y) ≤ (E + l * B + (j - k)) := by
    have e1 : (s + t) * R = f * ((1 + t * (1 - f * v)) * f * (E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)) := by
      rw [hRf, hs', hv]; ring
    have : f * ((1 + t * (1 - f * v)) * f * (E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)) ≤ f * (E + l * B + (j - k)) := by
      rw [← e1, ← hnz]; exact hPN
    exact le_of_mul_le_mul_left this hf0
  have hR0p : 0 < (E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y) := by
    by_contra hh; push Not at hh
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℝ) ≤ 1 + l) hh
    linarith [sq_nonneg (E + l * B + (j - k)), hG0]
  have hz0 : 0 < (E + l * B + (j - k)) := by
    have := mul_pos hQ (by linarith : (0:ℝ) < v)
    linarith
  have hD0 : 0 < E - l * (1 - B) := by linarith
  have hP1 : 0 < ((E + l * B + (j - k)) - (l + (j - k)) * v) * (1 + μ) := mul_pos hzQ (by linarith)
  have hW0 : 0 < ((E + l * B + (j - k)) - (1 + l) * v) * (((E - B) - μ) * (E - l * (1 - B))) + (((E + l * B + (j - k)) - (l + (j - k)) * v) * (1 + μ)) * (E + l * B + (j - k)) := by
    have := mul_pos hVp (mul_pos (sub_pos.2 hMp) hD0)
    have := mul_pos hP1 hz0
    linarith
  have h19 := h19_core (f := f) (t := t) (v := v) (z := (E + l * B + (j - k))) (R0 := (E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y)) (G0 := ((1 + l) * (E ^ 2 + l * B ^ 2 - i * (E - B) ^ 2 + 2 * j * B - 2 * k * E + Y) - (E + l * B + (j - k)) ^ 2))
    (L := 1 + l) (Q := l + (j - k)) (J := 1 - (j - k)) (D := (E - l * (1 - B))) (M0 := (E - B)) (μ := μ)
    (V := ((E + l * B + (j - k)) - (1 + l) * v)) (P1 := ((E + l * B + (j - k)) - (l + (j - k)) * v) * (1 + μ))
    (W := ((E + l * B + (j - k)) - (1 + l) * v) * (((E - B) - μ) * (E - l * (1 - B))) + (((E + l * B + (j - k)) - (l + (j - k)) * v) * (1 + μ)) * (E + l * B + (j - k)))
    (c0 := c0) hf0 hτ (by ring) rfl rfl rfl rfl (by linarith [b1s]) hi' hR0p hW0 hVp hP1
    (sub_pos.2 hMp) hD0.le hμ0 hc0f (by linarith)
  exact ⟨hB0, hB1, hMp, hv1, hVp, hJ, hDp, hzQ, hG0, hQ, hkμ, h21, h19⟩

end Minimality.LeafB.SingleJK
