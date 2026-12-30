module

public import Mathlib.Tactic

/-!
# The tip alternative: elimination of the metric letters

Everything is measured in units of `M`: `l = p / M`, `t = s / M`, `i = u / M`, `j = w / M`, `c = C / M`.
`core` assumes that the target `F` (which is `p f / M`) is not positive and derives inequalities in the six
  letters
`p, a, t, d, H, j` only, where `D = t + d` and `r = D + H`.
-/

@[expose] public section

namespace MinimalityExtra.WrongSign.Tip

/-- If the target is not positive, then the six-letter rows `B, X, PX, P, C` hold and `G ≤ 0`. -/
theorem core {p q r a t d D H σ ν l i j c R k m K Y h A L1 q0 : ℝ}
    (hp : 0 < p) (hr : 0 < r) (ha : 0 < a) (ha1 : a < 1) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hH : 0 ≤ H) (hσ : 0 ≤ σ) (hν : 0 ≤ ν) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (eD : D = t + d) (er : r = D + H) (eH : H = k * σ + r * ν)
    (eR : R = 1 - r) (ek : k = 1 - D) (em : m = k - p) (eK : K = 1 - p + p * a) (eY : Y = k - p * R)
    (eh : h = H + R * t) (eA : A = h + r * j) (eL1 : L1 = p * k * m + p * R * t * m + Y * K * A)
    (hq : 0 < q) (hq0 : q0 ≤ q) (hZ : p + q + r ≤ 1) (alt : a * ν ≤ σ)
    (hl1 : l < 1) (ang : σ * j ≤ i)
    (B0 : r * (1 - l) ≤ a * (k * l - p))
    (QP : q * l ≤ R * (l - p) + p * r * (j - i))
    (PQ : l ≤ R - r * (j - i))
    (RP : p * r * c ≤ (1 - q - r) * (l - p - p * t + p * i) + p * q * (j - t) - p * r * i)
    (aRQ : (1 - t + j) * (k * i + D * j) ≤ d * (c + j))
    (X : (1 - p * (1 - σ)) * (p * i + (l - p) * j) ≤ (p * (1 - σ) - ν) * ((1 - t) * l - p))
    (tip : (1 - p * (1 - σ)) * (a * (c + j) + i - t) ≤ (1 - ν) * (l - p - t + p * a * i + a * (1 - p) * j))
    (cor : (q * ((1 - t) * l - p + (p * i + (l - p) * j)) - (p * i + (l - p) * j)) * (1 - l)
      ≤ p * a * c * ((1 - t) * l - p + (p * i + (l - p) * j)))
    (hF : k * l - p * R + p * r * (j - i) - A - a * p * (A - k * i + H * j + r * c) ≤ 0) :
    (r + a * p) * (k * m) ≤ (r + a * k) * L1 ∧ Y * j ≤ p * R ∧
    (r + a * p) * (p * r * h + r * Y * j) ≤ p * R * a * m ^ 2 ∧
    0 ≤ (D + a * k) * A * (d * K - a * m * j) + d * H * m * (t - a * j) ∧
    (p * R ≤ k * q0 → (k * q0 - p * R) * (k * m - L1) ≤ p * k * (k * K * A - H * m * j)) ∧
    (q0 + H) * (r + a * p - a * p * (r + a * k)) - (r + a * k) * h
      - (r * (r + a * k) + p * a * m * (r + a * R)) * j ≤ 0 := by
  -- signs
  have hD : 0 ≤ D := by linarith
  have hR : 0 < R := by linarith
  have hkR : k = R + H := by linarith
  have hk : 0 < k := by linarith
  have hm : 0 < m := by linarith
  have hp1 : 0 < 1 - p := by linarith
  have hK : 0 < K := by rw [eK]; positivity
  have hY : 0 < Y := by
    have := mul_pos hp hr
    rw [eY, eR]; linarith
  have hak : 0 < r + a * k := by positivity
  have hh : 0 ≤ h := by rw [eh]; positivity
  have hA : 0 ≤ A := by rw [eA]; positivity
  have hσ1 : σ < 1 := by
    have h1 : k * σ < k * 1 := by have := mul_nonneg hr.le hν; linarith
    exact lt_of_mul_lt_mul_left h1 hk.le
  have hlk : p < k * l := by
    have h1 : 0 < a * (k * l - p) := lt_of_lt_of_le (mul_pos hr (by linarith)) B0
    have := (pos_iff_pos_of_mul_pos h1).mp ha
    linarith
  have hl : 0 < l := by
    have : 0 < k * l := by linarith
    exact (pos_iff_pos_of_mul_pos this).mp hk
  have hlp : p < l := by
    have : D * l ≥ 0 := by positivity
    rw [ek] at hlk; linarith
  have hS : 0 < (1 - t) * l - p := by
    have : d * l ≥ 0 := by positivity
    rw [ek, eD] at hlk; linarith
  obtain ⟨y, ey⟩ : ∃ y, y = 1 - p * (1 - σ) := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ z, z = 1 - ν := ⟨_, rfl⟩
  have hy : 0 < y := by
    have := mul_nonneg hp.le hσ
    rw [ey]; linarith
  have hNN : 0 ≤ p * i + (l - p) * j := add_nonneg (by positivity) (mul_nonneg (by linarith) hj)
  have hzy : 0 ≤ z - y := by
    have h1 : 0 ≤ (p * (1 - σ) - ν) * ((1 - t) * l - p) := le_trans (mul_nonneg (by rw [← ey]; exact hy.le)
      hNN) X
    have := nonneg_of_mul_nonneg_left h1 hS
    rw [ey, ez]; linarith
  have hz : 0 < z := by linarith
  -- the incidences
  have i1 : r * z = 1 - k * (1 - σ) := by rw [ez]; linear_combination er + ek + eH
  have i2 : k * y = m + p * (r * z) := by rw [i1, ey, em]; ring
  have i3 : k * y = Y - p * r * ν := by rw [i2, ez, em, eY, eR]; ring
  have i4 : k * K - m = p * (D + a * k) := by rw [eK, em, ek]; ring
  have i5 : h - k * t = H * (1 - t) := by rw [eh, hkR]; ring
  have ht1 : 0 < 1 - t := by linarith
  have hA2 : k * t + r * j ≤ A := by
    have := mul_nonneg hH ht1.le
    rw [eA]; linarith
  have hKA : m * A ≤ k * K * A := by
    have h1 : 0 ≤ p * (D + a * k) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) hA
  -- the scaled tip quantity
  obtain ⟨e, he⟩ : ∃ e, y * e = l - p - t + p * a * i + a * (1 - p) * j :=
    ⟨(l - p - t + p * a * i + a * (1 - p) * j) / y, by field_simp⟩
  have tip' : a * (c + j) ≤ z * e + t - i := by
    have h1 : y * (a * (c + j) + i - t) ≤ y * (z * e) := by
      have : y * (z * e) = z * (l - p - t + p * a * i + a * (1 - p) * j) := by rw [← he]; ring
      rw [this, ey, ez]; exact tip
    have := le_of_mul_le_mul_left h1 hy
    linarith
  have five : y * (e + t - a * j) = l - p - p * (1 - σ) * t + p * a * (i - σ * j) := by
    have : y * (e + t - a * j) = y * e + y * (t - a * j) := by ring
    rw [this, he, ey]; ring
  have six : m * (e + t - a * j) ≤ K * A := by
    have four : k * l - p * R + p * r * (j - i) - A - a * p * (A - k * i + H * j + r * c)
        = m * (e + t - a * j) - K * A + p * r * (z * e + t - i - a * (c + j)) := by
      have h1 : m * e + p * r * z * e = k * (l - p - t + p * a * i + a * (1 - p) * j) := by
        rw [← he]; linear_combination (-e) * i2
      have : m * (e + t - a * j) - K * A + p * r * (z * e + t - i - a * (c + j))
          = (m * e + p * r * z * e) + m * (t - a * j) - K * A + p * r * (t - i - a * (c + j)) := by ring
      rw [this, h1, eK, em, eR]
      have hk' : k = 1 - r + H := by linarith
      have hAe : A = H + (1 - r) * t + r * j := by rw [eA, eh, eR]
      rw [hk']; linear_combination (-p) * hAe
    have := mul_nonneg (mul_nonneg hp.le hr.le) (show 0 ≤ z * e + t - i - a * (c + j) by linarith)
    linarith
  have seven : k * m * l ≤ L1 := by
    have h1 : m * (y * (e + t - a * j)) ≤ y * (K * A) := by
      have := mul_le_mul_of_nonneg_left six hy.le
      linarith
    rw [five] at h1
    have h2 : 0 ≤ m * (p * a * (i - σ * j)) := mul_nonneg hm.le (mul_nonneg (by positivity) (by linarith))
    have h3 := mul_le_mul_of_nonneg_left (show m * (l - p - p * (1 - σ) * t) ≤ y * (K * A) by linarith) hk.le
    have h4 : 0 ≤ p * ν * r * (K * A - m * t) := by
      refine mul_nonneg (by positivity) ?_
      have h5 : m * (k * t) ≤ m * A := mul_le_mul_of_nonneg_left (by have := mul_nonneg hr.le hj; linarith)
        hm.le
      have h6 : k * (m * t) ≤ k * (K * A) := by linarith
      have := le_of_mul_le_mul_left h6 hk
      linarith
    have i6 : k * (1 - σ) = R + r * ν := by linear_combination i1 - r * ez - eR
    have h7 : k * (m * (l - p - p * (1 - σ) * t)) = k * m * l - p * k * m - p * m * t * (R + r * ν) := by
      rw [← i6]; ring
    have h8 : k * (y * (K * A)) = (Y - p * r * ν) * (K * A) := by rw [← i3]; ring
    rw [h7, h8] at h3
    rw [eL1]; linarith
  have eight : r + a * p ≤ (r + a * k) * l := by linarith
  -- the bound for `NN / S`
  have ten : Y * (p * i + (l - p) * j) ≤ p * R * ((1 - t) * l - p) := by
    have h1 : k * (y * ((p * i + (l - p) * j) + ((1 - t) * l - p))) ≤ k * (z * ((1 - t) * l - p)) := by
      refine mul_le_mul_of_nonneg_left ?_ hk.le
      have : y * (p * i + (l - p) * j) ≤ (z - y) * ((1 - t) * l - p) := by
        have : z - y = p * (1 - σ) - ν := by rw [ey, ez]; ring
        rw [this, ey]; exact X
      linarith
    have h2 : k * y - Y * z = ν * m := by rw [i3, ez, eY, em, eR]; ring
    have h3 : 0 ≤ ν * m * ((p * i + (l - p) * j) + ((1 - t) * l - p)) := by positivity
    have h4 : z * (Y * (p * i + (l - p) * j)) ≤ z * (p * R * ((1 - t) * l - p)) := by
      have e1 : p * R = k - Y := by rw [eY]; ring
      rw [← h2] at h3; rw [e1]; linarith
    exact le_of_mul_le_mul_left h4 hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- B
    have h1 := mul_le_mul_of_nonneg_left seven hak.le
    have h2 := mul_le_mul_of_nonneg_right eight (mul_pos hk hm).le
    linarith
  · -- X
    have h1 : 0 ≤ Y * (p * i) := by positivity
    have h2 : 0 ≤ p * R * (t * l) := by positivity
    have h3 : (l - p) * (Y * j) ≤ (l - p) * (p * R) := by linarith
    exact le_of_mul_le_mul_left h3 (by linarith)
  · -- PX
    have h1 := mul_le_mul_of_nonneg_left ten hr.le
    have h2 : 0 ≤ p * Y * (r * i - (r * j + l - R)) := mul_nonneg (by positivity) (by linarith)
    have h3 : l * (r * Y * j + p * r * h + p * R * m) ≤ p * R * m := by
      have e1 : l * (r * Y * j + p * r * h + p * R * m) - p * R * m
          = r * (Y * (p * i + (l - p) * j)) - r * (p * R * ((1 - t) * l - p))
            - p * Y * (r * i - (r * j + l - R)) := by
        rw [eh, em, eY, hkR]
        have : r = 1 - R := by linarith
        rw [this]; ring
      linarith
    have h4 : 0 ≤ r * Y * j + p * r * h + p * R * m := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 hak.le
    have h6 := mul_le_mul_of_nonneg_right eight h4
    have e2 : k = m + p := by linarith
    have e3 : (r + a * k) * (p * R * m) = (r + a * p) * (p * R * m) + p * R * a * m ^ 2 := by rw [e2]; ring
    linarith
  · -- P
    have h1 := mul_le_mul_of_nonneg_left tip' hd
    have h2 := mul_le_mul_of_nonneg_left aRQ ha.le
    have h3 : (r * z) * j ≤ k * i + D * j := by
      have := mul_le_mul_of_nonneg_left ang hk.le
      have e1 : r * z = k * σ + D := by rw [i1, ek]; ring
      rw [e1]; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ a * (1 - t + j) by positivity)
    have h5 := mul_le_mul_of_nonneg_left ang hd
    have h6 : a * (1 - t + j) * ((r * z) * j) ≤ d * (z * e + t - σ * j) := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 hm.le
    have h8 := mul_le_mul_of_nonneg_left six (mul_nonneg hd hz.le)
    have e1 : r * (1 - t + j) = A + d := by rw [eA, eh, eR]; linarith
    have h9 : 0 ≤ z * (A * (d * K - a * m * j)) + d * m * (ν * t - σ * j) := by
      have e2 : m * (a * (1 - t + j) * ((r * z) * j)) = m * a * z * j * (A + d) := by rw [← e1]; ring
      have e3 : ν = 1 - z := by linarith
      rw [e2] at h7; rw [e3]; linarith
    have h10 := mul_nonneg (show 0 ≤ D + a * k by positivity) h9
    have h11 : 0 ≤ d * m * ((σ - a * ν) * (k * t + D * j)) :=
      mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))
    have e4 : z * (H * (t - a * j)) - (D + a * k) * (ν * t - σ * j) = (σ - a * ν) * (k * t + D * j) := by
      have e5 : z * H = (D + a * k) * ν + k * (σ - a * ν) := by rw [ez]; linear_combination eH + ν * er
      have e6 : a * (z * H) = (D + a * k) * σ - D * (σ - a * ν) := by
        rw [ez]; linear_combination a * eH + a * ν * er
      linear_combination t * e5 - j * e6
    have h12 : 0 ≤ z * ((D + a * k) * A * (d * K - a * m * j) + d * H * m * (t - a * j)) := by
      have e7 : z * ((D + a * k) * A * (d * K - a * m * j) + d * H * m * (t - a * j))
          = (D + a * k) * (z * (A * (d * K - a * m * j)) + d * m * (ν * t - σ * j))
            + d * m * ((σ - a * ν) * (k * t + D * j)) := by rw [← e4]; ring
      rw [e7]; exact add_nonneg h10 h11
    exact nonneg_of_mul_nonneg_right h12 hz
  · -- C
    intro side
    obtain ⟨S, eS⟩ : ∃ S, S = (1 - t) * l - p := ⟨_, rfl⟩
    obtain ⟨n, en⟩ : ∃ n, n = p * i + (l - p) * j := ⟨_, rfl⟩
    rw [← eS, ← en] at cor ten
    rw [← eS] at hS
    rw [← en] at hNN
    have h1 : (k * q0 - p * R) * (S + n) ≤ k * (q * (S + n) - n) := by
      have h2 := mul_le_mul_of_nonneg_right hq0 (mul_nonneg hk.le (show 0 ≤ S + n by linarith))
      have h3 : k * n ≤ p * R * (S + n) := by rw [eY] at ten; linarith
      linarith
    have h4 : (S + n) * ((k * q0 - p * R) * (1 - l)) ≤ (S + n) * (k * (p * a * c)) := by
      have h5 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 - l by linarith)
      have h6 := mul_le_mul_of_nonneg_left cor hk.le
      linarith
    have h7 := le_of_mul_le_mul_left h4 (by linarith)
    have h8 : k * m * (a * c) ≤ k * K * A - H * m * j := by
      have h9 := mul_le_mul_of_nonneg_left (show a * c ≤ z * e + t - σ * j - a * j by linarith) (mul_pos hk
        hm).le
      have h10 := mul_le_mul_of_nonneg_left six (mul_nonneg hk.le hz.le)
      have h11 : 0 ≤ ν * (k * K * A - m * (k * t + r * j) + k * m * a * j) := by
        refine mul_nonneg hν ?_
        have := mul_le_mul_of_nonneg_left hA2 hm.le
        have : 0 ≤ k * m * a * j := by positivity
        linarith
      have e1 : k * K * A - H * m * j - k * m * (z * e + t - σ * j - a * j)
          = (k * z * (K * A) - k * z * (m * (e + t - a * j)))
            + ν * (k * K * A - m * (k * t + r * j) + k * m * a * j) := by
        rw [ez]; linear_combination (-(m * j)) * eH
      linarith
    have h12 := mul_le_mul_of_nonneg_left h7 hm.le
    have h13 := mul_le_mul_of_nonneg_left h8 hp.le
    have h14 : (k * q0 - p * R) * (m * (1 - l)) ≤ p * (k * K * A - H * m * j) := by linarith
    have h15 := mul_le_mul_of_nonneg_left h14 hk.le
    have h16 := mul_le_mul_of_nonneg_left seven (show 0 ≤ k * q0 - p * R by linarith)
    linarith
  · -- G
    have hU : 0 ≤ (1 - a) * (R * (l - p) + p * r * (j - i) - q * l) := mul_nonneg (by linarith) (by linarith)
    have h1 := mul_le_mul_of_nonneg_left RP ha.le
    have h2 : (q + H) * (l - a * p) - A - p * a * (q + H) * (j - i) ≤ 0 := by
      have hk' : k = 1 - r + H := by linarith
      rw [hk'] at hF
      rw [eR] at hF hU
      have hAe : a * p * A = a * p * (H + (1 - r) * t + r * j) := by rw [eA, eh, eR]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hak.le
    have g1 : 0 < r + a * p - a * p * (r + a * k) := by
      have h4 : a * p < 1 * 1 := mul_lt_mul'' ha1 (by linarith) ha.le hp.le
      have h5 : a * k ≤ 1 * k := mul_le_mul_of_nonneg_right ha1.le hk.le
      have h6 := mul_le_mul_of_nonneg_left (show r + a * k ≤ 1 + H by linarith) (mul_pos ha hp).le
      have h7 : a * p * H ≤ 1 * 1 * H := mul_le_mul_of_nonneg_right h4.le hH
      have h8 : 0 < r * (1 * 1 - a * p) := mul_pos hr (by linarith)
      have h9 : a * p * H ≤ a * p * r := mul_le_mul_of_nonneg_left (by linarith) (mul_pos ha hp).le
      linarith
    have g2 : (q0 + H) * (r + a * p - a * p * (r + a * k)) ≤ (r + a * k) * ((q + H) * (l - a * p)) := by
      have h4 := mul_le_mul_of_nonneg_right (show q0 + H ≤ q + H by linarith) g1.le
      have h5 := mul_le_mul_of_nonneg_left (show r + a * p - a * p * (r + a * k) ≤ (r + a * k) * (l - a *
        p) by linarith)
        (show 0 ≤ q + H by linarith)
      linarith
    have g3 : (r + a * k) * (1 - σ) ≤ r + a * R := by
      have h4 := mul_le_mul_of_nonneg_left alt hr.le
      have h5 : a * H = a * (k * σ + r * ν) := by rw [← eH]
      have : a * k = a * R + a * H := by rw [hkR]; ring
      linarith
    have g4 : (r + a * k) * ((q + H) * (j - i)) ≤ m * (r + a * R) * j := by
      have h4 : (q + H) * (j - i) ≤ m * ((1 - σ) * j) := by
        have h5 := mul_le_mul_of_nonneg_left (show j - i ≤ (1 - σ) * j by linarith) (show 0 ≤ q + H by
          linarith)
        have h6 := mul_le_mul_of_nonneg_right (show q + H ≤ m by linarith) (mul_nonneg (by linarith) hj : 0
          ≤ (1 - σ) * j)
        linarith
      have h7 := mul_le_mul_of_nonneg_left h4 hak.le
      have h8 := mul_le_mul_of_nonneg_left g3 (mul_nonneg hm.le hj)
      linarith
    have g5 := mul_le_mul_of_nonneg_left g4 (show 0 ≤ p * a by positivity)
    rw [eA] at h3
    linarith

end MinimalityExtra.WrongSign.Tip
