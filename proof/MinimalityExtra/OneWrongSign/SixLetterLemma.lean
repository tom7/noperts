module

public import MinimalityExtra.OneWrongSign.TipAlternativeCertificates

/-!
# The tip alternative: the six-letter lemma

`small` is the statement in the letters `p, a, t, d, H, j`; the certificates are in `TipAlternativeCertificates.lean`.
-/

@[expose] public section

namespace MinimalityExtra.WrongSign.Tip

/-- The six-letter lemma: the rows `B, X, PX, P` and, if `p R ≤ k q0`, the row `C` imply `0 < G`. -/
theorem small {p a t d H j D r R k q0 m K Y h A L1 : ℝ} (hp : 0 < p) (ha : 0 < a) (ha1 : a < 1) (ht : 0 ≤ t)
    (hd : 0 ≤ d) (hH : 0 ≤ H) (hj : 0 ≤ j) (hr : 0 < r)
    (eD : D = t + d) (er : r = D + H) (eR : R = 1 - r) (ek : k = 1 - D) (e0 : q0 = a + (1 - a) * t)
    (em : m = k - p) (eK : K = 1 - p + p * a) (eY : Y = k - p * R) (eh : h = H + R * t) (eA : A = h + r * j)
    (eL1 : L1 = p * k * m + p * R * t * m + Y * K * A) (hZ : p + q0 + r ≤ 1)
    (hB : (r + a * p) * (k * m) ≤ (r + a * k) * L1) (hX : Y * j ≤ p * R)
    (hPX : (r + a * p) * (p * r * h + r * Y * j) ≤ p * R * a * m ^ 2)
    (hP : 0 ≤ (D + a * k) * A * (d * K - a * m * j) + d * H * m * (t - a * j))
    (hC : p * R ≤ k * q0 → (k * q0 - p * R) * (k * m - L1) ≤ p * k * (k * K * A - H * m * j)) :
    0 < (q0 + H) * (r + a * p - a * p * (r + a * k)) - (r + a * k) * h
      - (r * (r + a * k) + p * a * m * (r + a * R)) * j := by
  by_contra hG
  have hG := not_lt.mp hG
  have ht0 : 0 ≤ (1 - a) * t := mul_nonneg (by linarith) ht
  have hD : 0 ≤ D := by linarith
  have hR : 0 < R := by linarith
  have hk : 0 < k := by linarith
  have hm : 0 < m := by linarith
  have hK : 0 < K := by have := mul_pos hp ha; linarith
  have hh : 0 ≤ h := by rw [eh]; positivity
  have hd0 : 0 < d := by
    refine lt_of_le_of_ne hd ?_
    rintro rfl
    have e1 : D = t := by linarith
    -- `P` forces `j = 0`, and then the constant term of `G` is positive
    have h1 : (D + a * k) * A * (a * m * j) ≤ 0 := by linarith
    have h2 : (D + a * k) * (r * j) * (a * m * j) ≤ (D + a * k) * A * (a * m * j) := by
      have : r * j ≤ A := by linarith
      have h3 : 0 ≤ D + a * k := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h3) (by positivity)
    have h3 : 0 < (D + a * k) * r * (a * m) := by positivity
    have j0 : j = 0 := by
      have h4 : ((D + a * k) * r * (a * m)) * (j * j) ≤ 0 := by linarith
      have h5 : j * j ≤ 0 := by
        by_contra h6
        have := mul_pos h3 (not_le.mp h6)
        linarith
      exact mul_self_eq_zero.mp (le_antisymm h5 (mul_self_nonneg j))
    have h4 : (q0 + H) * (r + a * p - a * p * (r + a * k)) - (r + a * k) * h
        = (r + a * k) * (t * (r + a * p) + a * p ^ 2 + a * p * (R - p - q0)) := by
      have e2 : H = r - t := by linarith
      rw [e0, eh, eR, ek, e1, e2]; ring
    have h5 : 0 < (r + a * k) * (t * (r + a * p) + a * p ^ 2 + a * p * (R - p - q0)) := by
      have : 0 ≤ R - p - q0 := by linarith
      positivity
    rw [j0] at hG
    linarith
  obtain ⟨u, eu⟩ : ∃ u, u = 1 - t := ⟨_, rfl⟩
  have hu : 0 < u := by rw [eu]; linarith
  have eq : q0 = t + a * u := by rw [e0, eu]; ring
  have eK' : u * K = (1 - p) * u + p * (a * u) := by rw [eK]; ring
  have hN : 0 ≤ h * (r * u + a * u * k) * u + (r * (r * u + a * u * k) * u + p * (a * u) * m * (r * u + a *
      u * R)) * j
      - (q0 + H) * ((r * u + a * u * p) * u - p * (a * u) * (r * u + a * u * k)) := by
    have := mul_nonneg (mul_pos hu hu).le (sub_nonneg.mpr hG)
    linarith
  have hB' : 0 ≤ (p * R * t * m * u + Y * (u * K) * A) * (r * u + a * u * k)
      - (r * (1 - p) * u + a * u * p * D) * (k * m * u) := by
    have h1 := mul_nonneg (mul_pos hu hu).le (sub_nonneg.mpr hB)
    have e1 : D = 1 - k := by linarith
    rw [eL1] at h1; rw [e1]; linarith
  have hPX' : 0 ≤ p * R * (a * u) * m * m - (r * u + a * u * p) * (p * r * h + r * Y * j) := by
    have := mul_nonneg hu.le (sub_nonneg.mpr hPX)
    linarith
  have key : a * u * p * p * (r * u + a * u * k) * d * m ≤ 0 := by
    rcases le_total (p * R) (k * q0) with side | side
    · refine Poly.main1 (Z := 1 - p - q0 - r) (j := j) (L1 := u * L1) hp.le ht (mul_pos ha hu).le hd hH (by
        linarith) hj (by linarith)
        eD er eR ek eq em eu eK' eY eh eA rfl rfl rfl (by rw [eL1]; ring)
        hB' hPX' ?_ (by linarith) hN ?_
      · have := mul_nonneg (mul_pos hu hu).le hP
        linarith
      · have := mul_nonneg hu.le (sub_nonneg.mpr (hC side))
        linarith
    · refine Poly.main2 (Z := 1 - p - q0 - r) (j := j) (L1 := u * L1) hp.le ht (mul_pos ha hu).le hd hH (by
        linarith) hj (by linarith)
        eD er eR ek eq em eu eK' eY eh eA rfl rfl rfl (by rw [eL1]; ring)
        hB' hPX' ?_ (by linarith) hN (by linarith)
      · have := mul_nonneg (mul_pos hu hu).le hP
        linarith
  have : 0 < a * u * p * p * (r * u + a * u * k) * d * m := by positivity
  linarith

end MinimalityExtra.WrongSign.Tip
