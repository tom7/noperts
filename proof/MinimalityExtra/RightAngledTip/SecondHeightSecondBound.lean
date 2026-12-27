module

public import Mathlib

/-!
# The second product of the view from `x k` to `x (3 + j)`, with the second bound for the heights

`near_lengths` is about free real numbers. The letters: `a = 1 - x`, `b = 1 - y`, `L = 1 - z`, `v = 1 - s`, `X = x + y - 1`, and `α = (p - d) / (r - d)`.
The last hypothesis `nh` is `s U₂ ≤ t h U₁`, with `U₁ = b - L + α (y - h)` and `U₂ = x - e - α (x - s)`, times `r - d`.

The proof, for `X = 1`, `f = e / p`, `m = L / p`, `φ = (x - e) / α`, `w = 1 - d f`:
- `nh` and `P21` bound `φ` from above, without `b` and `L` (`near_upper`).
- If the second product is not positive, then `S2` and `P12` show that `h` is large: `2 / 3 ≤ h`, or `1 ≤ d` and `3 / 5 ≤ h` (`near_claim`).
- Then `P12` and `P21` give `d < 3 / 4` and bounds for `f` and `m` (`near_big`, `near_m`).
- Then `P10` is false (`near_end_one` for `1 < f`, `near_end_two` for `f ≤ 1`).
-/

@[expose] public section

namespace MinimalityExtra.NonpositiveProduct.Numbers

/-! ## The upper bound for `φ = (x - e) / α` -/

private theorem near_upper {d a b r h v s f w α φ q L : ℝ} (d0 : 0 < d) (b0 : 0 ≤ b) (bd : b ≤ d) (w0 : 0 < w) (hw : w = 1 - d * f)
    (α0 : 0 < α) (α1 : α ≤ 1) (hφ : α * ((r - d) * f + φ) = w + b) (s0 : 0 < s) (hs : s = 1 + a + b - v) (rs : r ≤ 1 + a + b)
    (h0 : 0 ≤ h) (hv : v ≤ h) (hR : h ≤ 1 + a) (q0 : 0 ≤ q) (two : (q + v) * (1 + d) ≤ r - d * (h - v)) (L0 : 0 ≤ L)
    (nh : s * (α * (φ - (v - a))) ≤ q * (b - L + α * (1 + a - h))) :
    ((1 + d) * w + d ^ 2) * (φ + a) ≤ r - d * (h - v) * (w + d) ∧ 0 ≤ φ + r * f - (1 + b) := by
  have wb : 0 < w + b := by linarith
  obtain ⟨P, hP⟩ : ∃ P, P = (r - d) * f + φ := ⟨_, rfl⟩
  rw [← hP] at hφ
  have P0 : 0 < P := pos_of_mul_pos_right (by rw [hφ]; exact wb) α0.le
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = φ + r * f - (1 + b) := ⟨_, rfl⟩
  have eψ : ψ = P - (w + b) := by rw [hψ, hP, hw]; ring
  have ψ0 : 0 ≤ ψ := by
    have : ψ = (1 - α) * P := by rw [eψ, ← hφ]; ring
    rw [this]; exact mul_nonneg (sub_nonneg.2 α1) P0.le
  obtain ⟨G, hG⟩ : ∃ G, G = (r - d * (h - v)) / (1 + d) - v := ⟨_, rfl⟩
  have K0 : 0 < 1 + d := by linarith
  have eG : (1 + d) * G = r - d * (h - v) - v * (1 + d) := by rw [hG]; field_simp
  have qG : q ≤ G := by
    refine le_of_mul_le_mul_left (a := 1 + d) ?_ K0
    linarith
  have G0 := q0.trans qG
  have i2 : s * (w + b) * (φ - (v - a)) ≤ q * (b * P + (w + b) * (1 + a - h)) := by
    have k1 := mul_le_mul_of_nonneg_right nh P0.le
    have k2 : s * (α * (φ - (v - a))) * P = s * (w + b) * (φ - (v - a)) := by rw [← hφ]; ring
    have k3 : q * (b - L + α * (1 + a - h)) * P = q * (b * P + (w + b) * (1 + a - h)) - q * L * P := by rw [← hφ]; ring
    linarith [mul_nonneg (mul_nonneg q0 L0) P0.le]
  have i3 := mul_le_mul_of_nonneg_right qG (add_nonneg (mul_nonneg b0 P0.le) (mul_nonneg wb.le (sub_nonneg.2 hR)))
  have i4 : s * ((w + b) * (φ - (v - a) - G)) ≤ G * (b * ψ) := by
    have k1 := mul_nonneg (mul_nonneg G0 wb.le) (sub_nonneg.2 hv)
    have k2 : G * (b * P + (w + b) * (1 + a - h)) = G * (b * ψ) + s * (w + b) * G - G * (w + b) * (h - v) := by rw [eψ, hs]; ring
    linarith
  have i5 : (1 + d) * G ≤ s := by rw [eG, hs]; linarith [mul_nonneg d0.le h0]
  have bψ := mul_nonneg b0 ψ0
  have i6 : (1 + d) * ((w + b) * (φ - (v - a) - G)) ≤ b * ψ := by
    refine le_of_mul_le_mul_left (a := s) ?_ s0
    have k1 := mul_le_mul_of_nonneg_left i4 K0.le
    have k2 := mul_le_mul_of_nonneg_right i5 bψ
    linarith
  have i7 : (1 + d) * ((w + d) * (φ - (v - a) - G)) ≤ d * ψ := by
    refine le_of_mul_le_mul_left (a := w + b) ?_ wb
    have k1 := mul_le_mul_of_nonneg_left i6 (by linarith : 0 ≤ w + d)
    have k2 := mul_nonneg (mul_nonneg w0.le (sub_nonneg.2 bd)) ψ0
    linarith
  refine ⟨?_, hψ ▸ ψ0⟩
  have k1 : (1 + d) * ((w + d) * (φ - (v - a) - G)) = (1 + d) * ((w + d) * (φ + a)) - (w + d) * (r - d * (h - v)) := by
    linear_combination (-(w + d)) * eG
  have k2 := mul_le_mul_of_nonneg_left rs d0.le
  have k3 : w * r = r - d * f * r := by rw [hw]; ring
  rw [k1, hψ] at i7
  linarith

/-- The two bounds for `φ` give a bound for `J`. -/
private theorem near_J {d a b r f w φ J : ℝ} (d0 : 0 < d) (w0 : 0 < w) (hw : w = 1 - d * f) (rs : r ≤ 1 + a + b)
    (up : ((1 + d) * w + d ^ 2) * (φ + a) ≤ r - d * J * (w + d)) (lo : 0 ≤ φ + r * f - (1 + b)) : d * J ≤ r * (f * (1 + d) - d) := by
  refine le_of_mul_le_mul_left (a := w + d) ?_ (by linarith)
  have D0 : 0 ≤ (1 + d) * w + d ^ 2 := by positivity
  have k1 := mul_le_mul_of_nonneg_left (by linarith : r - r * f ≤ φ + a) D0
  have k2 : ((1 + d) * w + d ^ 2) * (r - r * f) = r - (w + d) * (r * (f * (1 + d) - d)) := by rw [hw]; ring
  linarith

/-- The bound for `(b - L) / α`. -/
private theorem near_b {d b L p m w Q : ℝ} (w0 : 0 ≤ w) (d0 : 0 ≤ d) (m0 : 0 ≤ m) (bd : b ≤ d) (dp : d ≤ p) (hL : L = m * p) (hQ : Q = w + b) :
    (b - L) * (w + d) ≤ d * (1 - m) * Q := by
  rw [hL, hQ]
  linarith [mul_nonneg w0 (sub_nonneg.2 bd), mul_nonneg (mul_nonneg m0 d0) (sub_nonneg.2 bd), mul_nonneg (mul_nonneg m0 (sub_nonneg.2 dp)) (add_nonneg w0 d0)]

/-! ## The row of `S2` -/

/-- The value of the right side at `a = 0`. The left side is concave in `2 d - (1 + d) w`. -/
private theorem near_value {d m w κ : ℝ} (d0 : 0 < d) (m0 : 0 ≤ m) (w0 : 0 ≤ w) (w1 : w ≤ 1) (k1 : 2 * d ≤ (1 + d) * κ * (2 + d)) (k2 : d ≤ κ * (1 + 2 * d))
    (k3 : 4 * d ≤ 4 * (1 + d) * κ + d * (1 + d)) (k4 : d * w ≤ κ * ((1 + d) * w + d ^ 2)) :
    d * ((w - m) + m * (1 - m) * (1 + 2 * d - (1 + d) * w)) ≤ κ * ((1 + d) * w + d ^ 2) := by
  have q0 : 0 ≤ 1 + 2 * d - (1 + d) * w := by linarith [mul_nonneg (by linarith : 0 ≤ 1 + d) (sub_nonneg.2 w1)]
  rcases le_or_gt (2 * d - (1 + d) * w) 0 with c | c
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ d0.le) k4
    linarith [mul_nonneg m0 (neg_nonneg.2 c), mul_nonneg (mul_nonneg m0 m0) q0]
  · have q1 : 0 < 1 + 2 * d - (1 + d) * w := by linarith
    refine le_of_mul_le_mul_left (a := 4 * (1 + d) * (1 + 2 * d - (1 + d) * w)) ?_ (by positivity)
    have n1 := mul_nonneg (mul_nonneg d0.le (by linarith : 0 ≤ 1 + d)) (sq_nonneg (2 * d - (1 + d) * w - 2 * m * (1 + 2 * d - (1 + d) * w)))
    have n2 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 + d) w0) (sub_nonneg.2 k1)
    have n3 := mul_nonneg (mul_nonneg c.le (mul_nonneg (by linarith : 0 ≤ 1 + d) d0.le)) (sub_nonneg.2 k2)
    have n4 := mul_nonneg (mul_nonneg c.le (mul_nonneg (by linarith : 0 ≤ 1 + d) w0)) (sub_nonneg.2 k3)
    linarith

private theorem near_value_small {d m w : ℝ} (d0 : 0 < d) (d1 : d ≤ 1) (m0 : 0 ≤ m) (mw : m ≤ w) (w1 : w ≤ 1) :
    d * ((w - m) + m * (1 - m) * (1 + 2 * d - (1 + d) * w)) ≤ 3 / 2 * d * ((1 + d) * w + d ^ 2) := by
  have w0 := m0.trans mw
  have q0 : 0 ≤ 1 + 2 * d - (1 + d) * w := by linarith [mul_nonneg (by linarith : 0 ≤ 1 + d) (sub_nonneg.2 w1)]
  have : (w - m) + m * (1 - m) * (1 + 2 * d - (1 + d) * w) ≤ 3 / 2 * ((1 + d) * w + d ^ 2) := by
    have n1 := mul_nonneg (mul_nonneg m0 m0) q0
    have n2 := mul_nonneg d0.le w0
    rcases le_or_gt (2 * d - (1 + d) * w) 0 with c | c
    · linarith [mul_nonneg m0 (neg_nonneg.2 c), sq_nonneg d]
    · linarith [mul_nonneg (sub_nonneg.2 mw) c.le, sq_nonneg d, mul_nonneg w0 (sub_nonneg.2 d1), mul_nonneg w0 (mul_nonneg (by linarith : 0 ≤ 1 + d) w0)]
  linarith [mul_le_mul_of_nonneg_left this d0.le]

/-- The row of `S2` with the bounds for `φ` and `B`. -/
private theorem near_row {d a a' r h c f m g B w T T' z : ℝ} (d0 : 0 < d) (a0 : 0 ≤ a) (a'0 : 0 ≤ a') (f0 : 0 < f) (w0 : 0 < w) (hw : w = 1 - d * f)
    (m0 : 0 ≤ m) (mw : m ≤ w) (m1 : m ≤ 1) (hr : r - d ≤ 1 + a) (hT : T * ((1 + d) * w + d ^ 2) = d * ((w - m) + m * (1 - m) * (1 + 2 * d - (1 + d) * w)))
    (hT' : T' * (1 + d) = T) (hg : ((1 + d) * w + d ^ 2) * g ≤ 1 + d + a') (hB : B * (w + d) ≤ d * (1 - m) * ((r - d) * f + g))
    (hz : z * (f * (1 + d)) = w - m) (h3 : f * (1 + d) * ((1 + a) * (1 + a - h) - m * d * B) ≤ (w - m) * (a * c + d * f * g)) :
    (1 + a) * (1 + a - h) ≤ a * c * z + T + a * (1 - w) / 4 + a' * T' := by
  have K0 : 0 < 1 + d := by linarith
  have j1 : (1 + a) * (1 + a - h) ≤ m * d * B + z * (a * c + d * f * g) := by
    refine le_of_mul_le_mul_left (a := f * (1 + d)) ?_ (by positivity)
    rw [← hz] at h3
    linarith
  obtain ⟨D, hD⟩ : ∃ D, D = (1 + d) * w + d ^ 2 := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  rw [← hD] at hT hg
  have wd : 0 < w + d := by linarith
  have mm : 0 ≤ m * (1 - m) := mul_nonneg m0 (by linarith)
  have hB' : B * (w + d) ≤ d * (1 - m) * ((1 + a) * f + g) := by
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr f0.le) (mul_nonneg d0.le (by linarith : 0 ≤ 1 - m))]
  have j2 : m * d * B + z * (d * f * g) ≤ T + a * (1 - w) / 4 + a' * T' := by
    refine le_of_mul_le_mul_left (a := (1 + d) * (w + d) * D) ?_ (by positivity)
    have s1 := mul_le_mul_of_nonneg_left hB' (mul_nonneg (mul_nonneg K0.le D0.le) (mul_nonneg m0 d0.le))
    have s2 := mul_le_mul_of_nonneg_left hg (mul_nonneg (mul_nonneg K0.le (sq_nonneg d)) mm)
    have s2' := mul_le_mul_of_nonneg_left hg (mul_nonneg (mul_nonneg wd.le (sub_nonneg.2 mw)) d0.le)
    have s3 : (1 + d) * D * (m * (1 - m) * (a * f * d ^ 2)) ≤ (1 + d) * D * (1 / 4 * (a * f * d * (w + d))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine mul_le_mul (by linarith [sq_nonneg (2 * m - 1)]) ?_ (by positivity) (by norm_num)
      linarith [mul_nonneg (mul_nonneg (mul_nonneg a0 f0.le) d0.le) w0.le]
    have id1 : d * (f * D + (1 + d)) = (w + d) * (1 + 2 * d - (1 + d) * w) := by rw [hD, hw]; ring
    have s4 := mul_nonneg (mul_nonneg (mul_nonneg mm d0.le) a'0) (mul_nonneg d0.le (mul_nonneg f0.le D0.le))
    have e1 : (1 + d) * (w + d) * D * (m * d * B + z * (d * f * g)) = (1 + d) * D * (m * d) * (B * (w + d)) + (w + d) * (w - m) * d * (D * g) := by
      rw [← hz]; ring
    have e2 : (1 + d) * (w + d) * D * (T + a * (1 - w) / 4 + a' * T') = ((1 + d) + a') * (w + d) * (T * D) + (1 + d) * D * (1 / 4 * (a * (1 - w) * (w + d))) := by
      rw [← hT']; ring
    have e3 : a * (1 - w) = a * f * d := by rw [hw]; ring
    have e4 : ((1 + d) + a') * (w + d) * (d * ((w - m) + m * (1 - m) * (1 + 2 * d - (1 + d) * w))) =
        ((1 + d) + a') * (w + d) * (d * (w - m)) + ((1 + d) + a') * (d * (m * (1 - m))) * (d * (f * D + (1 + d))) := by rw [id1]; ring
    rw [e1, e2, e3, hT, e4]
    linarith
  linarith

/-! ## `h` is large -/

/-- The case `1 < f`. -/
private theorem near_claim_one {a h c w T T' z : ℝ} (a0 : 0 < a) (w0 : 0 ≤ w) (z0 : 0 ≤ z) (z1 : z ≤ 1) (hh : h < 2 / 3) (h0 : 0 ≤ h) (ch : c ≤ h)
    (T1 : T < 1 - h) (T2 : T' ≤ 2 / 5) (H : (1 + a) * (1 + a - h) ≤ a * c * z + T + a * (1 - w) / 4 + a * T') : False := by
  have i1 := mul_le_mul_of_nonneg_left (mul_le_mul ch z1 z0 h0) a0.le
  have i2 := mul_le_mul_of_nonneg_left T2 a0.le
  linarith [mul_pos a0 (sub_pos.2 hh), mul_nonneg a0.le w0, mul_pos a0 a0]

/-- The case `f ≤ 1`, `3 / 5 ≤ d`. -/
private theorem near_claim_two {a h c w T z : ℝ} (a0 : 0 < a) (w0 : 0 ≤ w) (z0 : 0 ≤ z) (z1 : z ≤ 13 / 10) (hh : h < 2 / 3) (h0 : 0 ≤ h) (ch : c ≤ h)
    (T1 : T < 1 - h) (H : (1 + a) * (1 + a - h) ≤ a * c * z + T + a * (1 - w) / 4) : False := by
  have i1 := mul_le_mul_of_nonneg_left (mul_le_mul ch z1 z0 h0) a0.le
  linarith [mul_pos a0 (sub_pos.2 hh), mul_nonneg a0.le w0, mul_pos a0 a0]

/-- The case `f ≤ 1`, `h ≤ 1 / 2`. -/
private theorem near_claim_three {a d h c w T z : ℝ} (a0 : 0 < a) (d0 : 0 < d) (d1 : d ≤ 1) (ad : a ≤ d) (w1 : w ≤ 1) (z0 : 0 ≤ z) (z1 : z * d ≤ w)
    (hh : h ≤ 1 / 2) (ch : c ≤ h) (T1 : T ≤ 1 / 3) (T2 : T ≤ 3 / 2 * d) (H : (1 + a) * (1 + a - h) ≤ a * c * z + T + a * (1 - w) / 4) : False := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = a / d := ⟨_, rfl⟩
  have e : a = τ * d := by rw [hτ]; field_simp
  have τ0 : 0 < τ := by rw [hτ]; positivity
  have τ1 : τ ≤ 1 := by rw [hτ, div_le_one d0]; exact ad
  have i1 : a * c * z ≤ τ * w / 2 := by
    have k1 := mul_le_mul_of_nonneg_left (ch.trans hh) (mul_nonneg a0.le z0)
    have k2 := mul_le_mul_of_nonneg_left z1 τ0.le
    have k3 : a * z = τ * (z * d) := by rw [e]; ring
    linarith
  have i2 : a * (1 - w) ≤ τ * (1 - w) := mul_le_mul_of_nonneg_right (by rw [e]; linarith [mul_nonneg τ0.le (sub_nonneg.2 d1)]) (sub_nonneg.2 w1)
  have i3 := mul_le_mul_of_nonneg_left T1 (sub_nonneg.2 τ1)
  have i4 := mul_le_mul_of_nonneg_left T2 τ0.le
  have i5 := mul_nonneg τ0.le (sub_nonneg.2 w1)
  have i6 := mul_nonneg a0.le (sub_nonneg.2 hh)
  have i7 := mul_pos a0 a0
  linarith

private theorem near_poly_one {d q : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) (qd : q ≤ d) :
    (1 + d - q) * (d * (1 + 2 * q) + q * (1 + d)) ≤ (4 / 3 * d + 1 / 18) * ((1 + d) * (1 + 2 * q)) := by
  rcases le_or_gt d (1 / 4) with c | c
  · have v : 0 ≤ 1 / 18 - d / 2 + 10 / 9 * d ^ 2 + 8 / 3 * d ^ 3 := by nlinarith [mul_nonneg d0 (sq_nonneg (d - 1 / 6)), sq_nonneg (d - 1 / 6)]
    have k1 := mul_nonneg (sub_nonneg.2 qd) (by nlinarith : 0 ≤ 8 / 9 - 16 / 9 * d - 17 / 3 * d ^ 2)
    have k2 := mul_nonneg (by linarith : 0 ≤ 1 + 3 * d) (sq_nonneg (d - q))
    linarith
  · refine le_of_mul_le_mul_left (a := 4 * (1 + 3 * d)) ?_ (by linarith)
    have k1 := sq_nonneg (2 * (1 + 3 * d) * q - (8 / 9 + 2 / 9 * d + d ^ 2 / 3))
    have k2 : (8 / 9 + 2 / 9 * d + d ^ 2 / 3) ^ 2 ≤ 4 * (1 + 3 * d) * ((d / 3 + 1 / 18) * (1 + d)) := by
      have a3 : 8 / 9 + 2 / 9 * d + d ^ 2 / 3 ≤ 35 / 36 + 17 / 36 * (d - 1 / 4) := by nlinarith
      have a4 := pow_le_pow_left₀ (by positivity) a3 2
      nlinarith [mul_nonneg d0 (sub_nonneg.2 c.le), mul_nonneg (mul_nonneg d0 d0) (sub_nonneg.2 c.le)]
    linarith

private theorem near_poly_two {d q : ℝ} (d0 : 1 / 2 ≤ d) (d1 : d ≤ 3 / 5) (q0 : 0 ≤ q) :
    (1 + d - q) * (d * (1 + 2 * q) + q * (1 + d)) ≤ (4 / 3 * d) * ((1 + d) * (1 + 2 * q)) := by
  nlinarith [sq_nonneg (q - 1 / 4), mul_nonneg (sub_nonneg.2 d0) (sq_nonneg (q - 1 / 4)), mul_nonneg q0 (sub_nonneg.2 d1), mul_nonneg q0 (sub_nonneg.2 d0), mul_nonneg (sub_nonneg.2 d1) (sub_nonneg.2 d0), mul_nonneg (mul_nonneg q0 (sub_nonneg.2 d1)) (sub_nonneg.2 d0)]

/-- The case `f ≤ 1`, `1 / 2 < h`, `d ≤ 3 / 5`. -/
private theorem near_claim_four {a d h c m w T z ε : ℝ} (a0 : 0 < a) (d0 : 0 < d) (ad : a ≤ d) (w1 : w ≤ 1) (m0 : 0 ≤ m) (mw : m ≤ w) (z0 : 0 ≤ z)
    (z1 : z * d ≤ w - m) (z2 : z * (m * (1 + d)) ≤ w - m) (h1 : 1 / 2 < h) (hh : h < 2 / 3) (ε0 : 0 ≤ ε) (T1 : T + ε ≤ 1 / 3)
    (hc : c * (h + m * (1 + d)) ≤ d * (h + m * (1 + d)) + m * (1 + d) ^ 2 * (1 - h))
    (poly : ∀ q, 0 ≤ q → q ≤ d → (1 + d - q) * (d * (1 + 2 * q) + q * (1 + d)) ≤ (4 / 3 * d + ε) * ((1 + d) * (1 + 2 * q)))
    (H : (1 + a) * (1 + a - h) ≤ a * c * z + T + a * (1 - w) / 4) : False := by
  have K0 : 0 < 1 + d := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = m * (1 + d) := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have hc' : (c - d) * (1 + 2 * q) ≤ q * (1 + d) := by
    refine le_of_mul_le_mul_left (a := h + q) ?_ (by linarith)
    have k1 : (c - d) * (h + q) ≤ q * (1 + d) * (1 - h) := by rw [hq]; linarith
    have k2 := mul_le_mul_of_nonneg_right k1 (by linarith : 0 ≤ 1 + 2 * q)
    have k3 := mul_nonneg (mul_nonneg q0 K0.le) (mul_nonneg (by linarith : 0 ≤ 2 * h - 1) (by linarith : 0 ≤ 1 + q))
    linarith
  rw [← hq] at z2
  -- `n (1 + 2 q) = min (1 + d) (q (1 + d) / d)`
  obtain ⟨n, n0, n1, n2⟩ : ∃ n, 0 ≤ n ∧ c * z ≤ (w - m) * (1 + n) ∧ d * ((1 - m) * (1 + n)) ≤ 4 / 3 * d + ε := by
    have s0 : 0 < 1 + 2 * q := by linarith
    have wm := sub_nonneg.2 mw
    have base : (c - d) * z * (1 + 2 * q) ≤ (1 + d) * (z * q) := by linarith [mul_le_mul_of_nonneg_right hc' z0]
    rcases le_or_gt q d with u | u
    · refine ⟨q * (1 + d) / (d * (1 + 2 * q)), by positivity, ?_, ?_⟩
      · have k : (c - d) * z ≤ (w - m) * (q * (1 + d) / (d * (1 + 2 * q))) := by
          rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
          linarith [mul_le_mul_of_nonneg_left base d0.le, mul_le_mul_of_nonneg_left z1 (mul_nonneg K0.le q0)]
        linarith
      · have k := poly q q0 u
        have e1 : d * ((1 - m) * (1 + q * (1 + d) / (d * (1 + 2 * q)))) = (1 + d - q) * (d * (1 + 2 * q) + q * (1 + d)) / ((1 + d) * (1 + 2 * q)) := by
          rw [hq] at s0 ⊢; field_simp
        rw [e1, div_le_iff₀ (by positivity)]; exact k
    · refine ⟨(1 + d) / (1 + 2 * q), by positivity, ?_, ?_⟩
      · have k : (c - d) * z ≤ (w - m) * ((1 + d) / (1 + 2 * q)) := by
          rw [← mul_div_assoc, le_div_iff₀ s0]
          linarith [mul_le_mul_of_nonneg_left z2 K0.le]
        linarith
      · have k := poly d d0.le le_rfl
        have k1 : d * (1 + 2 * d + (1 + d)) ≤ (4 / 3 * d + ε) * ((1 + d) * (1 + 2 * d)) := by linarith
        have m1 : 0 ≤ 1 - m := by linarith
        have k2 : (1 + d) / (1 + 2 * q) ≤ (1 + d) / (1 + 2 * d) := div_le_div_of_nonneg_left K0.le (by linarith) (by linarith)
        have k3 : 1 - m ≤ 1 / (1 + d) := by rw [le_div_iff₀ K0]; linarith
        have k4 : (1 - m) * (1 + (1 + d) / (1 + 2 * q)) ≤ 1 / (1 + d) * (1 + (1 + d) / (1 + 2 * d)) := mul_le_mul k3 (by linarith) (by positivity) (by positivity)
        have k5 : d * (1 / (1 + d) * (1 + (1 + d) / (1 + 2 * d))) ≤ 4 / 3 * d + ε := by
          have e1 : d * (1 / (1 + d) * (1 + (1 + d) / (1 + 2 * d))) = d * (1 + 2 * d + (1 + d)) / ((1 + d) * (1 + 2 * d)) := by field_simp
          rw [e1, div_le_iff₀ (by positivity)]; linarith
        exact (mul_le_mul_of_nonneg_left k4 d0.le).trans k5
  have i1 := mul_le_mul_of_nonneg_left n1 a0.le
  have i2 : a * ((1 - m) * (1 + n) - 4 / 3) ≤ ε := by
    rcases le_or_gt ((1 - m) * (1 + n) - 4 / 3) 0 with u | u
    · linarith [mul_nonneg a0.le (neg_nonneg.2 u)]
    · linarith [mul_le_mul_of_nonneg_right ad u.le]
  have i3 := mul_nonneg a0.le (mul_nonneg (sub_nonneg.2 w1) n0)
  linarith [mul_nonneg a0.le (sub_nonneg.2 w1), mul_pos a0 (sub_pos.2 hh), mul_pos a0 a0]

/-! ## `m` leaves the row of `P10` -/

private theorem near_four {ρ k f m C d g : ℝ} (ρ0 : 0 < ρ) (f0 : 0 < f) (k0 : 0 < k) (kd : d ≤ k) (m0 : 0 ≤ m) (m1 : m ≤ 1) (g0 : 0 ≤ g) (C0 : 0 ≤ C)
    (H : (1 + f) * (ρ * (1 + k)) ≤ (k * (1 - m) - f) * ((1 + f) * g + m * (1 - m) * (k - d) * (ρ * f + g)))
    (key : f ≤ k → (k - f) * (k - d) * (1 + k + f * (k - f + C * m * k)) ≤ (1 + f) * (1 + k) * ((1 + C) * k)) :
    ρ * (1 + k) ≤ (k - f + C * m * k) * g := by
  by_contra! c
  obtain ⟨n, hn⟩ : ∃ n, n = m * (1 - m) * (k - d) := ⟨_, rfl⟩
  have n0 : 0 ≤ n := by rw [hn]; exact mul_nonneg (mul_nonneg m0 (by linarith)) (by linarith)
  have n1 : n ≤ m * (k - d) := by rw [hn]; linarith [mul_nonneg (mul_nonneg m0 m0) (sub_nonneg.2 kd)]
  rw [← hn] at H
  have l0 : 0 < (1 + f) * (ρ * (1 + k)) := by positivity
  have A0 : 0 < k * (1 - m) - f := pos_of_mul_pos_left (l0.trans_le H) (by positivity)
  have mk := mul_nonneg m0 k0.le
  have Cmk := mul_nonneg C0 mk
  have kf : 0 ≤ k - f := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = k - f + C * m * k := ⟨_, rfl⟩
  have key := key (by linarith)
  rw [← hQ] at c key
  have Q0 : 0 < Q := by rw [hQ]; linarith
  have i1 := mul_le_mul_of_nonneg_right H Q0.le
  have i2 := mul_lt_mul_of_pos_left c (mul_pos A0 (by linarith : 0 < 1 + f + n))
  have i3 : ρ * ((1 + f) * (1 + k) * Q) < ρ * ((k * (1 - m) - f) * ((1 + f + n) * (1 + k) + n * f * Q)) := by linarith
  have i4 := lt_of_mul_lt_mul_left i3 ρ0.le
  have s0 : 0 ≤ 1 + k + f * Q := by positivity
  have i5 : (k * (1 - m) - f) * n ≤ (k - f) * (m * (k - d)) := mul_le_mul (by linarith) n1 n0 kf
  have i6 := mul_le_mul_of_nonneg_right i5 s0
  have i7 := mul_le_mul_of_nonneg_left key m0
  have i8 : (1 + f) * (1 + k) * Q = (1 + f) * (1 + k) * (k * (1 - m) - f) + m * ((1 + f) * (1 + k) * ((1 + C) * k)) := by rw [hQ]; ring
  linarith

private theorem near_key_one {k f m C d : ℝ} (f0 : 0 < f) (k0 : 0 < k) (kd : d ≤ k) (h1 : C * m * k ≤ 1 + f) (h2 : (k - d) * (k - f) ≤ (1 + C) * k)
    (kf : f ≤ k) : (k - f) * (k - d) * (1 + k + f * (k - f + C * m * k)) ≤ (1 + f) * (1 + k) * ((1 + C) * k) := by
  have i1 : 1 + k + f * (k - f + C * m * k) ≤ (1 + f) * (1 + k) := by linarith [mul_le_mul_of_nonneg_left h1 f0.le]
  have i2 := mul_le_mul_of_nonneg_left i1 (mul_nonneg (sub_nonneg.2 kf) (sub_nonneg.2 kd))
  have i3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1 + f) * (1 + k))
  linarith

private theorem near_key_two {k f m C d : ℝ} (f0 : 0 < f) (k0 : 0 < k) (h1 : C * m * k ≤ 2 * (1 + f)) (h2 : k - d ≤ 1 + C) (C0 : 0 ≤ C) (m0 : 0 ≤ m)
    (kf : f ≤ k) : (k - f) * (k - d) * (1 + k + f * (k - f + C * m * k)) ≤ (1 + f) * (1 + k) * ((1 + C) * k) := by
  have kf' := sub_nonneg.2 kf
  have i0 : 0 ≤ C * m * k := by positivity
  have i1 : (k - f) * (1 + k + f * (k - f + C * m * k)) ≤ (1 + f) * (1 + k) * k := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg kf' f0.le)
    have q : 0 ≤ f * (1 + 2 * f + f ^ 2) := by positivity
    linarith
  have i2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg kf' (by positivity : 0 ≤ 1 + k + f * (k - f + C * m * k)))
  have i3 := mul_le_mul_of_nonneg_left i1 (by linarith : 0 ≤ 1 + C)
  linarith

/-- The row of `P10` for `2 / 3 ≤ h`. -/
private theorem near_high {ρ d f m g h Z : ℝ} (ρ0 : 0 < ρ) (d0 : 0 < d) (d1 : d ≤ 3 / 4) (f0 : 0 < f) (fK : d ≤ f * (1 + d)) (m0 : 0 ≤ m) (mf : m ≤ f)
    (m1 : m ≤ 1 - f * (d + 2 / 3)) (g0 : 0 ≤ g) (hh : 2 / 3 ≤ h) (ZK : Z ≤ 1 + d) (Zd : d * h ≤ Z)
    (H : (1 + f) * (ρ * (1 + Z / h)) ≤ (Z / h * (1 - m) - f) * ((1 + f) * g + m * (1 - m) * (Z / h - d) * (ρ * f + g))) :
    ρ * (h + Z) ≤ (Z - f * h + 3 / 5 * m * Z) * g := by
  have h0 : 0 < h := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = Z / h := ⟨_, rfl⟩
  have eZ : Z = k * h := by rw [hk]; field_simp
  rw [← hk] at H
  have kd : d ≤ k := by rw [hk, le_div_iff₀ h0]; exact Zd
  have k0 : 0 < k := by linarith
  have k1 : k ≤ 3 / 2 * (1 + d) := by rw [hk, div_le_iff₀ h0]; linarith [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 1 + d)]
  have m2 : m * (d + 5 / 3) ≤ 1 := by linarith [mul_le_mul_of_nonneg_right mf (by linarith : 0 ≤ d + 2 / 3)]
  have h1 : 3 / 5 * m * k ≤ 1 + f := by linarith [mul_le_mul_of_nonneg_left k1 m0]
  have h2 : (k - d) * (k - f) ≤ (1 + 3 / 5) * k := by
    refine le_of_mul_le_mul_left (a := (1 + d) * (3 / 2 * (1 + d))) ?_ (by positivity)
    have i1 := mul_le_mul_of_nonneg_left fK (sub_nonneg.2 kd)
    have i2 : (k - d) * ((1 + d) * (k - f)) ≤ (k - d) * ((1 + d) * (3 / 2 * (1 + d)) - d) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ 1 + d)]) (sub_nonneg.2 kd)
    have p0 : 0 ≤ (1 + d) * (3 / 2 * (1 + d)) - d := by linarith [sq_nonneg d]
    have i3 : 3 / 2 * (1 + d) * (k - d) ≤ k * (3 / 2 * (1 + d) - d) := by linarith [mul_nonneg d0.le (sub_nonneg.2 k1)]
    have i4 := mul_le_mul_of_nonneg_right i3 p0
    have i5 := mul_le_mul_of_nonneg_left i2 (by linarith : 0 ≤ 3 / 2 * (1 + d))
    have p1 : (3 / 2 * (1 + d) - d) * ((1 + d) * (3 / 2 * (1 + d)) - d) ≤ 8 / 5 * ((1 + d) * (3 / 2 * (1 + d))) := by
      nlinarith [mul_nonneg d0.le (sub_nonneg.2 d1), mul_nonneg (mul_nonneg d0.le d0.le) (sub_nonneg.2 d1)]
    have i6 := mul_le_mul_of_nonneg_left p1 k0.le
    linarith
  have r := near_four ρ0 f0 k0 kd m0 (by linarith [mul_nonneg f0.le (by linarith : 0 ≤ d + 2 / 3)]) g0 (by norm_num) H (near_key_one f0 k0 kd h1 h2)
  have := mul_le_mul_of_nonneg_right r h0.le
  rw [eZ]; linarith

/-- The bound for `c = v - a` for `1 / 2 < h`. -/
private theorem near_low {r d f m g h v a b : ℝ} (d0 : 0 < d) (d1 : d ≤ 3 / 5) (dr : d < r) (f0 : 0 < f) (m0 : 0 ≤ m) (mf : m ≤ f) (m1 : m ≤ 1 - d * f)
    (g0 : 0 ≤ g) (gr : g ≤ r) (hh : 1 / 2 < h) (h1' : h ≤ 1) (hv : v ≤ h) (a0 : 0 ≤ a) (av : a ≤ v) (bd : b ≤ d) (rs : r ≤ 1 + a + b) (Zd : d * h ≤ r - v)
    (H : (1 + f) * ((r - d) * (1 + (r - v) / h)) ≤ ((r - v) / h * (1 - m) - f) * ((1 + f) * g + m * (1 - m) * ((r - v) / h - d) * ((r - d) * f + g))) :
    (v - a) * (h + m * (1 + d)) ≤ d * (h + m * (1 + d)) + m * (1 + d) ^ 2 * (1 - h) := by
  have h0 : 0 < h := by linarith
  have K0 : 0 < 1 + d := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = (r - v) / h := ⟨_, rfl⟩
  have eZ : r - v = k * h := by rw [hk]; field_simp
  rw [← hk] at H
  have kd : d ≤ k := by rw [hk, le_div_iff₀ h0]; exact Zd
  have k0 : 0 < k := by linarith
  have k1 : k ≤ 2 * (1 + d) := by rw [hk, div_le_iff₀ h0]; linarith [mul_le_mul_of_nonneg_left hh.le K0.le]
  have m2 : m * (1 + d) ≤ 1 := by linarith [mul_le_mul_of_nonneg_left mf d0.le]
  have m3 : m * (1 + d) ^ 2 ≤ 1 + f := by
    linarith [mul_nonneg m0 (by nlinarith : 0 ≤ 1 - d - d ^ 2)]
  obtain ⟨C, hC⟩ : ∃ C, C = max 0 (k - (1 + d)) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := hC ▸ le_max_left _ _
  have C1 : k - (1 + d) ≤ C := hC ▸ le_max_right _ _
  have C2 : C ≤ 1 + d := by rw [hC]; exact max_le K0.le (by linarith)
  have h1 : C * m * k ≤ 2 * (1 + f) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul C2 k1 k0.le K0.le) m0
    linarith
  have r1 := near_four (sub_pos.2 dr) f0 k0 kd m0 (by linarith [mul_pos d0 f0]) g0 C0 H (near_key_two f0 k0 h1 (by linarith) C0 m0)
  have ρ0 := sub_pos.2 dr
  have r0 : 0 < r := d0.trans dr
  have Q0 : 0 < k - f + C * m * k := pos_of_mul_pos_left ((mul_pos ρ0 (by linarith : 0 < 1 + k)).trans_le r1) g0
  have r2 := mul_le_mul_of_nonneg_right (r1.trans (mul_le_mul_of_nonneg_left gr Q0.le)) h0.le
  have r3 : r - d ≤ (k - f + C * m * k) * h := by
    refine le_of_mul_le_mul_left (a := r) ?_ r0
    have : (r - d) * r ≤ (r - d) * ((1 + k) * h) := mul_le_mul_of_nonneg_left (by linarith) ρ0.le
    linarith
  have r4 : v ≤ d + C * m * (r - v) := by
    have : (k - f + C * m * k) * h = (r - v) - f * h + C * m * (r - v) := by rw [eZ]; ring
    linarith [mul_pos f0 h0]
  have mK := mul_nonneg m0 K0.le
  rcases le_total (k - (1 + d)) 0 with u | u
  · rw [max_eq_left u] at hC
    rw [hC] at r4
    have : v - a ≤ d := by linarith
    linarith [mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ h + m * (1 + d)), mul_nonneg (mul_nonneg mK K0.le) (sub_nonneg.2 h1')]
  · rw [max_eq_right u] at hC
    have Ch : C * h ≤ (1 + d) * (1 - h) - (v - a) := by rw [hC]; linarith
    have Z0 : 0 ≤ r - v := by rw [eZ]; positivity
    have i1 := mul_le_mul_of_nonneg_left r4 h0.le
    have i2 : m * ((C * h) * (r - v)) ≤ m * (((1 + d) * (1 - h) - (v - a)) * (1 + d)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul Ch (by linarith) Z0 ((mul_nonneg C0 h0.le).trans Ch)) m0
    linarith [mul_nonneg a0 h0.le, mul_nonneg d0.le mK]

/-! ## The end -/

/-- `d < 3 / 4`. -/
private theorem near_big {d f m w h Z : ℝ} (d0 : 0 < d) (hw : w = 1 - d * f) (m0 : 0 ≤ m) (mw : m < w) (fK : d ≤ f * (1 + d)) (ZK : Z ≤ 1 + d) (h0 : 0 < h) (Zd : 0 < Z - d * h)
    (D : f * (1 + d) ^ 2 * h ≤ (w - m) * (Z - d * h)) (hh : 2 / 3 ≤ h ∨ 1 ≤ d ∧ 3 / 5 ≤ h) : d < 3 / 4 := by
  by_contra! c
  have K0 : 0 < 1 + d := by linarith
  have w1 : (1 + d) * w ≤ 1 + d - d ^ 2 := by rw [hw]; linarith [mul_le_mul_of_nonneg_left fK d0.le]
  have q0 : 0 < 1 + d - d ^ 2 := lt_of_lt_of_le (mul_pos K0 (m0.trans_lt mw)) w1
  have i1 : d * (1 + d) * h ≤ w * (1 + d - d * h) := by
    have k1 := mul_le_mul_of_nonneg_right fK (mul_pos K0 h0).le
    have k2 : (w - m) * (Z - d * h) ≤ w * (1 + d - d * h) := mul_le_mul (by linarith) (by linarith) Zd.le (by linarith)
    linarith
  have i2 : d * (1 + d) ^ 2 * h ≤ (1 + d - d ^ 2) * (1 + d - d * h) := by
    have k1 := mul_le_mul_of_nonneg_right w1 (by linarith : 0 ≤ 1 + d - d * h)
    linarith [mul_le_mul_of_nonneg_left i1 K0.le]
  have s0 : 0 < d * (1 + d) ^ 2 + (1 + d - d ^ 2) * d := by positivity
  rcases hh with hh | ⟨c1, hh⟩
  · have := mul_le_mul_of_nonneg_left hh s0.le
    nlinarith [mul_nonneg d0.le (sub_nonneg.2 c), mul_nonneg (mul_nonneg d0.le d0.le) (sub_nonneg.2 c)]
  · have := mul_le_mul_of_nonneg_left hh s0.le
    nlinarith [mul_nonneg d0.le (sub_nonneg.2 c1), mul_nonneg (mul_nonneg d0.le d0.le) (sub_nonneg.2 c1)]

/-- The bound for `m` and `f` from the rows of `P12` and `P21`. -/
private theorem near_m {d f m w h Z : ℝ} (d0 : 0 < d) (hw : w = 1 - d * f) (f0 : 0 < f) (mw : m < w) (ZK : Z ≤ 1 + d) (hh : 2 / 3 ≤ h)
    (D : f * (1 + d) ^ 2 * h ≤ (w - m) * (Z - d * h)) : m ≤ 1 - f * (d + 2 / 3 * (1 + 5 / 3 * d)) := by
  have i1 := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hh d0.le] : Z - d * h ≤ 1 + d / 3) (sub_pos.2 mw).le
  have i2 := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ f * (1 + d) ^ 2)
  have i3 : 2 / 3 * f * (1 + 5 / 3 * d) ≤ w - m := by
    refine le_of_mul_le_mul_right (a := 1 + d / 3) ?_ (by linarith)
    linarith [mul_nonneg f0.le (sq_nonneg d)]
  rw [hw] at i3; linarith

/-- The case `1 < f`. -/
private theorem near_end_one {d a r f m g h w v : ℝ} (d0 : 0 < d) (hw : w = 1 - d * f) (w0 : 0 < w) (f1 : 1 < f) (m0 : 0 ≤ m) (m1 : m ≤ 1 - f * (d + 2 / 3 * (1 + 5 / 3 * d))) (a0 : 0 ≤ a) (rK : r ≤ 1 + 2 * d)
    (dr : d < r) (v0 : 0 ≤ v) (hv : v ≤ h) (g0 : 0 ≤ g) (up : ((1 + d) * w + d ^ 2) * (g + a) ≤ r - d * (h - v) * (w + d)) (hh : 2 / 3 ≤ h)
    (H : (r - d) * (h + (r - v)) ≤ ((r - v) - f * h + 3 / 5 * m * (r - v)) * g) : False := by
  have d1 : d < 3 / 19 := by
    have := mul_lt_mul_of_pos_right f1 (by linarith : 0 < d + 2 / 3 * (1 + 5 / 3 * d))
    linarith
  have f2 : f ≤ 3 / 2 := by linarith [mul_pos (by linarith : 0 < f) d0]
  have m2 : m ≤ 1 / 3 := by
    have := mul_lt_mul_of_pos_right f1 (by linarith : 0 < d + 2 / 3 * (1 + 5 / 3 * d))
    linarith
  obtain ⟨D, hD⟩ : ∃ D, D = (1 + d) * w + d ^ 2 := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  have D1 : 1 - d * (1 + d) / 2 ≤ D := by rw [hD, hw]; linarith [mul_le_mul_of_nonneg_left f2 (by positivity : 0 ≤ d * (1 + d))]
  rw [← hD] at up
  have r0 : 0 < r := d0.trans dr
  have ρ0 := sub_pos.2 dr
  have up' : D * g ≤ r := by linarith [mul_nonneg D0.le a0, mul_nonneg (mul_nonneg d0.le (sub_nonneg.2 hv)) (by linarith : 0 ≤ w + d)]
  have l0 : 0 < (r - d) * (h + (r - v)) := mul_pos ρ0 (by linarith)
  have Q0 := pos_of_mul_pos_left (l0.trans_le H) g0
  have i1 : D * (r - d) ≤ (r - v) - f * h + 3 / 5 * m * (r - v) := by
    refine le_of_mul_le_mul_left (a := r) ?_ r0
    have k1 := mul_le_mul_of_nonneg_left H D0.le
    have k2 := mul_le_mul_of_nonneg_left up' Q0.le
    have k3 := mul_le_mul_of_nonneg_left (by linarith : r ≤ h + (r - v)) (mul_pos D0 ρ0).le
    linarith
  have i2 : m * (r - v) ≤ 1 / 3 * r := by linarith [mul_le_mul_of_nonneg_right m2 r0.le, mul_nonneg m0 v0]
  have i3 : 2 / 3 ≤ f * h := by linarith [mul_le_mul_of_nonneg_right f1.le (by linarith : 0 ≤ h)]
  have i4 := mul_le_mul_of_nonneg_right D1 ρ0.le
  have i5 : (1 / 5 + d * (1 + d) / 2) * r ≤ (1 / 5 + d * (1 + d) / 2) * (1 + 2 * d) := mul_le_mul_of_nonneg_left rK (by positivity)
  nlinarith [mul_pos d0 d0, mul_pos (mul_pos d0 d0) d0]

/-- The value at the ends: `r₁ = d + ρ₁`, `J = θ r₁`. The bound is linear in `ρ₁` and in `θ`. -/
private theorem near_ends {d f m w ρ₁ θ : ℝ} (d0 : 0 < d) (d1 : d ≤ 3 / 4) (hw : w = 1 - d * f) (f0 : 0 < f) (f1 : f ≤ 1) (fK : d ≤ f * (1 + d)) (m0 : 0 ≤ m)
    (m1 : m ≤ 1 - f * (d + 2 / 3 * (1 + 5 / 3 * d))) (ρ0 : 0 ≤ ρ₁) (ρ1 : ρ₁ ≤ 1) (θ0 : 0 ≤ θ) (θ1 : θ * d ≤ f * (1 + d) - d) :
    (d + ρ₁) * (1 + θ + 3 / 5 * m) - 2 / 3 * (1 + f) < ρ₁ * (((1 + d) * w + d ^ 2) * (1 + θ * (1 + d * (w + d)))) := by
  have m2 : m ≤ 1 - f * (d + 2 / 3) := by linarith [mul_pos f0 d0]
  have v2 : d * (1 + θ + 3 / 5 * m) - 2 / 3 * (1 + f) < 0 := by
    have f2 : f * (6 + 19 * d) ≤ 9 := by linarith
    have k1 := mul_le_mul_of_nonneg_left m2 d0.le
    have k2 : f * (1 / 3 + 3 / 5 * d - 3 / 5 * d ^ 2) + 3 / 5 * d < 2 / 3 := by
      refine lt_of_mul_lt_mul_right (a := 6 + 19 * d) ?_ (by linarith)
      have q0 : 0 ≤ 1 / 3 + 3 / 5 * d - 3 / 5 * d ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left f2 q0
      nlinarith
    linarith
  have D1 : 1 ≤ (1 + d) * w + d ^ 2 := by rw [hw]; linarith [mul_nonneg (by positivity : 0 ≤ d * (1 + d)) (sub_nonneg.2 f1)]
  have v1 : (1 + d) * (1 + θ + 3 / 5 * m) - 2 / 3 * (1 + f) < ((1 + d) * w + d ^ 2) * (1 + θ * (1 + d * (w + d))) := by
    have w1 : 1 ≤ w + d := by rw [hw]; linarith [mul_nonneg d0.le (sub_nonneg.2 f1)]
    have k1 : θ * (1 + d) ≤ ((1 + d) * w + d ^ 2) * (θ * (1 + d * (w + d))) := by
      have a1 : θ * (1 + d) ≤ θ * (1 + d * (w + d)) := mul_le_mul_of_nonneg_left (by linarith [mul_nonneg d0.le (sub_nonneg.2 w1)]) θ0
      have a2 := mul_le_mul_of_nonneg_right D1 ((mul_nonneg θ0 (by linarith)).trans a1)
      linarith
    have k2 : (1 + d) * (1 + 3 / 5 * m) - 2 / 3 * (1 + f) < (1 + d) * w + d ^ 2 := by
      have b1 := mul_le_mul_of_nonneg_left m2 (by linarith : 0 ≤ 1 + d)
      have b2 : 0 ≤ (f * (1 + d) - d) * (2 / 5 * (1 - d)) := mul_nonneg (sub_nonneg.2 fK) (by linarith)
      have b3 : d / 2 ≤ f := by linarith [mul_nonneg f0.le (sub_nonneg.2 (d1.trans (by norm_num : (3 / 4 : ℝ) ≤ 1)))]
      rw [hw]; nlinarith [mul_nonneg d0.le (sub_nonneg.2 d1)]
    linarith
  have a1 := mul_le_mul_of_nonneg_left v1.le ρ0
  have a2 := mul_le_mul_of_nonneg_left v2.le (sub_nonneg.2 ρ1)
  rcases eq_or_lt_of_le ρ0 with q | q
  · rw [← q]; linarith
  · linarith [mul_lt_mul_of_pos_left v1 q]

/-- The case `f ≤ 1`, with `r₁ = max (r - a) d` and `δ = r - r₁`. -/
private theorem near_end_two {d f m w r₁ δ J g h Z : ℝ} (d0 : 0 < d) (d1 : d ≤ 3 / 4) (hw : w = 1 - d * f) (w0 : 0 < w) (f0 : 0 < f) (f1 : f ≤ 1) (fK : d ≤ f * (1 + d)) (m0 : 0 ≤ m)
    (m1 : m ≤ 1 - f * (d + 2 / 3 * (1 + 5 / 3 * d))) (r1 : d ≤ r₁) (rK : r₁ ≤ 1 + d) (δ0 : 0 ≤ δ) (J0 : 0 ≤ J) (g0 : 0 < g)
    (up : ((1 + d) * w + d ^ 2) * g ≤ r₁ - d * J * (w + d)) (hJ : d * J ≤ (r₁ + δ) * (f * (1 + d) - d)) (hh : 2 / 3 ≤ h) (hZ : Z = r₁ + δ + J - h) (Zr : Z ≤ r₁)
    (H : (r₁ + δ - d) * (h + Z) ≤ (Z - f * h + 3 / 5 * m * Z) * g) : False := by
  have r0 : 0 < r₁ := by linarith
  have wd : 0 < w + d := by linarith
  obtain ⟨D, hD⟩ : ∃ D, D = (1 + d) * w + d ^ 2 := ⟨_, rfl⟩
  have D1 : 1 ≤ D := by rw [hD, hw]; linarith [mul_nonneg (by positivity : 0 ≤ d * (1 + d)) (sub_nonneg.2 f1)]
  obtain ⟨j, hj⟩ : ∃ j, j = (f * (1 + d) - d) / d := ⟨_, rfl⟩
  have ej : j * d = f * (1 + d) - d := by rw [hj]; field_simp
  have j0 : 0 ≤ j := by rw [hj]; exact div_nonneg (by linarith) d0.le
  have Jj : J ≤ (r₁ + δ) * j := by
    refine le_of_mul_le_mul_left (a := d) ?_ d0
    rw [← ej] at hJ; linarith
  -- the smaller of `J / r₁` and `j`
  obtain ⟨θ, θ0, θj, θJ, hθ⟩ : ∃ θ, 0 ≤ θ ∧ θ ≤ j ∧ θ * r₁ ≤ J ∧ J ≤ θ * r₁ + δ * θ := by
    rcases le_total (J / r₁) j with u | u
    · have e : J / r₁ * r₁ = J := by field_simp
      exact ⟨J / r₁, by positivity, u, e.le, by linarith [mul_nonneg δ0 (by positivity : 0 ≤ J / r₁)]⟩
    · rw [le_div_iff₀ r0] at u
      exact ⟨j, j0, le_rfl, u, by linarith⟩
  have e := near_ends d0 d1 hw f0 f1 fK m0 m1 (sub_nonneg.2 r1) (by linarith : r₁ - d ≤ 1) θ0 (by linarith [mul_le_mul_of_nonneg_right θj d0.le])
  rw [← hD] at e up
  have q0 : 0 ≤ d * (w + d) := by positivity
  have up1 : D * g ≤ r₁ * (1 - θ * (d * (w + d))) := by linarith [mul_le_mul_of_nonneg_right θJ q0]
  have gr : g ≤ r₁ := by linarith [mul_le_mul_of_nonneg_right D1 g0.le, mul_nonneg J0 q0]
  have i1 : D * (1 + θ * (1 + d * (w + d))) * g ≤ r₁ + θ * r₁ := by
    have k1 := mul_le_mul_of_nonneg_left up1 (by positivity : 0 ≤ 1 + θ * (1 + d * (w + d)))
    have k2 : 0 ≤ r₁ * (θ ^ 2 * (d * (w + d)) * (1 + d * (w + d))) := by positivity
    linarith
  have i2 := mul_lt_mul_of_pos_right e g0
  have i3 := mul_le_mul_of_nonneg_left i1 (sub_nonneg.2 r1)
  have i4 : (r₁ - d) * (r₁ + θ * r₁) ≤ (r₁ - d) * (r₁ + J) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 r1)
  have i5 := mul_le_mul_of_nonneg_right hθ g0.le
  have i6 : 0 ≤ δ * (r₁ + δ + J + (r₁ - d) - g - θ * g) := by
    refine mul_nonneg δ0 ?_
    linarith [mul_le_mul_of_nonneg_left gr θ0]
  have i7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Zr m0) g0.le
  have i8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ 1 + f)) g0.le
  rw [hZ] at H i7
  linarith

/-! ## The contradiction -/

/-- The bounds for the value `T`. -/
private theorem near_values {d f m w T : ℝ} (d0 : 0 < d) (f0 : 0 < f) (hw : w = 1 - d * f) (fK : d ≤ f * (1 + d)) (m0 : 0 ≤ m) (mw : m < w)
    (eT : T * ((1 + d) * w + d ^ 2) = d * ((w - m) + m * (1 - m) * (1 + 2 * d - (1 + d) * w))) :
    (d < 1 → T ≤ 1 / 3) ∧ T ≤ 2 / 5 ∧ (d ≤ 1 / 2 → T ≤ 5 / 18) ∧ (d ≤ 1 → T ≤ 3 / 2 * d) := by
  have K0 : 0 < 1 + d := by linarith
  have w0 : 0 < w := m0.trans_lt mw
  have w1 : w ≤ 1 := by linarith [mul_pos d0 f0]
  have wK : (1 + d) * w ≤ 1 + d - d ^ 2 := by rw [hw]; linarith [mul_le_mul_of_nonneg_left fK d0.le]
  have D0 : 0 < (1 + d) * w + d ^ 2 := by positivity
  have hTκ : ∀ κ, d * ((w - m) + m * (1 - m) * (1 + 2 * d - (1 + d) * w)) ≤ κ * ((1 + d) * w + d ^ 2) → T ≤ κ := fun κ k => by
    rw [← eT] at k; exact le_of_mul_le_mul_right k D0
  have T1 : d < 1 → T ≤ 1 / 3 := fun d1 => hTκ _ (near_value d0 m0 w0.le w1 (by nlinarith) (by linarith) (by nlinarith [sq_nonneg (d - 1)]) (by nlinarith [mul_nonneg w0.le (sq_nonneg (1 - d)), mul_nonneg (sq_nonneg d) (sub_nonneg.2 w1)]))
  refine ⟨T1, ?_, fun d3 => ?_, fun d1 => hTκ _ (near_value_small d0 d1 m0 mw.le w1)⟩
  · rcases lt_or_ge d 1 with u | u
    · linarith [T1 u]
    · have d2 : d < 2 := by nlinarith [mul_pos K0 w0]
      exact hTκ _ (near_value d0 m0 w0.le w1 (by nlinarith [sq_nonneg (d - 1)]) (by linarith) (by nlinarith [sq_nonneg (d - 1)]) (by nlinarith [mul_nonneg w0.le (sq_nonneg (4 * d - 3)), mul_nonneg (sq_nonneg d) (sub_nonneg.2 w1)]))
  · refine hTκ _ (near_value d0 m0 w0.le w1 (by nlinarith) (by linarith) (by nlinarith [sq_nonneg (d - 1)]) ?_)
    refine le_of_mul_le_mul_left (a := 1 + d) ?_ K0
    rcases le_or_gt (13 / 5 * d) 1 with u | u
    · have k1 := mul_nonneg (mul_nonneg w0.le (sub_nonneg.2 u)) K0.le
      have k2 : 0 < d ^ 2 * (1 + d) := by positivity
      linarith
    · have k1 := mul_le_mul_of_nonneg_left wK (by linarith : 0 ≤ 13 / 5 * d - 1)
      have k2 := mul_nonneg (by linarith : 0 ≤ 1 - 2 * d) (by nlinarith : 0 ≤ 1 + 2 / 5 * d - 9 / 5 * d ^ 2)
      linarith

/-- `2 / 3 ≤ h`, or `1 ≤ d` and `3 / 5 ≤ h`. -/
private theorem near_claim {d a b r h v f m g B w z : ℝ} (d0 : 0 < d) (hw : w = 1 - d * f) (a0 : 0 < a) (ad : a ≤ d) (bd : b ≤ d) (av : a < v) (hv : v ≤ h)
    (dr : d < r) (rs : r ≤ 1 + a + b) (f0 : 0 < f) (fK : d ≤ f * (1 + d)) (m0 : 0 ≤ m) (mf : m ≤ f) (mw : m < w) (g0 : 0 ≤ g)
    (up : g = 0 ∨ ((1 + d) * w + d ^ 2) * (g + a) ≤ r - d * (h - v) * (w + d)) (hB : B * (w + d) ≤ d * (1 - m) * ((r - d) * f + g))
    (h3 : f * (1 + d) * ((1 + a) * (1 + a - h) - m * d * B) ≤ (w - m) * (a * (v - a) + d * f * g)) (hz : z * (f * (1 + d)) = w - m) (Zd : d * h ≤ r - v)
    (H : (1 + f) * ((r - d) * (1 + (r - v) / h)) ≤ ((r - v) / h * (1 - m) - f) * ((1 + f) * g + m * (1 - m) * ((r - v) / h - d) * ((r - d) * f + g))) :
    2 / 3 ≤ h ∨ 1 ≤ d ∧ 3 / 5 ≤ h := by
  have K0 : 0 < 1 + d := by linarith
  have w0 : 0 < w := m0.trans_lt mw
  have df := mul_pos d0 f0
  have w1 : w ≤ 1 := by linarith
  have h0 : 0 < h := by linarith
  have wK : (1 + d) * w ≤ 1 + d - d ^ 2 := by rw [hw]; linarith [mul_le_mul_of_nonneg_left fK d0.le]
  obtain ⟨D, hD⟩ : ∃ D, D = (1 + d) * w + d ^ 2 := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  have z0 : 0 ≤ z := nonneg_of_mul_nonneg_left (by rw [hz]; exact sub_nonneg.2 mw.le) (mul_pos f0 K0)
  have zd : z * d ≤ w - m := by rw [← hz]; exact mul_le_mul_of_nonneg_left fK z0
  have zm : z * (m * (1 + d)) ≤ w - m := by rw [← hz]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mf K0.le) z0
  have J0 : 0 ≤ d * (h - v) * (w + d) := mul_nonneg (mul_nonneg d0.le (sub_nonneg.2 hv)) (by linarith)
  obtain ⟨T, hT⟩ : ∃ T, T = d * ((w - m) + m * (1 - m) * (1 + 2 * d - (1 + d) * w)) / D := ⟨_, rfl⟩
  have eT : T * ((1 + d) * w + d ^ 2) = d * ((w - m) + m * (1 - m) * (1 + 2 * d - (1 + d) * w)) := by rw [← hD, hT]; field_simp
  have eT' : T / (1 + d) * (1 + d) = T := by field_simp
  have row : ∀ a', 0 ≤ a' → ((1 + d) * w + d ^ 2) * g ≤ 1 + d + a' → (1 + a) * (1 + a - h) ≤ a * (v - a) * z + T + a * (1 - w) / 4 + a' * (T / (1 + d)) := fun a' a'0 hg =>
    near_row d0 a0.le a'0 f0 w0 hw m0 mw.le (by linarith) (by linarith) eT eT' hg hB hz h3
  obtain ⟨T1, T2, T3, T4⟩ := near_values d0 f0 hw fK m0 mw eT
  by_contra! c
  obtain ⟨c1, c2⟩ := c
  have Th : T < 1 - h := by
    rcases lt_or_ge d 1 with u | u
    · linarith [T1 u]
    · linarith [c2 u]
  rcases lt_or_ge 1 f with f1 | f1
  · have hg : ((1 + d) * w + d ^ 2) * g ≤ 1 + d + a := by
      rcases up with e | e
      · rw [e]; linarith
      · rw [← hD] at e ⊢; linarith [mul_nonneg D0.le a0.le]
    have z1 : z ≤ 1 := by
      refine le_of_mul_le_mul_right (a := f * (1 + d)) ?_ (by positivity)
      rw [hz]; linarith [mul_le_mul_of_nonneg_right f1.le K0.le]
    have T'2 : T / (1 + d) ≤ 2 / 5 := by rw [div_le_iff₀ K0]; linarith
    exact near_claim_one a0 w0.le z0 z1 c1 h0.le (by linarith) Th T'2 (row a a0.le hg)
  have D1 : 1 ≤ D := by rw [hD, hw]; linarith [mul_nonneg (by positivity : 0 ≤ d * (1 + d)) (sub_nonneg.2 f1)]
  have hg : ((1 + d) * w + d ^ 2) * g ≤ 1 + d + 0 := by
    rcases up with e | e
    · rw [e]; linarith
    · rw [← hD] at e ⊢; linarith [mul_le_mul_of_nonneg_right D1 a0.le]
  have E := row 0 le_rfl hg
  rw [zero_mul, add_zero] at E
  rcases le_or_gt (3 / 5) d with d2 | d2
  · have z1 : z ≤ 13 / 10 := by
      refine le_of_mul_le_mul_right (a := d * (1 + d)) ?_ (by positivity)
      linarith [mul_le_mul_of_nonneg_right zd K0.le, mul_nonneg m0 K0.le, mul_nonneg d0.le (sub_nonneg.2 d2)]
    exact near_claim_two a0 w0.le z0 z1 c1 h0.le (by linarith) Th E
  rcases le_or_gt h (1 / 2) with h2 | h2
  · exact near_claim_three a0 d0 (by linarith) ad w1 z0 (by linarith) h2 (by linarith) (T1 (by linarith)) (T4 (by linarith)) E
  have gr : g ≤ r := by
    rcases up with e | e
    · rw [e]; linarith
    · rw [← hD] at e; linarith [mul_le_mul_of_nonneg_right D1 (add_nonneg g0 a0.le)]
  have hc := near_low d0 d2.le dr f0 m0 mf (by rw [← hw]; exact mw.le) g0 gr h2 (by linarith) hv a0.le av.le bd rs Zd H
  rcases le_or_gt d (1 / 2) with d3 | d3
  · exact near_claim_four a0 d0 ad w1 m0 mw.le z0 zd zm h2 c1 (by norm_num) (by linarith [T3 d3]) hc (fun q _ u => near_poly_one d0.le d3 u) E
  · exact near_claim_four (ε := 0) a0 d0 ad w1 m0 mw.le z0 zd zm h2 c1 le_rfl (by linarith [T1 (by linarith)]) hc (fun q q0 _ => by rw [add_zero]; exact near_poly_two d3.le d2.le q0) E

/-- The rows in the letters `f = e / p`, `m = L / p`, `g = max φ 0`, `B = max (b - L) 0 / α` are not all true. -/
private theorem near_false {d a b r h v f m g B w : ℝ} (d0 : 0 < d) (hw : w = 1 - d * f) (a0 : 0 < a) (ad : a ≤ d) (bd : b ≤ d) (av : a < v) (hv : v ≤ h)
    (dr : d < r) (rs : r ≤ 1 + a + b) (f0 : 0 < f) (m0 : 0 ≤ m) (mf : m ≤ f) (mw : m < w) (g0 : 0 ≤ g)
    (hJ : d * (h - v) ≤ r * (f * (1 + d) - d))
    (up : g = 0 ∨ ((1 + d) * w + d ^ 2) * (g + a) ≤ r - d * (h - v) * (w + d)) (hB : B * (w + d) ≤ d * (1 - m) * ((r - d) * f + g))
    (h3 : f * (1 + d) * ((1 + a) * (1 + a - h) - m * d * B) ≤ (w - m) * (a * (v - a) + d * f * g))
    (D : f * (1 + d) ^ 2 * h ≤ (w - m) * (r - v - d * h))
    (H : (1 + f) * ((r - d) * (1 + (r - v) / h)) ≤ ((r - v) / h * (1 - m) - f) * ((1 + f) * g + m * (1 - m) * ((r - v) / h - d) * ((r - d) * f + g))) : False := by
  have K0 : 0 < 1 + d := by linarith
  have h0 : 0 < h := by linarith
  have r0 : 0 < r := d0.trans dr
  have w0 : 0 < w := m0.trans_lt mw
  have fK : d ≤ f * (1 + d) := by
    have := nonneg_of_mul_nonneg_right ((mul_nonneg d0.le (sub_nonneg.2 hv)).trans hJ) r0
    linarith
  have Zd : 0 < r - v - d * h := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) D) (sub_nonneg.2 mw.le)
  have ZK : r - v ≤ 1 + d := by linarith
  have cl := near_claim (z := (w - m) / (f * (1 + d))) d0 hw a0 ad bd av hv dr rs f0 fK m0 mf mw g0 up hB h3 (by field_simp) (by linarith) H
  have d1 := near_big d0 hw m0 mw fK ZK h0 Zd D cl
  have hh : 2 / 3 ≤ h := cl.elim id fun k => absurd k.1 (by linarith)
  have m1 := near_m d0 hw f0 mw ZK hh D
  have m2 : m ≤ 1 - f * (d + 2 / 3) := by linarith [mul_pos f0 d0]
  have R := near_high (sub_pos.2 dr) d0 d1.le f0 fK m0 mf m2 g0 hh ZK (by linarith) H
  have g1 : 0 < g := by
    refine lt_of_le_of_ne g0 fun e => ?_
    rw [← e, mul_zero] at R
    linarith [mul_pos (sub_pos.2 dr) (by linarith [mul_pos d0 h0] : 0 < h + (r - v))]
  have up := up.resolve_left g1.ne'
  rcases lt_or_ge 1 f with f1 | f1
  · exact near_end_one d0 hw w0 f1 m0 m1 a0.le (by linarith) dr (by linarith) hv g0 up hh R
  have D1 : 1 ≤ (1 + d) * w + d ^ 2 := by rw [hw]; linarith [mul_nonneg (by positivity : 0 ≤ d * (1 + d)) (sub_nonneg.2 f1)]
  have k := mul_le_mul_of_nonneg_right D1 a0.le
  have J0 := sub_nonneg.2 hv
  rcases le_total d (r - a) with u | u
  · exact near_end_two (r₁ := r - a) (δ := a) (J := h - v) (Z := r - v) d0 d1.le hw w0 f0 f1 fK m0 m1 u (by linarith) a0.le J0 g1 (by linarith) (by rw [sub_add_cancel]; exact hJ) hh (by ring) (by linarith) (by rw [sub_add_cancel]; exact R)
  · exact near_end_two (r₁ := d) (δ := r - d) (J := h - v) (Z := r - v) d0 d1.le hw w0 f0 f1 fK m0 m1 le_rfl (by linarith) (by linarith) J0 g1 (by linarith) (by rw [add_sub_cancel]; exact hJ) hh (by ring) (by linarith) (by rw [add_sub_cancel]; exact R)

/-! ## The second product -/

/-- The second product in lengths with `x + y - 1 = 1`: here `x = 1 + b`, `y = 1 + a`, `s = 1 + a + b - v`. -/
private theorem near_scaled {d a b p r e L h v t W α : ℝ} (d0 : 0 < d) (a0 : 0 < a) (b0 : 0 ≤ b) (ad : a ≤ d) (bd : b ≤ d) (α0 : 0 < α) (α1 : α ≤ 1)
    (hp : p = d + α * (r - d)) (dr : d < r) (rs : r ≤ 1 + a + b) (av : a < v) (vr : v < r) (hv : v ≤ h) (hR : h ≤ 1 + a) (L0 : 0 ≤ L) (e0 : 0 < e) (eL : L ≤ e) (t0 : 0 < t) (W0 : 0 < W)
    (P12 : e * (d + 1) ≤ t * ((p - L) - d * e)) (P21 : (t * h + v) * (d + 1) ≤ r - d * (h - v))
    (P10 : e * (h + (r - v)) ≤ W * ((p - L) * (r - v) - e * h)) (S2 : t * (1 + a) * (1 + a - h) - a * (v - a) ≤ W * d * (r - d))
    (nh : (1 + a + b - v) * ((1 + b - e) - α * (v - a)) ≤ t * h * (b - L + α * (1 + a - h))) :
    0 < W * p * (p - d) - e * (1 + b - e) - t * L * (b - L) := by
  by_contra! E
  have h0 : 0 < h := by linarith
  have ρ0 := sub_pos.2 dr
  have αρ := mul_pos α0 ρ0
  have p0 : 0 < p := by rw [hp]; linarith
  have K0 : 0 < 1 + d := by linarith
  obtain ⟨f, hf⟩ : ∃ f, f = e / p := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = L / p := ⟨_, rfl⟩
  have ef : e = f * p := by rw [hf]; field_simp
  have em : L = m * p := by rw [hm]; field_simp
  have f0 : 0 < f := by rw [hf]; positivity
  have m0 : 0 ≤ m := by rw [hm]; positivity
  have mf : m ≤ f := by rw [hm, hf]; exact div_le_div_of_nonneg_right eL p0.le
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - d * f := ⟨_, rfl⟩
  have r12 : f * (1 + d) ≤ t * (w - m) := by
    refine le_of_mul_le_mul_right (a := p) ?_ p0
    rw [ef, em] at P12; rw [hw]; linarith
  have mw : m < w := sub_pos.1 (pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) r12) t0.le)
  have w0 : 0 < w := m0.trans_lt mw
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = (1 + b - e) / α := ⟨_, rfl⟩
  have eφ : 1 + b - e = α * φ := by rw [hφ]; field_simp
  have eQ : α * ((r - d) * f + φ) = w + b := by
    have : α * (r - d) = p - d := by linarith
    calc α * ((r - d) * f + φ) = α * (r - d) * f + α * φ := by ring
      _ = w + b := by rw [this, ← eφ, hw, ef]; ring
  obtain ⟨U, lo⟩ := near_upper d0 b0 bd w0 hw α0 α1 eQ (by linarith) rfl rs h0.le hv hR (mul_pos t0 h0).le (by linarith) L0 (by rw [eφ] at nh; linarith)
  have hJ := near_J d0 w0 hw rs U lo
  obtain ⟨g, hg⟩ : ∃ g, g = max φ 0 := ⟨_, rfl⟩
  have g0 : 0 ≤ g := hg ▸ le_max_right _ _
  have φg : φ ≤ g := hg ▸ le_max_left _ _
  have up : g = 0 ∨ ((1 + d) * w + d ^ 2) * (g + a) ≤ r - d * (h - v) * (w + d) := by
    rcases le_total φ 0 with u | u
    · exact .inl (by rw [hg, max_eq_right u])
    · exact .inr (by rw [hg, max_eq_left u]; exact U)
  obtain ⟨B, hBd⟩ : ∃ B, B = max (b - L) 0 / α := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hBd]; exact div_nonneg (le_max_right _ _) α0.le
  have Bb : b - L ≤ α * B := by rw [hBd, mul_div_cancel₀ _ α0.ne']; exact le_max_left _ _
  have m1 : m ≤ 1 := by linarith [mul_pos d0 f0]
  have hB : B * (w + d) ≤ d * (1 - m) * ((r - d) * f + g) := by
    have n0 : 0 ≤ d * (1 - m) := mul_nonneg d0.le (sub_nonneg.2 m1)
    rcases le_total (b - L) 0 with u | u
    · rw [hBd, max_eq_right u, zero_div, zero_mul]; exact mul_nonneg n0 (by positivity)
    · refine le_trans (le_of_mul_le_mul_left (a := α) ?_ α0) (mul_le_mul_of_nonneg_left (by linarith : (r - d) * f + φ ≤ (r - d) * f + g) n0)
      have k := near_b w0.le d0.le m0 bd (by rw [hp]; linarith) em eQ
      have k1 : α * B = b - L := by rw [hBd, max_eq_left u, mul_div_cancel₀ _ α0.ne']
      rw [← mul_assoc, k1]; linarith
  -- the failure, divided by `p α`
  have E' : W * (r - d) ≤ f * g + t * m * B := by
    refine le_of_mul_le_mul_left (a := p * α) ?_ (by positivity)
    have k1 := mul_le_mul_of_nonneg_left φg (mul_pos (mul_pos f0 p0) α0).le
    have k2 := mul_le_mul_of_nonneg_left Bb (mul_nonneg t0.le (mul_nonneg m0 p0.le))
    have k3 : W * p * (p - d) = p * α * (W * (r - d)) := by
      have : p - d = α * (r - d) := by linarith
      rw [this]; ring
    rw [k3, eφ, em, ef] at E
    rw [em] at k2
    linarith
  have tB := mul_nonneg t0.le B0
  have h3 : f * (1 + d) * ((1 + a) * (1 + a - h) - m * d * B) ≤ (w - m) * (a * (v - a) + d * f * g) := by
    have k1 : t * ((1 + a) * (1 + a - h) - m * d * B) ≤ a * (v - a) + d * f * g := by linarith [mul_le_mul_of_nonneg_left E' d0.le]
    have N0 : 0 ≤ a * (v - a) + d * f * g := add_nonneg (mul_nonneg a0.le (by linarith)) (by positivity)
    have wm := sub_nonneg.2 mw.le
    rcases le_total ((1 + a) * (1 + a - h) - m * d * B) 0 with u | u
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) u).trans (mul_nonneg wm N0)
    · linarith [mul_le_mul_of_nonneg_right r12 u, mul_le_mul_of_nonneg_left k1 wm]
  have th : t * h * (1 + d) ≤ r - v - d * h := by linarith
  have D : f * (1 + d) ^ 2 * h ≤ (w - m) * (r - v - d * h) := by
    linarith [mul_le_mul_of_nonneg_right r12 (mul_pos h0 K0).le, mul_le_mul_of_nonneg_left th (sub_nonneg.2 mw.le)]
  have fK : d ≤ f * (1 + d) := by
    have := nonneg_of_mul_nonneg_right ((mul_nonneg d0.le (sub_nonneg.2 hv)).trans hJ) (d0.trans dr)
    linarith
  obtain ⟨k, hk⟩ : ∃ k, k = (r - v) / h := ⟨_, rfl⟩
  have eZ : r - v = k * h := by rw [hk]; field_simp
  have H : (1 + f) * ((r - d) * (1 + k)) ≤ (k * (1 - m) - f) * ((1 + f) * g + m * (1 - m) * (k - d) * ((r - d) * f + g)) := by
    have k1 : f * (1 + k) ≤ W * (k * (1 - m) - f) := by
      refine le_of_mul_le_mul_right (a := p * h) ?_ (by positivity)
      rw [ef, em, eZ] at P10; linarith
    have k0 : 0 < 1 + k := by rw [hk]; linarith [div_pos (sub_pos.2 vr) h0]
    have A0 : 0 < k * (1 - m) - f := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos f0 k0) k1) W0.le
    have tk : t * (1 + d) ≤ k - d := by
      refine le_of_mul_le_mul_right (a := h) ?_ h0
      rw [eZ] at th; linarith
    have wd : 0 < w + d := by linarith
    have q : d * (1 + f) ≤ f * (1 + d) * (w + d) := by
      have k2 := mul_nonneg (sub_nonneg.2 fK) w0.le
      have k3 : f * (1 + d) * (w + d) - d * (1 + f) = (f * (1 + d) - d) * w := by rw [hw]; ring
      linarith
    obtain ⟨S, hS⟩ : ∃ S, S = (1 - m) * ((r - d) * f + g) := ⟨_, rfl⟩
    have S0 : 0 ≤ S := by rw [hS]; exact mul_nonneg (sub_nonneg.2 m1) (by positivity)
    have hB2 : B * (w + d) ≤ d * S := by rw [hS]; linarith
    have tB' : (1 + f) * (t * B) ≤ f * ((k - d) * S) := by
      refine le_of_mul_le_mul_left (a := (1 + d) * (w + d)) ?_ (by positivity)
      have l1 := mul_le_mul_of_nonneg_left hB2 (mul_pos (mul_pos (by linarith : 0 < 1 + f) t0) K0).le
      have l2 := mul_le_mul_of_nonneg_right tk (mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 + f) d0.le) S0)
      have kd : 0 ≤ k - d := (mul_pos t0 K0).le.trans tk
      have l3 := mul_le_mul_of_nonneg_right q (mul_nonneg kd S0)
      linarith
    refine le_of_mul_le_mul_left (a := f) ?_ f0
    have l1 := mul_le_mul_of_nonneg_right k1 (mul_pos (by linarith : 0 < 1 + f) ρ0).le
    have l2 := mul_le_mul_of_nonneg_left E' (mul_pos A0 (by linarith : 0 < 1 + f)).le
    have l3 := mul_le_mul_of_nonneg_left tB' (mul_nonneg A0.le m0)
    rw [hS] at l3
    linarith
  rw [hk] at H
  exact near_false d0 hw a0 ad bd av hv dr rs f0 m0 mf mw g0 hJ up hB h3 D H

/-- The same with the length `X = x + y - 1` free. -/
theorem near_lengths {X d a b p r e L h v t W : ℝ} (X0 : 0 < X) (d0 : 0 < d) (a0 : 0 < a) (b0 : 0 ≤ b) (ad : a ≤ d) (bd : b ≤ d) (dp : d < p) (pr : p ≤ r)
    (rs : r ≤ X + a + b) (av : a < v) (vr : v < r) (hv : v ≤ h) (hR : h ≤ X + a) (L0 : 0 ≤ L) (e0 : 0 < e) (eL : L ≤ e) (t0 : 0 < t) (W0 : 0 < W)
    (P12 : e * (d + X) ≤ t * (X * (p - L) - d * e)) (P21 : (t * h + v) * (d + X) ≤ r * X - d * (h - v))
    (P10 : e * (h + (r - v)) ≤ W * ((p - L) * (r - v) - e * h)) (S2 : t * (X + a) * (X + a - h) - a * (v - a) ≤ W * d * (r - d))
    (nh : (X + a + b - v) * ((r - d) * (X + b - e) - (p - d) * (v - a)) ≤ t * h * ((r - d) * (b - L) + (p - d) * (X + a - h))) :
    0 < W * p * (p - d) - e * (X + b - e) - t * L * (b - L) := by
  have sc : ∀ u : ℝ, ∃ u', u = X * u' := fun u => ⟨u / X, by field_simp⟩
  obtain ⟨d, rfl⟩ := sc d
  obtain ⟨a, rfl⟩ := sc a
  obtain ⟨b, rfl⟩ := sc b
  obtain ⟨p, rfl⟩ := sc p
  obtain ⟨r, rfl⟩ := sc r
  obtain ⟨e, rfl⟩ := sc e
  obtain ⟨L, rfl⟩ := sc L
  obtain ⟨h, rfl⟩ := sc h
  obtain ⟨v, rfl⟩ := sc v
  have dp' := lt_of_mul_lt_mul_left dp X0.le
  have pr' := le_of_mul_le_mul_left pr X0
  have dr := sub_pos.2 (dp'.trans_le pr')
  have X2 : 0 < X ^ 2 := by positivity
  obtain ⟨α, hα⟩ : ∃ α, α = (p - d) / (r - d) := ⟨_, rfl⟩
  have eα : p - d = α * (r - d) := by rw [hα]; field_simp
  have k := near_scaled (d := d) (a := a) (b := b) (p := p) (r := r) (e := e) (L := L) (h := h) (v := v) (t := t) (W := W) (α := α)
    (pos_of_mul_pos_right d0 X0.le) (pos_of_mul_pos_right a0 X0.le) (nonneg_of_mul_nonneg_right b0 X0) (le_of_mul_le_mul_left ad X0) (le_of_mul_le_mul_left bd X0)
    (by rw [hα]; exact div_pos (sub_pos.2 dp') dr) (by rw [hα, div_le_one dr]; linarith) (by linarith) (sub_pos.1 dr)
    (le_of_mul_le_mul_left (by linarith) X0) (lt_of_mul_lt_mul_left av X0.le) (lt_of_mul_lt_mul_left vr X0.le) (le_of_mul_le_mul_left hv X0)
    (le_of_mul_le_mul_left (by linarith) X0) (nonneg_of_mul_nonneg_right L0 X0) (pos_of_mul_pos_right e0 X0.le) (le_of_mul_le_mul_left eL X0) t0 W0
    (le_of_mul_le_mul_left (by linarith) X2) (le_of_mul_le_mul_left (by linarith) X2) (le_of_mul_le_mul_left (by linarith) X2) (le_of_mul_le_mul_left (by linarith) X2)
    (by
      refine le_of_mul_le_mul_left (a := X ^ 3 * (r - d)) ?_ (by positivity)
      have e1 : X * p - X * d = X * (α * (r - d)) := by rw [← eα]; ring
      rw [e1] at nh
      linarith)
  linarith [mul_pos X2 k]

/-- An instance of the hypotheses of `near_lengths`. -/
example : ∃ X d a b p r e L h v t W : ℝ, (0 < X ∧ 0 < d ∧ 0 < a ∧ 0 ≤ b ∧ a ≤ d ∧ b ≤ d ∧ d < p ∧ p ≤ r ∧
    r ≤ X + a + b ∧ a < v ∧ v < r ∧ v ≤ h ∧ h ≤ X + a ∧ 0 ≤ L ∧ 0 < e ∧ L ≤ e ∧ 0 < t ∧ 0 < W) ∧
    e * (d + X) ≤ t * (X * (p - L) - d * e) ∧ (t * h + v) * (d + X) ≤ r * X - d * (h - v) ∧
    e * (h + (r - v)) ≤ W * ((p - L) * (r - v) - e * h) ∧ t * (X + a) * (X + a - h) - a * (v - a) ≤ W * d * (r - d) ∧
    (X + a + b - v) * ((r - d) * (X + b - e) - (p - d) * (v - a)) ≤ t * h * ((r - d) * (b - L) + (p - d) * (X + a - h)) :=
  ⟨1, 1 / 10, 1 / 100, 1 / 100, 1, 1, 4 / 5, 1 / 100, 1 / 5, 1 / 50, 3, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end MinimalityExtra.NonpositiveProduct.Numbers
