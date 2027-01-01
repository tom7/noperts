module

public import MinimalityExtra.LongSideNumbers

/-!
# A base with a side of six heights: the inequalities

Inequalities between real numbers, without geometry. They are used for the solid that is an octahedron with one capped face, with
a base that has a side of at least six times the height of the tip.

- `numbers`, `numbers_scaled`: the main result.
-/

@[expose] public section

namespace MinimalityExtra.SideOfBase

open LongSide

section

variable {p q r u v w y s t : ℝ}

/-- The third inequality, from a bound for the altitude. -/
theorem altitude_lt (p0 : 0 < p) (y0 : 0 ≤ y) (s0 : 0 < s) (t1 : 1 < t) (ht : t ^ 2 = 1 + p ^ 2 * y) (h : 2 * s < p * (s ^ 2 - y)) :
    p * y < s * (t - 1) := by
  have h1 : 2 < p * s := by
    refine lt_of_mul_lt_mul_right ?_ s0.le
    linarith [mul_nonneg p0.le y0]
  have h2 : t < p * s - 1 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    rw [ht]
    linarith [mul_lt_mul_of_pos_left h p0]
  refine lt_of_mul_lt_mul_left ?_ p0.le
  linarith [mul_lt_mul_of_pos_left h2 (sub_pos.2 t1)]

/-- The square of the altitude is at least `4 - 16 / S₀`. -/
theorem altitude_ge {S₀ : ℝ} (S0 : 8 ≤ S₀) (v0 : 0 < v) (vw : v ≤ w) (u0 : 0 < u) (hS : S₀ ≤ v + w) (N : 4 ≤ u + v)
    (hy : y * (v + w) = u * v + v * w + w * u) : 4 - 16 / S₀ ≤ y := by
  have S1 : 0 < v + w := by linarith
  have h : 16 ≤ 16 / S₀ * (v + w) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  refine le_of_mul_le_mul_right ?_ S1
  rw [hy]
  rcases le_total v 4 with c | c
  · nlinarith [mul_nonneg (sub_nonneg.2 N) S1.le, mul_nonneg v0.le (sub_nonneg.2 c)]
  · nlinarith [mul_nonneg (sub_nonneg.2 c) (show 0 ≤ w - 4 by linarith), mul_pos u0 S1]

/-- An upper bound for the square of the altitude. -/
theorem altitude_le {m S₀ M : ℝ} (M0 : 0 < M) (S0 : 0 < S₀) (sum : p + q + r = 1) (v0 : 0 < v) (w0 : 0 < w) (y0 : 0 ≤ y)
    (hy : y * (v + w) = u * v + v * w + w * u) (uy : u ≤ y)
    (Rj : p * q * (u * v + v * w + w * u) ≤ u + w) (Rk : p * r * (u * v + v * w + w * u) ≤ u + v) (hS : S₀ ≤ v + w) (hm : m ≤ p * (1 - p))
    (h : 1 ≤ (m - 2 / S₀) * M) : y ≤ M := by
  have k : 2 * u ≤ 2 / S₀ * y * (v + w) := by
    have h1 : 2 ≤ 2 / S₀ * (v + w) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ S0]
      linarith
    linarith [mul_le_mul_of_nonneg_right h1 y0]
  have a := squeeze sum v0 w0 hy Rj Rk k
  have b := mul_le_mul_of_nonneg_right hm y0
  have c : 0 < m - 2 / S₀ := pos_of_mul_pos_left (by linarith) M0.le
  exact le_of_mul_le_mul_left (by linarith) c

/-- The corner with the largest piercing number does not have the largest product. -/
theorem first_lt (p3 : 1 / 3 ≤ p) (q0 : 0 < q) (r0 : 0 < r) (qp : q ≤ p) (rp : r ≤ p) (sum : p + q + r = 1) (u0 : 0 < u) (v0 : 0 < v) (w0 : 0 < w)
    (cube : p ^ 3 * u ≤ 1) (Ni : 1 + p ^ 2 * u ≤ q * (1 - q) * v + r * (1 - r) * w)
    (Rj : p * q * (u * v + v * w + w * u) ≤ u + w) (Rk : p * r * (u * v + v * w + w * u) ≤ u + v) : u < 18 := by
  by_contra! c
  have p4 : p ≤ 0.382 := by
    by_contra! d
    have h := pow_le_pow_left₀ (by norm_num) d.le 3
    linarith [mul_le_mul h c (by norm_num) (by positivity)]
  have x : 2 / 9 ≤ p * (1 - p) := by nlinarith
  have S12 : v + w ≤ 12 := by
    by_contra! d
    have e : p * (1 - p) * (u * (v + w) + v * w) ≤ 2 * u + (v + w) := by
      have : p * (1 - p) * (u * (v + w) + v * w) = p * q * (u * v + v * w + w * u) + p * r * (u * v + v * w + w * u) := by
        rw [show 1 - p = q + r by linarith]; ring
      rw [this]; linarith
    have f := mul_le_mul_of_nonneg_right x (show 0 ≤ u * (v + w) + v * w by positivity)
    nlinarith [mul_pos v0 w0, mul_nonneg (sub_nonneg.2 c) (sub_pos.2 d).le]
  have q1 : q * (1 - q) ≤ 0.2361 := by nlinarith
  have r1 : r * (1 - r) ≤ 0.2361 := by nlinarith
  have p2 : 1 / 9 ≤ p ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right q1 v0.le, mul_le_mul_of_nonneg_right r1 w0.le, mul_le_mul p2 c (by norm_num) (by positivity)]

/-- The three inequalities for the case that the largest number is less than `0.6`. -/
theorem numbers_small (p3 : 0.436 ≤ p) (p6 : p ≤ 0.6) (r0 : 0 < r) (sum : p + q + r = 1) (u0 : 0 < u) (v0 : 0 < v) (w0 : 0 < w) (vw : v ≤ w)
    (w18 : 18 ≤ w) (a : p * q * v ≤ 1) (b : p * r * w ≤ 1) (qp : q ≤ p) (cube : p ^ 3 * u ≤ 1) (long : 36 ≤ v + w ∨ 36 ≤ u + w ∨ 36 ≤ u + v) (N : 4 ≤ u + v)
    (Rj : p * q * (u * v + v * w + w * u) ≤ u + w) (Rk : p * r * (u * v + v * w + w * u) ≤ u + v)
    (hy : y * (v + w) = u * v + v * w + w * u) (s0 : 0 < s) (hs : s ^ 2 = v + w) (t0 : 0 ≤ t) (ht : t ^ 2 = 1 + p ^ 2 * y) :
    t ^ 2 < s * (t - 1) ∧ p * y < s * (t - 1) := by
  have p0 : 0 < p := by linarith
  have uy := le_alt v0 w0 hy
  have y0 : 0 < y := u0.trans_le uy
  have pp : 0.24 ≤ p * (1 - p) := by nlinarith
  have S : 36 - u ≤ v + w := by rcases long with h | h | h <;> linarith
  have u1 : u ≤ 12.1 := by
    have h := pow_le_pow_left₀ (by norm_num) p3 3
    linarith [mul_le_mul_of_nonneg_right h u0.le]
  have y1 : y ≤ 6.41 := altitude_le (m := 0.24) (S₀ := 23.9) (by norm_num) (by norm_num) sum v0 w0 y0.le hy uy Rj Rk (by linarith) pp (by norm_num)
  have y2 : y ≤ 5.81 := altitude_le (m := 0.24) (S₀ := 29.59) (by norm_num) (by norm_num) sum v0 w0 y0.le hy uy Rj Rk (by linarith) pp (by norm_num)
  have y3 : y ≤ 5.76 := altitude_le (m := 0.24) (S₀ := 30.19) (by norm_num) (by norm_num) sum v0 w0 y0.le hy uy Rj Rk (by linarith) pp (by norm_num)
  have v1 : v ≤ 5.5 := by
    have h1 : p * r ≤ 1 / 18 := by linarith [mul_le_mul_of_nonneg_left w18 (mul_pos p0 r0).le]
    have h2 : 0.184 ≤ p * q := by
      have : p * q = p * (1 - p) - p * r := by rw [show q = 1 - p - r by linarith]; ring
      rw [this]; linarith
    linarith [mul_le_mul_of_nonneg_right h2 v0.le]
  have w1 : 30.24 ≤ w := by rcases long with h | h | h <;> linarith
  have p4 : 0.4643 ≤ p := by
    by_contra! c
    have h1 := mul_le_mul_of_nonneg_left (show 1 - 2 * p ≤ r by linarith) p0.le
    have h2 := mul_le_mul_of_nonneg_left w1 (mul_pos p0 r0).le
    linarith only [c, h1, h2, b, mul_nonneg (sub_nonneg.2 p3) (sub_nonneg.2 c.le)]
  have S1 : 30.24 ≤ v + w := by linarith
  have y4 := altitude_ge (by norm_num) v0 vw u0 S1 N hy
  have y5 : 3.47 ≤ y := le_trans (by norm_num) y4
  have s1 : 5.499 ≤ s := le_of_sq_le_sq (by rw [hs]; linarith only [S1]) s0.le
  have t1 : 1.322 ≤ t := by
    have h := mul_le_mul (pow_le_pow_left₀ (by norm_num) p4 2) y5 (by norm_num) (by positivity)
    exact le_of_sq_le_sq (by rw [ht]; linarith only [h]) t0
  have t2 : t ≤ 2.1 := by
    have h := mul_le_mul (pow_le_pow_left₀ p0.le p6 2) y3 y0.le (by positivity)
    exact le_of_sq_le_sq (by rw [ht]; linarith only [h]) (by norm_num)
  refine ⟨?_, altitude_lt p0 y0.le s0 (by linarith) ht ?_⟩
  · linarith [mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 t2), mul_le_mul_of_nonneg_right s1 (show 0 ≤ t - 1 by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.2 p4) (show 0 ≤ s ^ 2 - y by rw [hs]; linarith), mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 s1)]

/-- The case that the largest number is between `0.6` and `0.7`. -/
theorem numbers_middle (p6 : 0.6 ≤ p) (p7 : p ≤ 0.7) (sum : p + q + r = 1) (u0 : 0 < u) (v0 : 0 < v) (w0 : 0 < w) (vw : v ≤ w)
    (cube : p ^ 3 * u ≤ 1) (S : 36 - u ≤ v + w) (N : 4 ≤ u + v)
    (Rj : p * q * (u * v + v * w + w * u) ≤ u + w) (Rk : p * r * (u * v + v * w + w * u) ≤ u + v)
    (hy : y * (v + w) = u * v + v * w + w * u) (s0 : 0 < s) (hs : s ^ 2 = v + w) (t0 : 0 ≤ t) (ht : t ^ 2 = 1 + p ^ 2 * y) :
    t ^ 2 < s * (t - 1) ∧ p * y < s * (t - 1) := by
  have p0 : 0 < p := by linarith
  have uy := le_alt v0 w0 hy
  have y0 : 0 < y := u0.trans_le uy
  have pp : 0.21 ≤ p * (1 - p) := by nlinarith
  have u1 : u ≤ 4.64 := by
    have h := pow_le_pow_left₀ (by norm_num) p6 3
    linarith [mul_le_mul_of_nonneg_right h u0.le]
  have S1 : 31.36 ≤ v + w := by linarith
  have y1 : y ≤ 6.85 := altitude_le (m := 0.21) (S₀ := 31.36) (by norm_num) (by norm_num) sum v0 w0 y0.le hy uy Rj Rk S1 pp (by norm_num)
  have y5 : 3.48 ≤ y := le_trans (by norm_num) (altitude_ge (by norm_num) v0 vw u0 S1 N hy)
  have s1 : 5.6 ≤ s := le_of_sq_le_sq (by rw [hs]; linarith only [S1]) s0.le
  have t1 : 1.5 ≤ t := by
    have h := mul_le_mul (pow_le_pow_left₀ (by norm_num) p6 2) y5 (by norm_num) (by positivity)
    exact le_of_sq_le_sq (by rw [ht]; linarith only [h]) t0
  have t2 : t ≤ 2.1 := by
    have h := mul_le_mul (pow_le_pow_left₀ p0.le p7 2) y1 y0.le (by positivity)
    exact le_of_sq_le_sq (by rw [ht]; linarith only [h]) (by norm_num)
  refine ⟨?_, altitude_lt p0 y0.le s0 (by linarith) ht ?_⟩
  · linarith [mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 t2), mul_le_mul_of_nonneg_right s1 (show 0 ≤ t - 1 by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.2 p6) (show 0 ≤ s ^ 2 - y by rw [hs]; linarith), mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 s1)]

/-- The case that the largest number is at least `0.7`. -/
theorem numbers_large (p7 : 0.7 ≤ p) (p1 : p ≤ 1) (u0 : 0 < u) (v0 : 0 < v) (w0 : 0 < w) (vw : v ≤ w)
    (cube : p ^ 3 * u ≤ 1) (S : 36 - u ≤ v + w) (N : 4 ≤ u + v)
    (hy : y * (v + w) = u * v + v * w + w * u) (s0 : 0 < s) (hs : s ^ 2 = v + w) (t0 : 0 ≤ t) (ht : t ^ 2 = 1 + p ^ 2 * y) :
    t ^ 2 < s * (t - 1) ∧ p * y < s * (t - 1) := by
  have p0 : 0 < p := by linarith
  have uy := le_alt v0 w0 hy
  have y0 : 0 < y := u0.trans_le uy
  have u1 : u ≤ 2.92 := by
    have h := pow_le_pow_left₀ (by norm_num) p7 3
    linarith [mul_le_mul_of_nonneg_right h u0.le]
  have S1 : 33.08 ≤ v + w := by linarith
  have y1 : y ≤ 2.92 + s ^ 2 / 4 := by rw [hs]; linarith [alt_le v0 w0 hy]
  have y5 : 3.51 ≤ y := le_trans (by norm_num) (altitude_ge (by norm_num) v0 vw u0 S1 N hy)
  have s1 : 5.75 ≤ s := le_of_sq_le_sq (by rw [hs]; linarith only [S1]) s0.le
  have t1 : 1.64 ≤ t := by
    have h := mul_le_mul (pow_le_pow_left₀ (by norm_num) p7 2) y5 (by norm_num) (by positivity)
    exact le_of_sq_le_sq (by rw [ht]; linarith only [h]) t0
  have t2 : t ≤ s / 2 + 0.62 := by
    by_contra! c
    have h := mul_le_mul_of_nonneg_right (pow_le_one₀ p0.le p1 : p ^ 2 ≤ 1) y0.le
    have k := mul_self_lt_mul_self (by linarith) c
    linarith
  refine ⟨?_, altitude_lt p0 y0.le s0 (by linarith) ht ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 t2), mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 s1)]
  · have h := mul_le_mul_of_nonneg_right p7 (show 0 ≤ s ^ 2 - y by nlinarith)
    nlinarith [mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 s1)]

/-- **The inequalities for a base with a side of six heights.** The numbers `p`, `q`, `r` are positive with sum `1`, and `p` is the largest one. The
numbers `u`, `v`, `w` are positive with `v ≤ w` (the products of the sides at the three corners of the base), and one of the three sums of two of them (the
squared sides) is at least `36`. The number `y` is the square of the altitude on the side with the square `v + w`. -/
theorem numbers (q0 : 0 < q) (r0 : 0 < r) (qp : q ≤ p) (rp : r ≤ p) (sum : p + q + r = 1) (u0 : 0 < u) (v0 : 0 < v) (w0 : 0 < w) (vw : v ≤ w)
    (Rj : p * q * (u * v + v * w + w * u) ≤ u + w) (Rk : p * r * (u * v + v * w + w * u) ≤ u + v)
    (Ni : 1 + p ^ 2 * u ≤ q * (1 - q) * v + r * (1 - r) * w) (Nk : 1 + r ^ 2 * w ≤ p * (1 - p) * u + q * (1 - q) * v)
    (long : 36 ≤ v + w ∨ 36 ≤ u + w ∨ 36 ≤ u + v)
    (hy : y * (v + w) = u * v + v * w + w * u) (s0 : 0 < s) (hs : s ^ 2 = v + w) (t0 : 0 ≤ t) (ht : t ^ 2 = 1 + p ^ 2 * y) :
    s ≤ p * w ∧ t ^ 2 < s * (t - 1) ∧ p * y < s * (t - 1) := by
  have p0 : 0 < p := by linarith
  have a := entry_le u0 w0 (mul_pos p0 q0) Rj
  have b := entry_le u0 v0 (mul_pos p0 r0) (by linarith : p * r * (u * w + w * v + v * u) ≤ u + v)
  have cube := cube_le p0 q0 r0 sum a b Ni
  have p3 : 1 / 3 ≤ p := by linarith
  have u18 := first_lt p3 q0 r0 qp rp sum u0 v0 w0 cube Ni Rj Rk
  have w18 : 18 ≤ w := by rcases long with h | h | h <;> linarith
  have S : 36 - u ≤ v + w := by rcases long with h | h | h <;> linarith
  have N : 4 ≤ u + v := by linarith [sum_ge u0 v0 Nk, show 0 ≤ r ^ 2 * w by positivity]
  have p4 : 0.436 ≤ p := by
    by_contra! c
    have h1 := mul_le_mul_of_nonneg_left (show 1 - 2 * p ≤ r by linarith) p0.le
    have h2 := mul_le_mul_of_nonneg_left w18 (mul_pos p0 r0).le
    linarith [mul_nonneg (sub_nonneg.2 p3) (sub_nonneg.2 c.le)]
  refine ⟨?_, ?_⟩
  · refine le_of_sq_le_sq ?_ (by positivity)
    have h1 : 0.19 ≤ p ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg w)
    rw [hs, mul_pow]
    nlinarith
  · rcases le_total p 0.6 with c | c
    · exact numbers_small p4 c r0 sum u0 v0 w0 vw w18 a b qp cube long N Rj Rk hy s0 hs t0 ht
    rcases le_total p 0.7 with d | d
    · exact numbers_middle c d sum u0 v0 w0 vw cube S N Rj Rk hy s0 hs t0 ht
    · exact numbers_large d (by linarith) u0 v0 w0 vw cube S N hy s0 hs t0 ht

/-- The same with a unit of length `W`. -/
theorem numbers_scaled {W : ℝ} (W0 : 0 < W) (q0 : 0 < q) (r0 : 0 < r) (qp : q ≤ p) (rp : r ≤ p) (sum : p + q + r = 1) (u0 : 0 < u) (v0 : 0 < v) (w0 : 0 < w)
    (vw : v ≤ w) (Rj : p * q * (u * v + v * w + w * u) ≤ W ^ 2 * (w + u)) (Rk : p * r * (u * v + v * w + w * u) ≤ W ^ 2 * (v + u))
    (Ni : W ^ 2 + p ^ 2 * u ≤ q * (1 - q) * v + r * (1 - r) * w) (Nk : W ^ 2 + r ^ 2 * w ≤ p * (1 - p) * u + q * (1 - q) * v)
    (long : 36 * W ^ 2 ≤ v + w ∨ 36 * W ^ 2 ≤ u + w ∨ 36 * W ^ 2 ≤ u + v)
    (hy : y * (v + w) = u * v + v * w + w * u) (s0 : 0 < s) (hs : s ^ 2 = v + w) (t0 : 0 ≤ t) (ht : t ^ 2 = W ^ 2 + p ^ 2 * y) :
    W * s ≤ p * w ∧ t ^ 2 < s * (t - W) ∧ p * y < s * (t - W) := by
  have K0 : 0 < W ^ 2 := by positivity
  have K1 : 0 < W ^ 2 * W ^ 2 := by positivity
  have ex : ∀ a : ℝ, ∃ b, a = W ^ 2 * b := fun a => ⟨a / W ^ 2, (mul_div_cancel₀ a K0.ne').symm⟩
  have ex' : ∀ a : ℝ, ∃ b, a = W * b := fun a => ⟨a / W, (mul_div_cancel₀ a W0.ne').symm⟩
  obtain ⟨u, rfl⟩ := ex u
  obtain ⟨v, rfl⟩ := ex v
  obtain ⟨w, rfl⟩ := ex w
  obtain ⟨y, rfl⟩ := ex y
  obtain ⟨s, rfl⟩ := ex' s
  obtain ⟨t, rfl⟩ := ex' t
  obtain ⟨n1, n2, n3⟩ := numbers (p := p) (q := q) (r := r) (u := u) (v := v) (w := w) (y := y) (s := s) (t := t) q0 r0 qp rp sum
    (pos_of_mul_pos_right u0 K0.le) (pos_of_mul_pos_right v0 K0.le) (pos_of_mul_pos_right w0 K0.le) (le_of_mul_le_mul_left vw K0)
    (le_of_mul_le_mul_left (by linarith) K1) (le_of_mul_le_mul_left (by linarith) K1)
    (le_of_mul_le_mul_left (by linarith) K0) (le_of_mul_le_mul_left (by linarith) K0)
    (long.imp (fun h => le_of_mul_le_mul_left (by linarith) K0) (Or.imp (fun h => le_of_mul_le_mul_left (by linarith) K0) fun h => le_of_mul_le_mul_left (by linarith) K0))
    (mul_left_cancel₀ K1.ne' (by linarith)) (pos_of_mul_pos_right s0 W0.le) (mul_left_cancel₀ K0.ne' (by linarith))
    (nonneg_of_mul_nonneg_right t0 W0) (mul_left_cancel₀ K0.ne' (by linarith))
  have h1 := mul_le_mul_of_nonneg_left n1 K0.le
  have h2 := mul_lt_mul_of_pos_left n2 K0
  have h3 := mul_lt_mul_of_pos_left n3 K0
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The hypotheses of `numbers` can be satisfied. -/
example : ∃ p q r u v w : ℝ, 0 < q ∧ 0 < r ∧ q ≤ p ∧ r ≤ p ∧ p + q + r = 1 ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧ v ≤ w ∧
    p * q * (u * v + v * w + w * u) ≤ u + w ∧ p * r * (u * v + v * w + w * u) ≤ u + v ∧
    1 + p ^ 2 * u ≤ q * (1 - q) * v + r * (1 - r) * w ∧ 1 + r ^ 2 * w ≤ p * (1 - p) * u + q * (1 - q) * v ∧ 36 ≤ v + w :=
  ⟨99 / 200, 99 / 200, 1 / 100, 200 / 99, 200 / 99, 100, by norm_num⟩

/-- A lower bound for each of the three numbers with sum one. -/
theorem third_ge {W m : ℝ} (p0 : 0 ≤ p) (q0 : 0 ≤ q) (r0 : 0 ≤ r) (sum : p + q + r = 1) (W0 : 0 ≤ W) (u1 : u ≤ m) (v1 : v ≤ m) (w1 : w ≤ m)
    (Ni : W + p ^ 2 * u ≤ q * (1 - q) * v + r * (1 - r) * w) (Nj : W + q ^ 2 * v ≤ p * (1 - p) * u + r * (1 - r) * w) :
    W ≤ 2 * (r * (1 - r)) * m := by
  have e : p = 1 - q - r := by linarith
  rcases (show r ≤ 1 by linarith).eq_or_lt with h | h
  · have hp : p = 0 := by linarith
    have hq : q = 0 := by linarith
    rw [h, hp, hq] at Ni
    rw [h]
    linarith
  have h1 : (1 - r) * W ≤ r * (p ^ 2 * u + q ^ 2 * v) + r * (1 - r) ^ 2 * w := by
    have a := mul_le_mul_of_nonneg_left Ni q0
    have b := mul_le_mul_of_nonneg_left Nj p0
    subst e
    linarith
  have h2 : (1 - r) * W ≤ r * (p ^ 2 + q ^ 2 + (1 - r) ^ 2) * m := by
    have a := mul_le_mul_of_nonneg_left u1 (mul_nonneg r0 (sq_nonneg p))
    have b := mul_le_mul_of_nonneg_left v1 (mul_nonneg r0 (sq_nonneg q))
    have c := mul_le_mul_of_nonneg_left w1 (mul_nonneg r0 (sq_nonneg (1 - r)))
    linarith
  have r1 : 0 < 1 - r := by linarith
  rcases r0.eq_or_lt with z | z
  · rw [← z] at h2 ⊢
    linarith
  have c0 : 0 < r * (p ^ 2 + q ^ 2 + (1 - r) ^ 2) := by positivity
  have m0 : 0 ≤ m := nonneg_of_mul_nonneg_right ((mul_nonneg r1.le W0).trans h2) c0
  have h3 : p ^ 2 + q ^ 2 ≤ (1 - r) ^ 2 := by
    rw [show 1 - r = p + q by linarith]; linarith [mul_nonneg p0 q0]
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg z.le m0)
  refine le_of_mul_le_mul_left ?_ r1
  linarith

end

end MinimalityExtra.SideOfBase
