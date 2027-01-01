module

public import Mathlib.Tactic

/-!
# A base with a long side: the inequalities

Ten inequalities between real numbers, without geometry. They are used for the solid that is an octahedron with one capped face, with
a base that has a side of at least ten times the height of the tip.

- `numbers`: the main result.
-/

@[expose] public section

namespace MinimalityExtra.LongSide

/-- A line below the square root. -/
theorem secant {x t : ℝ} (h1 : 0.9 ≤ x) (h2 : x ≤ 1.2) (t0 : 0 ≤ t) (ht : t ^ 2 = 1 + x) : 1.3784 + 0.3494 * (x - 0.9) ≤ t := by
  by_contra! c
  have h3 := mul_self_lt_mul_self t0 c
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

theorem root_le {x t : ℝ} (h2 : x ≤ 1.2) (ht : t ^ 2 = 1 + x) : t ≤ 1.4833 := by
  by_contra! c
  nlinarith

theorem side_ge {u s : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 4.8) (s0 : 0 ≤ s) (h : 100 - u ≤ s ^ 2) : 10 - 0.0507 * u ≤ s := by
  by_contra! c
  have h3 := mul_self_lt_mul_self s0 c
  nlinarith [mul_nonneg u0 (sub_nonneg.2 u1)]

/-- The product of the two lines. -/
theorem product_ge {x t u s : ℝ} (h1 : 0.9 ≤ x) (h2 : x ≤ 1.2) (t0 : 0 ≤ t) (ht : t ^ 2 = 1 + x) (u0 : 0 ≤ u) (u1 : u ≤ 4.8) (s0 : 0 ≤ s)
    (h : 100 - u ≤ s ^ 2) : 3.784 + 3.494 * (x - 0.9) - 0.0246 * u ≤ s * (t - 1) := by
  have a := secant h1 h2 t0 ht
  have b := root_le h2 ht
  have c := side_ge u0 u1 s0 h
  have d : 0 ≤ t - 1 := by linarith
  have e := mul_le_mul_of_nonneg_right c d
  have f := mul_nonneg u0 (sub_nonneg.2 b)
  linarith

/-- The case of a large square root. -/
theorem large {s t : ℝ} (s1 : 9.59 ≤ s) (t1 : 1.483 ≤ t) (h : t ^ 2 ≤ 3 + s ^ 2 / 4) : t ^ 2 + 2.18 < s * (t - 1) := by
  rcases le_total t (s / 2) with c | c
  · nlinarith [mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 c), mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 s1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 c) (show 0 ≤ s by linarith), mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 s1)]

section

variable {p q r u v w y : ℝ}

/-- The square of an altitude is at least the distance from the nearest corner along it. -/
theorem entry_le (u0 : 0 < u) (w0 : 0 < w) (pq : 0 < p * q) (h : p * q * (u * v + v * w + w * u) ≤ u + w) : p * q * v ≤ 1 := by
  refine le_of_mul_le_mul_right ?_ (add_pos u0 w0)
  nlinarith [mul_pos pq (mul_pos w0 u0)]

theorem cube_le (p0 : 0 < p) (q0 : 0 < q) (r0 : 0 < r) (sum : p + q + r = 1) (a : p * q * v ≤ 1) (b : p * r * w ≤ 1)
    (N : 1 + p ^ 2 * u ≤ q * (1 - q) * v + r * (1 - r) * w) : p ^ 3 * u ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - q by linarith)
  have h2 := mul_le_mul_of_nonneg_left b (show 0 ≤ 1 - r by linarith)
  have h3 := mul_le_mul_of_nonneg_left N p0.le
  have e : p * (q * (1 - q) * v + r * (1 - r) * w) = (1 - q) * (p * q * v) + (1 - r) * (p * r * w) := by ring
  have e' : p = 1 - q - r := by linarith
  linarith

/-- Two corners of the base, by the angle at the tip. -/
theorem sum_ge (u0 : 0 < u) (v0 : 0 < v) (N : 1 + r ^ 2 * w ≤ p * (1 - p) * u + q * (1 - q) * v) :
    4 + 4 * (r ^ 2 * w) ≤ u + v := by
  nlinarith [mul_nonneg u0.le (sq_nonneg (p - 1 / 2)), mul_nonneg v0.le (sq_nonneg (q - 1 / 2))]

/-- The square of the altitude, for a small `v`. -/
theorem alt_ge {S₀ : ℝ} (S0 : 0 < S₀) (v0 : 0 < v) (w0 : 0 < w) (hS : S₀ ≤ v + w) (hy : y * (v + w) = u * v + v * w + w * u) :
    u + v - v ^ 2 / S₀ ≤ y := by
  refine le_of_mul_le_mul_right ?_ (add_pos v0 w0)
  rw [hy]
  have : v ^ 2 ≤ v ^ 2 / S₀ * (v + w) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ S0]
    exact mul_le_mul_of_nonneg_left hS (sq_nonneg v)
  linarith

/-- The square of the altitude, for a large `v`. -/
theorem alt_ge' (v4 : 4 ≤ v) (w4 : 4 ≤ w) (hS : 95 ≤ v + w) (hy : y * (v + w) = u * v + v * w + w * u) : u + 3.83 ≤ y := by
  refine le_of_mul_le_mul_right ?_ (show 0 < v + w by linarith)
  rw [hy]
  linarith [mul_nonneg (sub_nonneg.2 v4) (sub_nonneg.2 w4)]

/-- The square of the altitude from above. -/
theorem alt_le (v0 : 0 < v) (w0 : 0 < w) (hy : y * (v + w) = u * v + v * w + w * u) : y ≤ u + (v + w) / 4 := by
  refine le_of_mul_le_mul_right ?_ (add_pos v0 w0)
  rw [hy]
  nlinarith [sq_nonneg (v - w)]

theorem le_alt (v0 : 0 < v) (w0 : 0 < w) (hy : y * (v + w) = u * v + v * w + w * u) : u ≤ y := by
  refine le_of_mul_le_mul_right ?_ (add_pos v0 w0)
  rw [hy]
  linarith [mul_pos v0 w0]

theorem squeeze (sum : p + q + r = 1) (v0 : 0 < v) (w0 : 0 < w) (hy : y * (v + w) = u * v + v * w + w * u)
    (Rj : p * q * (u * v + v * w + w * u) ≤ u + w) (Rk : p * r * (u * v + v * w + w * u) ≤ u + v) {m : ℝ} (hm : 2 * u ≤ m * (v + w)) :
    p * (1 - p) * y ≤ 1 + m := by
  refine le_of_mul_le_mul_right ?_ (add_pos v0 w0)
  have e : p * (1 - p) * y * (v + w) = p * q * (u * v + v * w + w * u) + p * r * (u * v + v * w + w * u) := by
    rw [mul_assoc, hy, show 1 - p = q + r by linarith]; ring
  rw [e]
  linarith

end

section

variable {p q r u v w y s t ρ : ℝ}

/-- The largest number is at least `1 / 2`. -/
theorem numbers_large (p2 : 1 / 2 ≤ p) (p1 : p < 1) (sum : p + q + r = 1) (u0 : 0 < u) (v0 : 0 < v) (w4 : 50 ≤ w)
    (cube : p ^ 3 * u ≤ 1) (S1 : 100 - u ≤ v + w) (Nk : 4 ≤ u + v)
    (Rj : p * q * (u * v + v * w + w * u) ≤ u + w) (Rk : p * r * (u * v + v * w + w * u) ≤ u + v)
    (hy : y * (v + w) = u * v + v * w + w * u) (s0 : 0 ≤ s) (hs : s ^ 2 = v + w) (t0 : 0 ≤ t) (ht : t ^ 2 = 1 + p ^ 2 * y) (hρ : ρ ≤ 2) :
    t ^ 2 + ρ < s * (t - 1) ∧ p * y + ρ < s * (t - 1) := by
  have w0 : 0 < w := by linarith
  have p0 : 0 < p := by linarith
  have sq2 : p ^ 2 * u ≤ 2 := by
    have := mul_le_mul_of_nonneg_right p2 (show 0 ≤ p ^ 2 * u by positivity)
    linarith
  have u8 : u ≤ 8 := by
    have h : 1 / 4 ≤ p ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h u0.le]
  have uy := le_alt v0 w0 hy
  have y0 : 0 < y := u0.trans_le uy
  have xy : y / 4 ≤ p ^ 2 * y := by
    have h : 1 / 4 ≤ p ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h y0.le]
  rcases le_total (p ^ 2 * y) 1.2 with c | c
  · have u1 : u ≤ 4.8 := by linarith
    have S2 : 95 ≤ v + w := by linarith
    have yl : 2.3612 + 0.0246 * u < 0.6235 * y ∧ 1.3608 + 0.0246 * u < 0.3735 * y := by
      rcases le_total v 4 with d | d
      · have h := alt_ge (u := u) (by norm_num : (0 : ℝ) < 95) v0 w0 S2 hy
        constructor <;> nlinarith [mul_nonneg v0.le (sub_nonneg.2 d)]
      · have h := alt_ge' d (by linarith) S2 hy
        constructor <;> linarith
    have P := product_ge (by linarith) c t0 ht u0.le u1 s0 (by rw [hs]; exact S1)
    refine ⟨by rw [ht]; linarith, ?_⟩
    have h : 0.3735 * y ≤ 3.494 * (p ^ 2 * y) - p * y := by
      have : 0.3735 ≤ 3.494 * p ^ 2 - p := by nlinarith
      linarith [mul_le_mul_of_nonneg_right this y0.le]
    linarith
  · have s1 : 9.59 ≤ s := by
      by_contra! c'
      nlinarith
    have t1 : 1.483 ≤ t := by
      by_contra! c'
      nlinarith
    have t2 : t ^ 2 ≤ 3 + s ^ 2 / 4 := by
      rw [ht, hs]
      have h := mul_le_mul_of_nonneg_left (alt_le v0 w0 hy) (sq_nonneg p)
      have h' : p ^ 2 ≤ 1 := by nlinarith
      linarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ (v + w) / 4 by positivity)]
    have L := large s1 t1 t2
    have Q := squeeze sum v0 w0 hy Rj Rk (m := 0.18) (by linarith)
    refine ⟨by linarith, ?_⟩
    rw [ht] at L
    linarith

/-- The inequalities with `e = 1 - 2 p`. -/
theorem numbers_small_aux {e : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 0.024) (u0 : 0 < u) (v0 : 0 < v) (v5 : v ≤ 4.67) (y5 : y ≤ 4.77)
    (h1 : 4 + 380 * e ^ 2 ≤ u + v) (h2 : u + v - v ^ 2 / 95 ≤ y) :
    2.3606 + 0.0246 * u < 0.6235 * ((1 - e) ^ 2 * y) + 2 * e - 2 * e ^ 2 ∧
      1.3606 + 0.0246 * u < 0.8735 * ((1 - e) ^ 2 * y) - (1 - e) / 2 * y + 2 * e - 2 * e ^ 2 := by
  have y0 : 0 < y := by nlinarith
  have a : e * y ≤ 4.77 * e := by linarith [mul_le_mul_of_nonneg_left y5 e0]
  have b : 0 ≤ e ^ 2 * y := by positivity
  have c : 2.3606 + 0.0246 * u < 0.6235 * y - 3.95 * e - 2 * e ^ 2 ∧ 1.3606 + 0.0246 * u < 0.3735 * y - 3.95 * e - 2 * e ^ 2 := by
    rcases le_total v 4 with d | d
    · have k := mul_nonneg v0.le (sub_nonneg.2 d)
      constructor
      · nlinarith [sq_nonneg (e - 0.009)]
      · nlinarith [sq_nonneg (e - 0.015)]
    · have k := mul_nonneg (sub_nonneg.2 d) (sub_nonneg.2 v5)
      constructor
      · nlinarith [sq_nonneg (e - 0.009)]
      · nlinarith [sq_nonneg (e - 0.015)]
  constructor
  · linarith [c.1]
  · linarith [c.2]

/-- The largest number is less than `1 / 2`. -/
theorem numbers_small (p3 : 0.47 ≤ p) (p2 : p < 1 / 2) (r0 : 0 < r) (qp : q ≤ p) (sum : p + q + r = 1) (u0 : 0 < u) (v0 : 0 < v) (w4 : 50 ≤ w)
    (a : p * q * v ≤ 1) (b : p * r * w ≤ 1) (cube : p ^ 3 * u ≤ 1) (long : 100 ≤ v + w ∨ 100 ≤ u + w ∨ 100 ≤ u + v)
    (Nk : 4 + 4 * (r ^ 2 * w) ≤ u + v)
    (Rj : p * q * (u * v + v * w + w * u) ≤ u + w) (Rk : p * r * (u * v + v * w + w * u) ≤ u + v)
    (hy : y * (v + w) = u * v + v * w + w * u) (s0 : 0 ≤ s) (hs : s ^ 2 = v + w) (t0 : 0 ≤ t) (ht : t ^ 2 = 1 + p ^ 2 * y)
    (hρ : ρ * (1 - p) ≤ 1) :
    t ^ 2 + ρ < s * (t - 1) ∧ p * y + ρ < s * (t - 1) := by
  have w0 : 0 < w := by linarith
  have p0 : 0 < p := by linarith
  have r1 : r ≤ 0.043 := by
    have h := mul_le_mul p3 w4 (by norm_num) p0.le
    nlinarith
  have v5 : v ≤ 4.67 := by
    have h := mul_le_mul p3 (show 0.457 ≤ q by linarith) (by norm_num) p0.le
    linarith [mul_le_mul_of_nonneg_right h v0.le]
  have u9 : u ≤ 10 := by
    have h := pow_le_pow_left₀ (by norm_num) p3 3
    linarith [mul_le_mul_of_nonneg_right h u0.le]
  have w9 : 90 ≤ w := by rcases long with h | h | h <;> linarith
  have re : 1 - 2 * p ≤ r := by linarith
  have p4 : 0.488 ≤ p := by
    by_contra! c
    have h1 := mul_le_mul_of_nonneg_left re p0.le
    have h2 := mul_le_mul_of_nonneg_left w9 (mul_pos p0 r0).le
    linarith [mul_nonneg (sub_nonneg.2 p3) (sub_nonneg.2 c.le)]
  have u8 : u ≤ 8.62 := by
    have h := pow_le_pow_left₀ (by norm_num) p4 3
    linarith [mul_le_mul_of_nonneg_right h u0.le]
  have uy := le_alt v0 w0 hy
  have y0 : 0 < y := u0.trans_le uy
  have y5 : y ≤ 4.77 := by
    have Q := squeeze sum v0 w0 hy Rj Rk (m := 0.1905) (by rcases long with h | h | h <;> linarith)
    have h : 0.24985 ≤ p * (1 - p) := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h y0.le]
  have w10 : 95 ≤ w := by rcases long with h | h | h <;> linarith
  have S1 : 100 - u ≤ v + w := by rcases long with h | h | h <;> linarith
  have h2 := alt_ge (u := u) (by norm_num : (0 : ℝ) < 95) v0 w0 (by linarith) hy
  have h1 : 4 + 380 * (1 - 2 * p) ^ 2 ≤ u + v := by
    have h := pow_le_pow_left₀ (by linarith) re 2
    have h' := mul_le_mul_of_nonneg_left w10 (sq_nonneg r)
    linarith
  obtain ⟨A, B⟩ := numbers_small_aux (e := 1 - 2 * p) (by linarith) (by linarith) u0 v0 v5 y5 h1 h2
  have y3 : 3.8 ≤ y := by
    have k := mul_nonneg v0.le (sub_nonneg.2 v5)
    linarith only [h1, h2, k, sq_nonneg (1 - 2 * p), u0]
  have x1 : 0.9 ≤ p ^ 2 * y := by
    have h := pow_le_pow_left₀ (by norm_num) p4 2
    linarith [mul_le_mul h y3 (by norm_num) (sq_nonneg p)]
  have x2 : p ^ 2 * y ≤ 1.2 := by
    have h : p ^ 2 ≤ 1 / 4 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h y0.le]
  have P := product_ge x1 x2 t0 ht u0.le (by linarith) s0 (by rw [hs]; exact S1)
  have R : ρ ≤ 2 - 2 * (1 - 2 * p) + 2 * (1 - 2 * p) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (show 0 < 1 - p by linarith)
    have h : 0 ≤ (1 - 2 * p) ^ 3 := pow_nonneg (by linarith) 3
    linarith
  have e1 : (1 - (1 - 2 * p)) ^ 2 * y = 4 * (p ^ 2 * y) := by ring
  have e2 : (1 - (1 - 2 * p)) / 2 * y = p * y := by ring
  rw [e1] at A B
  rw [e2] at B
  exact ⟨by rw [ht]; linarith, by linarith⟩

theorem numbers_aux (q0 : 0 < q) (r0 : 0 < r) (qp : q ≤ p) (rp : r ≤ p) (sum : p + q + r = 1) (u0 : 0 < u) (v0 : 0 < v) (w0 : 0 < w) (vw : v ≤ w)
    (Rj : p * q * (u * v + v * w + w * u) ≤ u + w) (Rk : p * r * (u * v + v * w + w * u) ≤ u + v)
    (Ni : 1 + p ^ 2 * u ≤ q * (1 - q) * v + r * (1 - r) * w) (Nk : 1 + r ^ 2 * w ≤ p * (1 - p) * u + q * (1 - q) * v)
    (long : 100 ≤ v + w ∨ 100 ≤ u + w ∨ 100 ≤ u + v)
    (hy : y * (v + w) = u * v + v * w + w * u) (s0 : 0 ≤ s) (hs : s ^ 2 = v + w) (t0 : 0 ≤ t) (ht : t ^ 2 = 1 + p ^ 2 * y)
    (hρ : ρ * p ≤ 1) (hρ' : ρ * (1 - p) ≤ 1) :
    t ^ 2 + ρ < s * (t - 1) ∧ p * y + ρ < s * (t - 1) := by
  have p0 : 0 < p := by linarith
  have a := entry_le u0 w0 (mul_pos p0 q0) Rj
  have b := entry_le u0 v0 (mul_pos p0 r0) (by linarith : p * r * (u * w + w * v + v * u) ≤ u + v)
  have cube := cube_le p0 q0 r0 sum a b Ni
  have p3 : 1 / 3 ≤ p := by linarith
  have u27 : u ≤ 27 := by
    have h := pow_le_pow_left₀ (by norm_num) p3 3
    linarith [mul_le_mul_of_nonneg_right h u0.le]
  have w5 : 50 ≤ w := by rcases long with h | h | h <;> linarith
  have N := sum_ge u0 v0 Nk
  have rw0 : 0 ≤ r ^ 2 * w := by positivity
  rcases le_or_gt (1 / 2) p with c | c
  · refine numbers_large c (by linarith) sum u0 v0 w5 cube (by rcases long with h | h | h <;> linarith) (by linarith) Rj Rk hy s0 hs t0 ht ?_
    by_contra! d
    linarith [mul_le_mul d.le c (by norm_num) (by linarith), mul_pos (sub_pos.2 d) p0]
  · refine numbers_small ?_ c r0 qp sum u0 v0 w5 a b cube long N Rj Rk hy s0 hs t0 ht hρ'
    by_contra! d
    have h1 := mul_le_mul_of_nonneg_left (show 1 - 2 * p ≤ r by linarith) p0.le
    have h2 := mul_le_mul_of_nonneg_left w5 (mul_pos p0 r0).le
    linarith [mul_nonneg (sub_nonneg.2 p3) (sub_nonneg.2 d.le)]

/-- **The inequalities for a base with a long side.** The numbers `p`, `q`, `r` are positive with sum `1`, and `p` is the largest one. The
numbers `u`, `v`, `w` are positive (the products of the sides at the three corners of the base), and one of the three sums of two of them (the
squared sides) is at least `100`. The number `y` is the square of the altitude on the side with the square `v + w`. The result says that the
side is long enough for the passage over this side. -/
theorem numbers (q0 : 0 < q) (r0 : 0 < r) (qp : q ≤ p) (rp : r ≤ p) (sum : p + q + r = 1) (u0 : 0 < u) (v0 : 0 < v) (w0 : 0 < w)
    (Rj : p * q * (u * v + v * w + w * u) ≤ u + w) (Rk : p * r * (u * v + v * w + w * u) ≤ u + v)
    (Ni : 1 + p ^ 2 * u ≤ q * (1 - q) * v + r * (1 - r) * w) (Nj : 1 + q ^ 2 * v ≤ p * (1 - p) * u + r * (1 - r) * w)
    (Nk : 1 + r ^ 2 * w ≤ p * (1 - p) * u + q * (1 - q) * v)
    (long : 100 ≤ v + w ∨ 100 ≤ u + w ∨ 100 ≤ u + v)
    (hy : y * (v + w) = u * v + v * w + w * u) (s0 : 0 ≤ s) (hs : s ^ 2 = v + w) (t0 : 0 ≤ t) (ht : t ^ 2 = 1 + p ^ 2 * y)
    (hρ : ρ * p ≤ 1) (hρ' : ρ * (1 - p) ≤ 1) :
    t ^ 2 + ρ < s * (t - 1) ∧ p * y + ρ < s * (t - 1) := by
  rcases le_total v w with c | c
  · exact numbers_aux q0 r0 qp rp sum u0 v0 w0 c Rj Rk Ni Nk long hy s0 hs t0 ht hρ hρ'
  · exact numbers_aux r0 q0 rp qp (by linarith) u0 w0 v0 c (by linarith) (by linarith) (by linarith) Nj
      (by rcases long with h | h | h <;> [left; (right; right); (right; left)] <;> linarith) (by linarith) s0 (by linarith) t0 ht hρ hρ'

/-- The same with a unit of length `W`. -/
theorem numbers_scaled {W : ℝ} (W0 : 0 < W) (q0 : 0 < q) (r0 : 0 < r) (qp : q ≤ p) (rp : r ≤ p) (sum : p + q + r = 1) (u0 : 0 < u) (v0 : 0 < v) (w0 : 0 < w)
    (Rj : p * q * (u * v + v * w + w * u) ≤ W ^ 2 * (w + u)) (Rk : p * r * (u * v + v * w + w * u) ≤ W ^ 2 * (v + u))
    (Ni : W ^ 2 + p ^ 2 * u ≤ q * (1 - q) * v + r * (1 - r) * w) (Nj : W ^ 2 + q ^ 2 * v ≤ p * (1 - p) * u + r * (1 - r) * w)
    (Nk : W ^ 2 + r ^ 2 * w ≤ p * (1 - p) * u + q * (1 - q) * v)
    (long : 100 * W ^ 2 ≤ v + w ∨ 100 * W ^ 2 ≤ u + w ∨ 100 * W ^ 2 ≤ u + v)
    (hy : y * (v + w) = u * v + v * w + w * u) (s0 : 0 ≤ s) (hs : s ^ 2 = v + w) (t0 : 0 ≤ t) (ht : t ^ 2 = W ^ 2 + p ^ 2 * y)
    (hρ : ρ * p ≤ 1) (hρ' : ρ * (1 - p) ≤ 1) :
    W ^ 2 * (1 + ρ) + p ^ 2 * y < s * (t - W) ∧ W ^ 2 * ρ + p * y < s * (t - W) := by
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
  have num := numbers (p := p) (q := q) (r := r) (u := u) (v := v) (w := w) (y := y) (s := s) (t := t) (ρ := ρ) q0 r0 qp rp sum
    (pos_of_mul_pos_right u0 K0.le) (pos_of_mul_pos_right v0 K0.le) (pos_of_mul_pos_right w0 K0.le)
    (le_of_mul_le_mul_left (by linarith) K1) (le_of_mul_le_mul_left (by linarith) K1)
    (le_of_mul_le_mul_left (by linarith) K0) (le_of_mul_le_mul_left (by linarith) K0) (le_of_mul_le_mul_left (by linarith) K0)
    (long.imp (fun h => le_of_mul_le_mul_left (by linarith) K0) (Or.imp (fun h => le_of_mul_le_mul_left (by linarith) K0) fun h => le_of_mul_le_mul_left (by linarith) K0))
    (mul_left_cancel₀ K1.ne' (by linarith)) (nonneg_of_mul_nonneg_right s0 W0) (mul_left_cancel₀ K0.ne' (by linarith))
    (nonneg_of_mul_nonneg_right t0 W0) (mul_left_cancel₀ K0.ne' (by linarith)) hρ hρ'
  have h1 := mul_lt_mul_of_pos_left num.1 K0
  have h2 := mul_lt_mul_of_pos_left num.2 K0
  constructor <;> linarith

/-- The hypotheses of `numbers` can be satisfied. -/
example : ∃ p q r u v w : ℝ, 0 < q ∧ 0 < r ∧ q ≤ p ∧ r ≤ p ∧ p + q + r = 1 ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
    p * q * (u * v + v * w + w * u) ≤ u + w ∧ p * r * (u * v + v * w + w * u) ≤ u + v ∧
    1 + p ^ 2 * u ≤ q * (1 - q) * v + r * (1 - r) * w ∧ 1 + q ^ 2 * v ≤ p * (1 - p) * u + r * (1 - r) * w ∧
    1 + r ^ 2 * w ≤ p * (1 - p) * u + q * (1 - q) * v ∧ 100 ≤ v + w :=
  ⟨99 / 200, 99 / 200, 1 / 100, 200 / 99, 200 / 99, 100, by norm_num⟩

end

end MinimalityExtra.LongSide
