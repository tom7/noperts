module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

/-!
# One cap above another: from the heights to five numbers

The heights `z, F, X, E` are divided by `b + z`, and `p`, `e`, `Y` enter only through bounds. Notation: `t = 1 - s`, `a = p - s`, `w = 1 - r`,
`b = t + r s`, `k = p + q - 1`, `P = k + D`, `B = b + e`, `J = q + r s`, `G = r + q w`, `W = k e - b D`. The number `x` is defined by `p x = k - rho`.
-/

@[expose] public section

namespace MinimalityExtra.TricappedCapFive

theorem nonneg_of_mul {N y : ℝ} (N0 : 0 < N) (h : 0 ≤ N * y) : 0 ≤ y := by
  by_contra h'
  linarith [mul_neg_of_pos_of_neg N0 (not_le.1 h')]

/-- The numbers of a solid and their names. -/
structure Shape (p q r s D e t a w b k P B J G : ℝ) : Prop where
  s0 : 0 < s
  sp : s < p
  p1 : p < 1
  q1 : q < 1
  r0 : 0 < r
  r1 : r < 1
  e0 : 0 < e
  es : e < s
  ek : e ≤ k
  D1 : D < 1
  sD : s * D ≤ p * b
  lev : r * (1 - q) + t < r * D
  W0 : b * D ≤ k * e
  ht : t = 1 - s
  ha : a = p - s
  hw : w = 1 - r
  hb : b = t + r * s
  hk : k = p + q - 1
  hP : P = k + D
  hB : B = b + e
  hJ : J = q + r * s
  hG : G = r + q * w

namespace Shape

variable {p q r s D e t a w b k P B J G : ℝ}

theorem t0 (S : Shape p q r s D e t a w b k P B J G) : 0 < t := by linarith [S.ht, S.sp, S.p1]
theorem a0 (S : Shape p q r s D e t a w b k P B J G) : 0 < a := by linarith [S.ha, S.sp]
theorem at' (S : Shape p q r s D e t a w b k P B J G) : a < t := by linarith [S.ha, S.ht, S.p1]
theorem p0 (S : Shape p q r s D e t a w b k P B J G) : 0 < p := by linarith [S.s0, S.sp]
theorem w0 (S : Shape p q r s D e t a w b k P B J G) : 0 < w := by linarith [S.hw, S.r1]
theorem rs0 (S : Shape p q r s D e t a w b k P B J G) : 0 < r * s := mul_pos S.r0 S.s0
theorem b0 (S : Shape p q r s D e t a w b k P B J G) : 0 < b := by linarith [S.hb, S.t0, S.rs0]
theorem B0 (S : Shape p q r s D e t a w b k P B J G) : 0 < B := by linarith [S.hB, S.b0, S.e0]
theorem tD (S : Shape p q r s D e t a w b k P B J G) : t < r * D := by
  linarith [S.lev, mul_pos S.r0 (sub_pos.2 S.q1)]
theorem D0 (S : Shape p q r s D e t a w b k P B J G) : 0 < D := by
  by_contra h
  linarith [S.tD, S.t0, mul_nonneg S.r0.le (neg_nonneg.2 (not_lt.1 h))]
theorem rb (S : Shape p q r s D e t a w b k P B J G) : r < b := by
  have := mul_pos S.t0 S.w0
  have e : b - r = t * w := by rw [S.hb, S.ht, S.hw]; ring
  linarith
theorem qD1 (S : Shape p q r s D e t a w b k P B J G) : 1 < q + D := by
  by_contra h
  have := mul_nonneg S.r0.le (sub_nonneg.2 (not_lt.1 h))
  linarith [S.lev, S.t0]
theorem kq (S : Shape p q r s D e t a w b k P B J G) : k < q := by linarith [S.hk, S.p1]
theorem k0 (S : Shape p q r s D e t a w b k P B J G) : 0 < k := S.e0.trans_le S.ek
theorem q0 (S : Shape p q r s D e t a w b k P B J G) : 0 < q := S.k0.trans S.kq
theorem J0 (S : Shape p q r s D e t a w b k P B J G) : 0 < J := by linarith [S.hJ, S.q0, S.rs0]
theorem G0 (S : Shape p q r s D e t a w b k P B J G) : 0 < G := by linarith [S.hG, S.r0, mul_pos S.q0 S.w0]
theorem GJ (S : Shape p q r s D e t a w b k P B J G) (qt : t ≤ q) : G ≤ J := by
  have := mul_nonneg S.r0.le (sub_nonneg.2 qt)
  have e : J - G = r * (q - t) := by rw [S.hJ, S.hG, S.hw, S.ht]; ring
  linarith
theorem bD_lt (S : Shape p q r s D e t a w b k P B J G) : t < b * D := by
  linarith [S.tD, mul_pos (sub_pos.2 S.rb) S.D0]
theorem ts (S : Shape p q r s D e t a w b k P B J G) : t < q * s := by
  have h1 := mul_le_mul_of_nonneg_left S.es.le S.k0.le
  have h2 := mul_pos (sub_pos.2 S.kq) S.s0
  linarith [S.bD_lt, S.W0]
theorem tq (S : Shape p q r s D e t a w b k P B J G) : t ≤ q := by
  have := mul_pos S.q0 (show 0 < 1 - s by linarith [S.ht, S.t0])
  linarith [S.ts]
theorem P1 (S : Shape p q r s D e t a w b k P B J G) : 1 < P := by
  have h1 : r * (1 - q + t) < r * D := by
    have := mul_pos S.t0 S.w0
    have e : t * w = t - r * t := by rw [S.hw]; ring
    linarith [S.lev]
  have := lt_of_mul_lt_mul_left h1 S.r0.le
  linarith [S.hP, S.hk, S.ht, S.sp]

/-- The two branches of `rho`. -/
inductive Branch (s D e a p P rho : ℝ) : Prop where
  | one (h : rho * s = a) : Branch s D e a p P rho
  | two (h : rho * (a + s * D + p * e) = a * P) (h' : a + s * D + p * e ≤ s * P) : Branch s D e a p P rho

/-- On the second branch, `e ≤ x`. -/
theorem le_x (S : Shape p q r s D e t a w b k P B J G) {rho x : ℝ} (hx : p * x = k - rho) (h : rho * (a + s * D + p * e) = a * P)
    (h' : a + s * D + p * e ≤ s * P) : e ≤ x := by
  have a0 := S.a0
  have pe := mul_pos S.p0 S.e0
  have sD := mul_pos S.s0 S.D0
  have N0 : 0 < a + s * D + p * e := by linarith
  have key : 0 ≤ s * ((a + s * D + p * e) * (p * (x - e))) := by
    have e1 : s * ((a + s * D + p * e) * (p * (x - e))) = (s * k - a - p * e) * (s * D + p * e) + t * (p * e) * (s * D + p * e) + a * (t * (p * e)) :=
        by
      rw [mul_sub p, hx, show s = 1 - t by linarith [S.ht]]
      have h2 := h
      rw [S.hP, show s = 1 - t by linarith [S.ht]] at h2
      linear_combination (-(1 - t)) * h2
    rw [e1]
    have h3 : 0 ≤ s * k - a - p * e := by rw [S.hP] at h'; linarith
    have := S.t0
    positivity
  have := nonneg_of_mul S.p0 (nonneg_of_mul N0 (nonneg_of_mul S.s0 key))
  linarith

/-- `x` is positive, and so is the value of the goal at the end `Y = b`. -/
theorem first_pos (S : Shape p q r s D e t a w b k P B J G) {rho x : ℝ} (hx : p * x = k - rho) (h : Branch s D e a p P rho) :
    0 < x ∧ 0 < (s * P + p * B) * x - (k * e - b * D) := by
  have p0 := S.p0
  have P1 := S.P1
  rcases h with h | ⟨h, h'⟩
  · have h1 : s * (p * x) = s * k - a := by rw [hx]; linear_combination -h
    have h2 := mul_nonneg S.k0.le (sub_nonneg.2 S.es.le)
    have h3 : k * e - b * D < s * (p * x) := by linarith [S.bD_lt, S.at']
    have x0 : 0 < x := by
      by_contra hn
      have := mul_nonneg (mul_pos S.s0 p0).le (neg_nonneg.2 (not_lt.1 hn))
      linarith [S.W0]
    refine ⟨x0, ?_⟩
    have h4 := mul_pos (mul_pos S.s0 (show 0 < P - p by linarith [S.p1])) x0
    have h5 := mul_pos (mul_pos p0 S.B0) x0
    linarith
  · have h1 := S.le_x hx h h'
    have x0 := S.e0.trans_le h1
    refine ⟨x0, ?_⟩
    have h2 := mul_nonneg (add_pos (mul_pos S.s0 (by linarith : 0 < P)) (mul_pos p0 S.B0)).le (sub_nonneg.2 h1)
    have h3 : 0 < s * P + p * B - k := by
      have e1 : s * P + p * B - k = s * D + p * (r * s) + p * e + t * (p - k) := by rw [S.hP, S.hB, S.hb, S.ht]; ring
      rw [e1]
      have := mul_pos S.s0 S.D0
      have := mul_pos p0 S.rs0
      have := mul_pos p0 S.e0
      have := mul_pos S.t0 (show 0 < p - k by linarith [S.hk, S.q1])
      linarith
    linarith [mul_pos h3 S.e0, mul_pos S.b0 S.D0]

/-- The first bound of `p x`: on the first branch always, and if `q s ≤ e + t`. -/
theorem low_one (S : Shape p q r s D e t a w b k P B J G) {rho x : ℝ} (hx : p * x = k - rho) (h : rho * s = a) : q * s - t ≤ s * (p * x) := by
  have e1 : s * (p * x) - (q * s - t) = (1 - p) * (1 - s) := by rw [hx, S.hk]; linear_combination (-1 : ℝ) * h - S.ha + S.ht
  linarith [mul_pos (sub_pos.2 S.p1) (show 0 < 1 - s by linarith [S.ht, S.t0])]

/-- The second bound of `p x`, on the second branch. -/
theorem low_two (S : Shape p q r s D e t a w b k P B J G) {rho x : ℝ} (hx : p * x = k - rho) (h : rho * (a + s * D + p * e) = a * P)
    (h' : a + s * D + p * e ≤ s * P) : q * (t + s * D + e) - t * (q + D) ≤ (t + s * D + e) * (p * x) := by
  have a0 := S.a0
  have pe := mul_pos S.p0 S.e0
  have sD := mul_pos S.s0 S.D0
  have se := mul_pos S.s0 S.e0
  have N0 : 0 < a + s * D + p * e := by linarith
  have u0 := sub_pos.2 S.p1
  have key : 0 ≤ s * ((a + s * D + p * e) * ((t + s * D + e) * (p * x) - (q * (t + s * D + e) - t * (q + D)))) := by
    have e1 : s * ((a + s * D + p * e) * ((t + s * D + e) * (p * x) - (q * (t + s * D + e) - t * (q + D)))) =
        (1 - p) * ((s * P - (a + s * D + p * e)) * (s * D + s * e) + (a + s * D + p * e) * (t * (s * D))) := by
      rw [hx]
      have h2 := h
      rw [S.hP, S.hk, S.ha] at h2
      rw [S.hP, S.hk, S.ha, S.ht]
      linear_combination (-(s * (1 - s + s * D + e))) * h2
    rw [e1]
    have h3 := sub_nonneg.2 h'
    have := S.t0
    positivity
  linarith [nonneg_of_mul N0 (nonneg_of_mul S.s0 key)]

theorem low_A (S : Shape p q r s D e t a w b k P B J G) {rho x : ℝ} (hx : p * x = k - rho) (h : Branch s D e a p P rho) (c : q * s ≤ e + t) :
    q - t / s ≤ p * x := by
  have h0 : q - t / s = (q * s - t) / s := by have := S.s0.ne'; field_simp
  rw [h0, div_le_iff₀ S.s0]
  rcases h with h | ⟨h, h'⟩
  · linarith [S.low_one hx h]
  · have h1 := S.low_two hx h h'
    have M0 : 0 < t + s * D + e := by linarith [S.t0, S.e0, mul_pos S.s0 S.D0]
    have h2 := mul_nonneg S.t0.le (sub_nonneg.2 c)
    have h3 : 0 ≤ (t + s * D + e) * (p * x * s - (q * s - t)) := by linarith [mul_le_mul_of_nonneg_left h1 S.s0.le]
    linarith [nonneg_of_mul M0 h3]

theorem low_B (S : Shape p q r s D e t a w b k P B J G) {rho x : ℝ} (hx : p * x = k - rho) (h : Branch s D e a p P rho) (c : e + t ≤ q * s) :
    q - t * (q + D) / (e + (t + s * D)) ≤ p * x := by
  have M0 : 0 < e + (t + s * D) := by linarith [S.t0, S.e0, mul_pos S.s0 S.D0]
  have h0 : q - t * (q + D) / (e + (t + s * D)) = (q * (e + (t + s * D)) - t * (q + D)) / (e + (t + s * D)) := by
    rw [sub_div, mul_div_assoc q, div_self M0.ne', mul_one]
  rw [h0, div_le_iff₀ M0]
  rcases h with h | ⟨h, h'⟩
  · have h1 := S.low_one hx h
    have h2 := mul_nonneg S.t0.le (sub_nonneg.2 c)
    have h3 : 0 ≤ s * (p * x * (e + (t + s * D)) - (q * (e + (t + s * D)) - t * (q + D))) := by
      linarith [mul_le_mul_of_nonneg_left h1 M0.le]
    linarith [nonneg_of_mul S.s0 h3]
  · linarith [S.low_two hx h h']

/-- A bound that does not need a lower bound of `e`. -/
theorem low_X2 (S : Shape p q r s D e t a w b k P B J G) : q - r * (q + D) / ((r + s) + b / q) ≤ q - t * (q + D) / (e + (t + s * D)) := by
  have q0 := S.q0
  have M0 : 0 < e + (t + s * D) := by linarith [S.t0, S.e0, mul_pos S.s0 S.D0]
  have L0 : 0 < (r + s) + b / q := by linarith [S.r0, S.s0, div_pos S.b0 q0]
  have H0 : 0 < q + D := by linarith [S.D0]
  have h1 : t * (b / q) ≤ r * e := by
    rw [← mul_div_assoc, div_le_iff₀ q0]
    have h2 := mul_pos (sub_pos.2 S.tD) S.b0
    have h3 := mul_nonneg S.r0.le (sub_nonneg.2 S.W0)
    have h4 := mul_pos (mul_pos S.r0 S.e0) (sub_pos.2 S.kq)
    linarith
  have h5 : t * ((r + s) + b / q) ≤ r * (e + (t + s * D)) := by linarith [mul_pos (sub_pos.2 S.tD) S.s0]
  have h6 : t * (q + D) / (e + (t + s * D)) ≤ r * (q + D) / ((r + s) + b / q) := by
    rw [div_le_div_iff₀ M0 L0]
    linarith [mul_le_mul_of_nonneg_left h5 H0.le]
  linarith

end Shape

end MinimalityExtra.TricappedCapFive
