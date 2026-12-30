module

public import Mathlib.Tactic

@[expose] public section

/-!
Algebra for the case of three caps at a hub with `1 ≤ d₁, d₂, d₃`: two metric inequalities that follow from the rows.

The vectors are written in the basis `w`, `y = w - m`, `n = l - s m - (1 - s) w`, and nothing is normalized: `N = w·y`, `Y = y·y`, `x = w·n`,
`P = y·n`, `C = n·n`.
-/

namespace Minimality.HubW

/-- The shape of the case, in the ratios of the numbers of the caps. `k` is `t / h`. -/
structure Ratios (s p q t h r k : ℝ) : Prop where
  s0 : 0 < s
  sp : s < p
  p1 : p < 1
  t0 : 0 < t
  tq : t < q
  q1 : q < 1
  h0 : 0 < h
  hr : h < r
  r1 : r < 1
  st : 1 ≤ s + t
  hk : k * h = t

/-- The metric rows. `D = L'·y`. -/
structure Metric (s p q t h k N Y x P C D : ℝ) : Prop where
  Y0 : 0 < Y
  C0 : 0 < C
  eD : D = (p + q - 1) * N - (p - s) * Y - P
  x0 : 0 ≤ x
  P0 : 0 ≤ P
  D0 : 0 ≤ D
  A1 : (1 - h) * (s * (s * Y - P - N) + (x + C - s * P)) ≤ s * Y - P - N
  lo : (p - s) * ((s + k) * Y - (1 + k - t) * N - P) ≤ (1 + k - t) * x - (s + k) * P + C
  hi : (1 + k - t) * x - (s + k) * P + C ≤ (1 - s) * ((s + k) * Y - (1 + k - t) * N - P)

variable {s p q t h r k N Y x P C D : ℝ}

theorem Ratios.tk (S : Ratios s p q t h r k) : t < k := by
  by_contra c
  have : k * h ≤ t * h := mul_le_mul_of_nonneg_right (not_lt.1 c) S.h0.le
  nlinarith [S.hk, mul_pos S.t0 (sub_pos.2 (S.hr.trans S.r1))]

theorem Ratios.c_bounds (S : Ratios s p q t h r k) : 0 < 1 - s + s * r ∧ 1 - s + s * r ≤ 1 := by
  have s1 : s < 1 := S.sp.trans S.p1
  have := mul_pos S.s0 (S.h0.trans S.hr)
  have := mul_nonneg S.s0.le (sub_nonneg.2 S.r1.le)
  constructor <;> nlinarith

theorem Ratios.EU (S : Ratios s p q t h r k) : 0 < s + q - 1 ∧ s + q - 1 < p + q - 1 ∧ p + q - 1 < 1 ∧ s + q - 1 < s := by
  have := S.st; have := S.tq; have := S.sp; have := S.p1; have := S.q1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `g₃₃ > g₂₃`. -/
theorem N_pos (S : Ratios s p q t h r k) (M : Metric s p q t h k N Y x P C D) : 0 < N := by
  have E0 : 0 < p + q - 1 := S.EU.1.trans S.EU.2.1
  have := mul_pos (sub_pos.2 S.sp) M.Y0
  have h1 : 0 < (p + q - 1) * N := by linarith [M.eD, M.D0, M.P0]
  exact pos_of_mul_pos_right h1 E0.le

theorem a_e_nonneg (S : Ratios s p q t h r k) (M : Metric s p q t h k N Y x P C D) :
    0 ≤ (s + k) * Y - (1 + k - t) * N - P ∧ 0 ≤ (1 + k - t) * x - (s + k) * P + C := by
  have a0 : 0 ≤ (s + k) * Y - (1 + k - t) * N - P := by
    have : 0 ≤ (1 - p) * ((s + k) * Y - (1 + k - t) * N - P) := by linarith [M.lo, M.hi]
    exact nonneg_of_mul_nonneg_right this (sub_pos.2 S.p1)
  exact ⟨a0, le_trans (mul_nonneg (sub_pos.2 S.sp).le a0) M.lo⟩

/-- `g₁₂ > g₁₃`. -/
theorem A_pos (S : Ratios s p q t h r k) (M : Metric s p q t h k N Y x P C D) : 0 < s * Y - P - N := by
  have s1 : s < 1 := S.sp.trans S.p1
  have k0 : 0 < k := S.t0.trans S.tk
  have h1 : h < 1 := S.hr.trans S.r1
  have e0 := (a_e_nonneg S M).2
  have ln : 0 < x + C - s * P := by
    rcases le_or_gt P x with c | c
    · have := mul_nonneg (sub_pos.2 s1).le M.P0
      linarith [M.C0]
    · have := mul_pos k0 (sub_pos.2 c)
      have := mul_nonneg S.t0.le M.x0
      rcases M.x0.lt_or_eq with x0 | x0
      · have := mul_pos S.t0 x0
        linarith
      · subst x0
        linarith
  have m : 0 < 1 - s * (1 - h) := by nlinarith [S.s0, S.h0]
  have : 0 < (1 - s * (1 - h)) * (s * Y - P - N) := by
    have := mul_pos (sub_pos.2 h1) ln
    linarith [M.A1]
  exact pos_of_mul_pos_right this m.le

example : Ratios (13/20) (3/4) (17/20) (11/20) (3/10) (3/4) (11/6) ∧
    Metric (13/20) (3/4) (17/20) (11/20) (3/10) (11/6) 1 (15/4) (9/20) (9/40) (1/4)
      ((3/4 + 17/20 - 1) * 1 - (3/4 - 13/20) * (15/4) - 9/40) := by
  constructor
  · constructor <;> norm_num
  · constructor <;> norm_num

end Minimality.HubW
