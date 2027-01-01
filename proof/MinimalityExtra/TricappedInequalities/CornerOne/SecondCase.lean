module

public import MinimalityExtra.TricappedInequalities.CornerOne.Numbers
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The corner `1` above the cap `5`: the second case

Here the number `D V - c (s D - b m)` is negative. The comparison is a combination of the rows `ML`, `NR`, `ten` and `A` with the multipliers
`A2 Y`, `y nu / (s + T)`, `Y A2 + 1 + P - A2 D + y nu d` and the rest at `X`. All is affine in `y = Y - b`.
The signs of the coefficients follow from ten polynomial inequalities in `p`, `q`, `r`, `s`, `D`, which are hypotheses here.
-/

namespace MinimalityExtra.CornerOneSecondCase

/-- The region of `p`, `q`, `r`, `s`, `D` and the letters. -/
structure Letters (p q r s D t a w b x M k P c L S K N : ℝ) : Prop where
  s0 : 0 < s
  sp : s < p
  p1 : p < 1
  q1 : q < 1
  r0 : 0 < r
  r1 : r < 1
  D1 : D < 1
  lev : t < r * x
  M0 : 0 < M
  ht : t = 1 - s
  ha : a = p - s
  hw : w = 1 - r
  hb : b = t + r * s
  hx : x = D - 1 + q
  hM : M = s * q - p * t
  hk : k = p + q - 1
  hP : P = k + D
  hc : c = M + s * D
  hL : L = M - t * D + a * r
  hS : S = s + x
  hK : K = a * (p + q) + p * D
  hN : N = a * t + s * D

namespace Letters

variable {p q r s D t a w b x M k P c L S K N : ℝ} (H : Letters p q r s D t a w b x M k P c L S K N)
include H

theorem t0 : 0 < t := by linarith [H.ht, H.sp, H.p1]
theorem a0 : 0 < a := by linarith [H.ha, H.sp]
theorem p0 : 0 < p := H.s0.trans H.sp
theorem w0 : 0 < w := by linarith [H.hw, H.r1]
theorem b0 : 0 < b := by linarith [H.hb, H.t0, mul_pos H.r0 H.s0]
theorem x0 : 0 < x := pos_of_mul_pos_right (H.t0.trans H.lev) H.r0.le
theorem rx : r * x < x := by
  have h := mul_pos (sub_pos.2 H.r1) H.x0
  linarith
theorem tx : t < x := H.lev.trans H.rx
theorem xq : x < q := by linarith [H.hx, H.D1]
theorem q0 : 0 < q := H.x0.trans H.xq
theorem k0 : 0 < k := by linarith [H.hk, H.tx, H.xq, H.ht, H.sp]
theorem D0 : 0 < D := by linarith [H.hx, H.x0, H.q1]
theorem P0 : 0 < P := by linarith [H.hP, H.k0, H.D0]
theorem S1 : 1 < S := by linarith [H.hS, H.tx, H.ht]
theorem S0 : 0 < S := one_pos.trans H.S1
theorem c0 : 0 < c := by linarith [H.hc, H.M0, mul_pos H.s0 H.D0]
theorem K0 : 0 < K := by
  have := H.hK
  have := mul_pos H.a0 (add_pos H.p0 H.q0)
  have := mul_pos H.p0 H.D0
  linarith
theorem arD : 0 < D - a * r := by
  have h := mul_pos H.a0 (sub_pos.2 H.r1)
  linarith [H.ha, H.ht, H.tx, H.hx, H.q1, H.p1]
/-- `s (1 + P) = c + p`. -/
theorem sP : s * (1 + P) = c + p := by
  rw [H.hc, H.hP, H.hk, H.hM, H.ht]; ring
/-- `K + M = p P`. -/
theorem KM : K + M = p * P := by
  rw [H.hK, H.hP, H.hk, H.hM, H.ha, H.ht]; ring

/-- The sign of the case gives `2 p e < M` and the sign of a polynomial without `e`. -/
theorem half {e : ℝ} (e0 : 0 < e) (em : p * e < M)
    (l1 : 0 ≤ p * D * N - c * (p * s * D - M * b))
    (ph5 : 0 ≤ D * (b * (a * p * P + c * M) - K * s * L) + P * (p * D * N - c * (p * s * D - M * b)))
    (neg : D * (N * (K + p * e) + b * (a * (M - p * e))) < c * (s * D * (K + p * e) - b * (M * D + k * (p * e)))) :
    2 * (p * e) < M ∧ b * (a * p * P + c * M) - K * s * L < 0 := by
  have key : M * (D * (N * (K + p * e) + b * (a * (M - p * e))) - c * (s * D * (K + p * e) - b * (M * D + k * (p * e)))) =
      (M - p * e) * (D * (b * (a * p * P + c * M) - K * s * L)) + p * e * (P * (p * D * N - c * (p * s * D - M * b))) := by
    have h := H.KM
    have h1 : N = a * b + s * D - a * r * s := by rw [H.hN, H.hb]; ring
    have h2 : L = M - t * D + a * r := H.hL
    have h3 := H.hP
    have h4 := H.hc
    have h5 := H.ht
    obtain rfl : k = P - D := by linarith
    obtain rfl : K = p * P - M := by linarith
    subst h1 h2 h4 h5
    ring
  have hM := H.M0
  have hD := H.D0
  have pe : 0 < p * e := mul_pos H.p0 e0
  have hl := mul_nonneg H.P0.le l1
  have hlt := mul_neg_of_pos_of_neg hM (sub_neg.2 neg)
  rw [key] at hlt
  constructor
  · by_contra h
    nlinarith [mul_nonneg (sub_pos.2 em).le ph5, mul_nonneg (sub_nonneg.2 (not_lt.1 h)) hl]
  · by_contra h
    linarith [mul_nonneg (sub_pos.2 em).le (mul_nonneg hD.le (not_lt.1 h)), mul_nonneg pe.le hl]

theorem eps0 {e : ℝ} (em : p * e < M) : 0 < q - t - e := by
  refine pos_of_mul_pos_right (a := p) ?_ H.p0.le
  have : p * (q - t - e) = q * a + (M - p * e) := by rw [H.hM, H.ha]; ring
  rw [this]
  linarith [mul_pos H.q0 H.a0]

/-- The row `NR` without `T`. Here `v = 1 - e / s` and `d = (q - t - e) / S`. -/
theorem row {e v d T u z F X E : ℝ} (ep : 0 < q - t - e) (d0 : 0 ≤ d) (hd : d * S = q - t - e)
    (T0 : 0 < T) (Tx : T ≤ x) (uT : u ≤ r * T) (z0 : 0 ≤ z) (F0 : 0 ≤ F) (X0 : 0 ≤ X) (E0 : 0 ≤ E)
    (nr : 0 ≤ t * (s + T) * ((1 - q) * (1 - v) + v * (X - (q + r * s) * F - z)) +
      (q - t - e) * ((s + T - t) * (X - s * r * F) - E + u * t * F + (s * r + u - (s + T)) * z)) :
    0 ≤ (t * v + (q - t - e) - t * d) * X - (t * v * (q + r * s) + (q - t - e) * r * (s - t)) * F - d * E -
      (t * v + (q - t - e) * w) * z + t * (1 - q) * (1 - v) := by
  have hs : 0 < s + T := add_pos H.s0 T0
  refine nonneg_of_mul_nonneg_right (a := s + T) ?_ hs
  have h1 := mul_nonneg (mul_nonneg d0 (sub_nonneg.2 Tx)) (add_nonneg (mul_nonneg H.t0.le X0) E0)
  have h2 := mul_nonneg (mul_nonneg ep.le (sub_nonneg.2 uT)) (add_nonneg (mul_nonneg H.t0.le F0) z0)
  have h3 : (d * (s + x) - (q - t - e)) * (t * X + E) = 0 := by rw [← H.hS, hd]; ring
  rw [H.hw]
  linear_combination nr + h1 + h2 + h3

/-- `d ≤ v`. -/
theorem dv {e v d : ℝ} (d0 : 0 ≤ d) (hv : v * s = s - e) (hd : d * S = q - t - e) : d ≤ v := by
  refine le_of_mul_le_mul_right (a := s) ?_ H.s0
  nlinarith [mul_nonneg d0 H.x0.le, H.hS, H.q1, H.ht]

theorem be_le {e v d : ℝ} (d0 : 0 ≤ d) (hv : v * s = s - e) (hd : d * S = q - t - e) :
    s * r * (t * v + (q - t - e) - t * d) ≤ t * v * (q + r * s) + (q - t - e) * r * (s - t) := by
  have h := H.dv d0 hv hd
  have h1 : r * x * d ≤ q * v := by
    have a1 : r * x ≤ q := (H.rx.trans H.xq).le
    exact mul_le_mul a1 h d0 H.q0.le
  have h2 := mul_nonneg H.t0.le (sub_nonneg.2 h1)
  have h3 : (d * (s + x) - (q - t - e)) * (t * r) = 0 := by rw [← H.hS, hd]; ring
  linear_combination h2 - h3

/-- The two polynomials at `e = 0` and `2 p e = M` give the inequality between them. -/
theorem between {e v : ℝ} (e0 : 0 < e) (em : 2 * (p * e) < M) (hv : v * s = s - e)
    (T0 : 0 ≤ D * (t * S * K + (q - t) * (S * K - t * K - a * M * S)) * p * s -
      c * P * S * (t * (1 - q) * K + p * s * a * b * (q - t)))
    (T5 : 0 ≤ D * (t * (2 * p * s - M) * S * K + s * (2 * p * (q - t) - M) * (S * K - t * K - a * M * S)) * p * s -
      c * P * S * (t * (1 - q) * (2 * p * s) * K + p * s * a * b * (s * (2 * p * (q - t) - M)))) :
    c * P * S * (t * (1 - q) * K + p * s * a * b * (q - t - e)) ≤
      D * (t * v * S * K + (q - t - e) * (S * K - t * K - a * M * S)) * p * s := by
  refine le_of_mul_le_mul_left (a := s * M) ?_ (mul_pos H.s0 H.M0)
  have h1 := mul_nonneg (mul_nonneg (sub_pos.2 em).le H.s0.le) T0
  have h2 := mul_nonneg e0.le T5
  linear_combination h1 + h2 - M * D * t * S * K * p * s * hv

/-- The lower bound for `W = al - kp d`. -/
theorem W_ge {e v d kp : ℝ} (e0 : 0 < e) (ep : 0 < q - t - e) (hd : d * S = q - t - e)
    (kp0 : 0 ≤ kp) (hkp : kp * (K + p * e) = a * (M - p * e))
    (bt : c * P * S * (t * (1 - q) * K + p * s * a * b * (q - t - e)) ≤
      D * (t * v * S * K + (q - t - e) * (S * K - t * K - a * M * S)) * p * s) :
    c * P * (t * (1 - q) * K + p * s * a * b * (q - t - e)) ≤
      D * p * s * K * ((t * v + (q - t - e) - t * d) - kp * d) := by
  have pe : 0 < p * e := mul_pos H.p0 e0
  have h1 : kp * K ≤ a * M * S := by
    have a1 : kp * K ≤ a * M := by nlinarith [mul_nonneg kp0 pe.le, mul_pos H.a0 pe]
    have a2 := mul_pos H.a0 H.M0
    nlinarith [H.S1]
  have h2 := mul_nonneg ep.le (sub_nonneg.2 h1)
  have h3 : S * (K * ((t * v + (q - t - e) - t * d) - kp * d)) =
      t * v * S * K + (q - t - e) * (S * K - t * K - kp * K) := by
    linear_combination (-(t * K) - kp * K) * hd
  have h4 : 0 ≤ D * p * s := (mul_pos (mul_pos H.D0 H.p0) H.s0).le
  have h5 := mul_nonneg h4 h2
  refine le_of_mul_le_mul_left (a := S) ?_ H.S0
  linear_combination bt + h5 - D * p * s * h3

theorem W_pos {e W : ℝ} (ep : 0 < q - t - e)
    (hW : c * P * (t * (1 - q) * K + p * s * a * b * (q - t - e)) ≤ D * p * s * K * W) : 0 < W := by
  have h1 := mul_pos (mul_pos H.t0 (sub_pos.2 H.q1)) H.K0
  have h2 := mul_pos (mul_pos (mul_pos (mul_pos H.p0 H.s0) H.a0) H.b0) ep
  have h3 := mul_pos (mul_pos H.c0 H.P0) (add_pos h1 h2)
  exact pos_of_mul_pos_right (h3.trans_le hW) (mul_pos (mul_pos (mul_pos H.D0 H.p0) H.s0) H.K0).le

/-- The multiplier of `ML` is at most `c / (s D)`. -/
theorem A2_le {al be W g A2 nu kp d : ℝ} (A0 : 0 ≤ A2) (nu0 : 0 ≤ nu) (kp0 : 0 ≤ kp) (d0 : 0 ≤ d) (hg : g = a + kp)
    (hW : W = al - kp * d) (hbe : s * r * al ≤ be) (hX : A2 * g = nu * W)
    (hF : A2 * (s * (D - a * r)) + nu * be = c) : A2 * (s * D) ≤ c := by
  have h1 : A2 * a ≤ nu * al := by
    have := mul_nonneg A0 kp0
    have := mul_nonneg nu0 (mul_nonneg kp0 d0)
    subst hg hW
    linarith
  have h2 := mul_nonneg (mul_nonneg H.s0.le H.r0.le) (sub_nonneg.2 h1)
  have h3 := mul_nonneg nu0 (sub_nonneg.2 hbe)
  linear_combination h2 + h3 + hF

/-- The coefficient of `F` at `y = 0`. -/
theorem F_nonneg {e v d kp g W A2 nu : ℝ} (e0 : 0 < e) (em : 2 * (p * e) < M) (v1 : v ≤ 1) (hv : v * s = s - e)
    (d0 : 0 ≤ d) (hd : d * S = q - t - e) (kp0 : 0 ≤ kp) (hkp : kp * (K + p * e) = a * (M - p * e)) (hg : g = a + kp)
    (hW : W = (t * v + (q - t - e) - t * d) - kp * d) (W0 : 0 < W)
    (bt : c * P * (t * (1 - q) * K + p * s * a * b * (q - t - e)) ≤ D * p * s * K * W)
    (A0 : 0 ≤ A2) (hA : A2 * (s * D) ≤ c) (hX : A2 * g = nu * W)
    (hF : A2 * (s * (D - a * r)) + nu * (t * v * (q + r * s) + (q - t - e) * r * (s - t)) = c) :
    0 ≤ A2 * N - c + kp * (b * A2 + 1 + P - A2 * D) := by
  have pe : 0 < p * e := mul_pos H.p0 e0
  have hKe : 0 < K + p * e := add_pos H.K0 pe
  have g0 : 0 < g := by rw [hg]; linarith [H.a0]
  have hgK : g * (K + p * e) = a * p * P := by
    rw [hg]; linear_combination hkp + a * H.KM
  have g1 : g * (s * (1 - v)) ≤ P * kp := by
    refine le_of_mul_le_mul_right (a := K + p * e) ?_ hKe
    have h := mul_nonneg (mul_nonneg H.a0.le H.P0.le) (sub_pos.2 em).le
    linear_combination h + (s * (1 - v)) * hgK - P * hkp - a * p * P * hv
  have g2 : g * K ≤ a * p * P := by nlinarith [mul_pos g0 pe]
  have dle : d ≤ q - t - e := by nlinarith [H.S1]
  have q1 : 0 ≤ t * (1 - q) := mul_nonneg H.t0.le (sub_pos.2 H.q1).le
  have Q0 : 0 ≤ t * (1 - q) * (1 - v) + b * kp * d :=
    add_nonneg (mul_nonneg q1 (sub_nonneg.2 v1)) (mul_nonneg (mul_nonneg H.b0.le kp0) d0)
  have h1 : c * g * (t * (1 - q) * (1 - v) + b * kp * d) ≤ D * kp * W * p := by
    refine le_of_mul_le_mul_left (a := s * K) ?_ (mul_pos H.s0 H.K0)
    have a1 := mul_nonneg (mul_nonneg (mul_nonneg H.c0.le q1) H.K0.le) (sub_nonneg.2 g1)
    have a2 : d * (g * K) ≤ (q - t - e) * (a * p * P) :=
      mul_le_mul dle g2 (mul_pos g0 H.K0).le (d0.trans dle)
    have a3 := mul_nonneg (mul_nonneg (mul_nonneg H.c0.le H.b0.le) (mul_nonneg kp0 H.s0.le)) (sub_nonneg.2 a2)
    have a4 := mul_nonneg kp0 (sub_nonneg.2 bt)
    linear_combination a1 + a3 + a4
  -- the bound for `A2` in both places
  have h2 : 0 ≤ A2 * g * (-(t * (1 - q) * (1 - v) + b * kp * d)) + kp * W * (1 + P - A2 * D) := by
    refine nonneg_of_mul_nonneg_right (a := s * D) ?_ (mul_pos H.s0 H.D0)
    have a1 := mul_nonneg (mul_nonneg g0.le Q0) (sub_nonneg.2 hA)
    have a2 := mul_nonneg (mul_nonneg (mul_nonneg kp0 W0.le) H.D0.le) (sub_nonneg.2 hA)
    linear_combination a1 + a2 + h1 - kp * W * D * H.sP
  have h3 : 0 ≤ t * d * (r * x - t) := mul_nonneg (mul_nonneg H.t0.le d0) (sub_pos.2 H.lev).le
  have h4 := mul_nonneg (mul_nonneg A0 g0.le) h3
  have h5 : b * (t * v + (q - t - e) - t * d) - (t * v * (q + r * s) + (q - t - e) * r * (s - t)) =
      t * d * (r * x - t) - t * (1 - q) * (1 - v) := by
    have e2 : q - t - e = d * (s + x) := by rw [← H.hS, hd]
    have e4 := H.ht
    rw [H.hb]
    obtain rfl : s = 1 - t := by linarith
    linear_combination t * r * e2 - t * hv
  refine nonneg_of_mul_nonneg_right (a := W) ?_ W0
  have h6 : W * (A2 * N - c + kp * (b * A2 + 1 + P - A2 * D)) =
      A2 * g * (b * W - (t * v * (q + r * s) + (q - t - e) * r * (s - t))) + kp * W * (1 + P - A2 * D) := by
    linear_combination W * hF + (t * v * (q + r * s) + (q - t - e) * r * (s - t)) * hX - W * A2 * a * H.hb +
      W * A2 * H.hN - W * A2 * b * hg
  rw [h6, hW]
  rw [hW] at h2
  linear_combination h2 + h4 - A2 * g * h5

/-- The lower bound for `mt`. -/
theorem mt_ge {e mt : ℝ} (e0 : 0 < e) (hmt : mt * (K + p * e) = M * D + k * (p * e)) : M * D ≤ mt * K := by
  have pe : 0 < p * e := mul_pos H.p0 e0
  refine le_of_mul_le_mul_right (a := K + p * e) ?_ (add_pos H.K0 pe)
  have h1 : 0 ≤ k * K - M * D := by
    have a1 := mul_nonneg (add_pos H.k0 H.D0).le (mul_pos H.a0 (add_pos H.p0 H.q0)).le
    have a2 : k * K - M * D = (k + D) * (a * (p + q)) := by
      rw [H.hK, H.hM, H.hk, H.ha, H.ht]; ring
    rw [a2]; exact a1
  have h2 := mul_nonneg pe.le h1
  linear_combination h2 - K * hmt

omit H in
/-- An affine function of `A` between `0` and `c / m`. -/
theorem affine_nonneg {m c A u v : ℝ} (c0 : 0 < c) (A0 : 0 ≤ A) (hA : A * m ≤ c) (h0 : 0 ≤ u)
    (h1 : 0 ≤ u * m + v * c) : 0 ≤ u + v * A := by
  refine nonneg_of_mul_nonneg_right (a := c) ?_ c0
  linear_combination mul_nonneg h0 (sub_nonneg.2 hA) + mul_nonneg A0 h1

omit H in
theorem affine_pos {m c A u v : ℝ} (c0 : 0 < c) (A0 : 0 ≤ A) (hA : A * m ≤ c) (h0 : 0 < u)
    (h1 : 0 < u * m + v * c) : 0 < u + v * A := by
  refine pos_of_mul_pos_right (a := c) ?_ c0.le
  rcases A0.eq_or_lt with rfl | A1
  · nlinarith [mul_pos c0 h0]
  · linear_combination mul_nonneg h0.le (sub_nonneg.2 hA) + mul_pos A1 h1

/-- The constant at `y = 0`. -/
theorem const_pos {mt A2 : ℝ} (mt0 : 0 ≤ mt) (hm : M * D ≤ mt * K) (A0 : 0 ≤ A2) (hA : A2 * (s * D) ≤ c)
    (Y2 : 0 ≤ p * D + c * b - s * K) : 0 < D - A2 * (s * D) + mt * (b * A2 + 1 + P - A2 * D) := by
  have h := affine_pos (u := D + mt * (1 + P)) (v := mt * (b - D) - s * D) H.c0 A0 hA
    (add_pos_of_pos_of_nonneg H.D0 (mul_nonneg mt0 (by linarith [H.P0]))) (by
      refine pos_of_mul_pos_right (a := K) ?_ H.K0.le
      have a1 := mul_nonneg (sub_nonneg.2 hm) (add_pos (mul_pos H.b0 H.c0) (mul_pos H.p0 H.D0)).le
      have a2 := mul_nonneg (mul_pos H.D0 H.M0).le Y2
      have a3 := mul_pos (mul_pos (mul_pos H.s0 H.K0) (mul_pos H.D0 H.D0)) H.t0
      have a4 := H.sP
      have a5 := H.hc
      have a6 := H.ht
      linear_combination a1 + a2 + a3 - K * mt * D * a4 + K * s * D * a5 + K * s * D * D * a6)
  linear_combination h

/-- The coefficient of `z` at `y = 0`. -/
theorem z_nonneg {mt A2 : ℝ} (mt0 : 0 ≤ mt) (hm : M * D ≤ mt * K) (A0 : 0 ≤ A2) (hA : A2 * (s * D) ≤ c)
    (Z3 : 0 ≤ K * (s * (D * D) - s * c * (b * r + D * w)) + M * D * (p * D + b * c)) :
    0 ≤ D - A2 * s * (b * r + D * w) + mt * (b * A2 + 1 + P - A2 * D) := by
  have h := affine_nonneg (u := D + mt * (1 + P)) (v := mt * (b - D) - s * (b * r + D * w)) H.c0
    A0 hA
    (add_pos_of_pos_of_nonneg H.D0 (mul_nonneg mt0 (by linarith [H.P0]))).le (by
      refine nonneg_of_mul_nonneg_right (a := K) ?_ H.K0
      have a1 := mul_nonneg (sub_nonneg.2 hm) (add_pos (mul_pos H.b0 H.c0) (mul_pos H.p0 H.D0)).le
      linear_combination a1 + Z3 - K * mt * D * H.sP)
  linear_combination h

/-- The part of the coefficient of `y z` that can be negative. -/
theorem yz_nonneg {mt A2 : ℝ} (hm : M * D ≤ mt * K) (A0 : 0 ≤ A2) (hA : A2 * (s * D) ≤ c)
    (Z4 : 0 ≤ K * (D * (c + p) - c * s * r) + c * M * D) : 0 ≤ 1 + P + A2 * (mt - s * r) := by
  have h := affine_nonneg (u := 1 + P) (v := mt - s * r) H.c0 A0 hA
    (by linarith [H.P0]) (by
      refine nonneg_of_mul_nonneg_right (a := K) ?_ H.K0
      have a1 := mul_nonneg (sub_nonneg.2 hm) H.c0.le
      linear_combination a1 + Z4 - K * D * H.sP)
  linear_combination h

/-- A function of `e` that is concave, from its values at the ends. -/
theorem concave {e : ℝ} (e0 : 0 < e) (em : p * e < M) (co : 0 ≤ k * b * c - s * D * L)
    (G0 : 0 ≤ a * p * P * ((q - t) * s * L + S * (t * (q + r * s) + (q - t) * r * (s - t))) -
      (q * S - (q - t) * t + (q - t) * a) * (K * s * L - c * M * b))
    (G1 : 0 ≤ a * p * (D * (s * (q * a) * s * L + S * (t * (p - s * q) * (q + r * s) + s * (q * a) * r * (s - t))) -
        S * t * (1 - q) * M * c) -
      (t * (p - s * q) * S + s * (q * a) * (S - t) + s * (q * a) * a) * (p * s * D * L - c * M * b)) :
    0 ≤ a * p * P * ((q - t - e) * s * s * L * D + S * D * (t * (s - e) * (q + r * s) + s * (q - t - e) * r * (s - t)) -
        S * c * t * (1 - q) * e) -
      (t * (s - e) * S + (q - t - e) * s * (S - t) + a * s * (q - t - e)) *
        ((K + p * e) * s * L * D - c * b * (M * D + k * (p * e))) := by
  refine nonneg_of_mul_nonneg_right (a := M) ?_ H.M0
  have a1 := mul_nonneg (mul_nonneg (sub_pos.2 em).le (mul_pos H.s0 H.D0).le) G0
  have a2 := mul_nonneg (mul_nonneg e0.le H.P0.le) G1
  have a3 : 0 ≤ t * S + s * (S - t) + s * a := by
    have b1 := mul_pos H.t0 H.S0
    have b2 : 0 < S - t := by linarith [H.hS, H.tx, H.s0]
    have b3 := mul_pos H.s0 b2
    have b4 := mul_pos H.s0 H.a0
    linarith
  have a4 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg e0.le (sub_pos.2 em).le) H.M0.le) a3) co
  have key := add_nonneg (add_nonneg a1 a2) a4
  refine key.trans_eq ?_
  have h1 := H.KM
  have h2 := H.hP
  have h3 := H.hM
  have h4 := H.ha
  have h5 := H.hk
  have h6 := H.ht
  obtain rfl : K = p * P - M := by linarith
  obtain rfl : k = P - D := by linarith
  subst h4
  clear key a1 a2 a3 a4 co G0 G1 h1 h2 h5
  subst h3 h6
  ring

/-- The coefficient of `y` in the constant. -/
theorem slope_nonneg {e v d kp mt g W A2 nu : ℝ} (e0 : 0 < e) (hv : v * s = s - e) (hd : d * S = q - t - e)
    (kp0 : 0 ≤ kp) (hkp : kp * (K + p * e) = a * (M - p * e)) (hmt : mt * (K + p * e) = M * D + k * (p * e))
    (hg : g = a + kp) (hW : W = (t * v + (q - t - e) - t * d) - kp * d) (nu0 : 0 ≤ nu) (hX : A2 * g = nu * W)
    (hF : A2 * (s * (D - a * r)) + nu * (t * v * (q + r * s) + (q - t - e) * r * (s - t)) = c)
    (Gf : 0 ≤ a * p * P * ((q - t - e) * s * s * L * D +
          S * D * (t * (s - e) * (q + r * s) + s * (q - t - e) * r * (s - t)) - S * c * t * (1 - q) * e) -
      (t * (s - e) * S + (q - t - e) * s * (S - t) + a * s * (q - t - e)) *
        ((K + p * e) * s * L * D - c * b * (M * D + k * (p * e)))) :
    0 ≤ D - A2 * (s * D) - nu * (t * (1 - q) * (1 - v)) + mt * b * (A2 + nu * d) := by
  have hKe : 0 < K + p * e := add_pos H.K0 (mul_pos H.p0 e0)
  have g0 : 0 < g := by rw [hg]; linarith [H.a0]
  have hgK : g * (K + p * e) = a * p * P := by
    rw [hg]; linear_combination hkp + a * H.KM
  set be := t * v * (q + r * s) + (q - t - e) * r * (s - t) with hbe
  set gm := t * (1 - q) * (1 - v) with hgm
  set me := M * D + k * (p * e)
  set Ke := K + p * e
  set C1 := D - A2 * (s * D) - nu * gm + mt * b * (A2 + nu * d) with hC
  set al := t * v + (q - t - e) - t * d with hal
  have h1 : c * C1 = A2 * (c * mt * b - s * D * L) + nu * (D * be - c * gm + c * mt * b * d) := by
    have a1 : s * (D - a * r) * D - c * (s * D) = -(s * D * L) := by
      rw [H.hc, H.hL, H.ht]; ring
    rw [hC]
    linear_combination (-D) * hF + A2 * a1
  have h2 : g * (c * C1) = nu * ((al + a * d) * (c * mt * b - s * D * L) + g * (D * be - c * gm + s * D * L * d)) := by
    rw [h1]
    have a1 : W + g * d = al + a * d := by rw [hW, hg]; ring
    linear_combination (c * mt * b - s * D * L) * hX + nu * (c * mt * b - s * D * L) * a1
  have h3 : Ke * (g * (c * C1)) =
      nu * ((al + a * d) * (c * b * me - Ke * s * D * L) + a * p * P * (D * be - c * gm + s * D * L * d)) := by
    rw [h2]
    linear_combination nu * (al + a * d) * c * b * hmt + nu * (D * be - c * gm + s * D * L * d) * hgK
  have b1 : s * S * (al + a * d) = t * (s - e) * S + (q - t - e) * s * (S - t) + a * s * (q - t - e) := by
    rw [hal]; linear_combination t * S * hv + (a * s - s * t) * hd
  have b2 : s * S * be = S * (t * (s - e) * (q + r * s) + s * (q - t - e) * r * (s - t)) := by
    rw [hbe]; linear_combination S * t * (q + r * s) * hv
  have b3 : s * S * gm = S * t * (1 - q) * e := by
    rw [hgm]; linear_combination (-(S * t * (1 - q))) * hv
  refine nonneg_of_mul_nonneg_right (a := s * S * Ke * g * c) ?_
    (mul_pos (mul_pos (mul_pos (mul_pos H.s0 H.S0) hKe) g0) H.c0)
  have h4 := mul_nonneg nu0 Gf
  refine h4.trans_eq ?_
  linear_combination (-(s * S)) * h3 - nu * (c * b * me - Ke * s * D * L) * b1 - nu * a * p * P * D * b2 +
    nu * a * p * P * c * b3 - nu * a * p * P * s * D * L * s * hd

/-- The multipliers. -/
theorem multipliers {W g be : ℝ} (W0 : 0 < W) (g0 : 0 < g) (be0 : 0 ≤ be) :
    ∃ A2 nu : ℝ, 0 < A2 ∧ 0 < nu ∧ A2 * g = nu * W ∧ A2 * (s * (D - a * r)) + nu * be = c := by
  have h1 : 0 < s * (D - a * r) * W + g * be :=
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos H.s0 H.arD) W0) (mul_nonneg g0.le be0)
  refine ⟨c * W / (s * (D - a * r) * W + g * be), c * g / (s * (D - a * r) * W + g * be),
    div_pos (mul_pos H.c0 W0) h1, div_pos (mul_pos H.c0 g0) h1, by ring, ?_⟩
  have h2 : c * W / (s * (D - a * r) * W + g * be) * (s * (D - a * r)) + c * g / (s * (D - a * r) * W + g * be) * be =
      c * (s * (D - a * r) * W + g * be) / (s * (D - a * r) * W + g * be) := by ring
  rw [h2, mul_div_cancel_right₀ _ h1.ne']

/-- The combination. -/
theorem combination {al be gm ze d kp mt g W A2 nu Y z F X E : ℝ} (hg : g = a + kp) (hW : W = al - kp * d)
    (mt0 : 0 ≤ mt) (d0 : 0 ≤ d) (ze0 : 0 ≤ ze)
    (A0 : 0 ≤ A2) (nu0 : 0 ≤ nu) (hA : A2 * (s * D) ≤ c)
    (hX : A2 * g = nu * W) (hF : A2 * (s * (D - a * r)) + nu * be = c)
    (fF : 0 ≤ A2 * N - c + kp * (b * A2 + 1 + P - A2 * D))
    (fc : 0 < D - A2 * (s * D) + mt * (b * A2 + 1 + P - A2 * D))
    (fz : 0 ≤ D - A2 * s * (b * r + D * w) + mt * (b * A2 + 1 + P - A2 * D))
    (fyz : 0 ≤ 1 + P + A2 * (mt - s * r))
    (fy : 0 ≤ D - A2 * (s * D) - nu * gm + mt * b * (A2 + nu * d))
    (bY : b < Y) (z0 : 0 ≤ z) (F0 : 0 ≤ F) (rA : 0 ≤ X - b * F)
    (ten : 0 ≤ E - kp * X - mt * (b + z))
    (ml : 0 ≤ s * D * Y + s * (Y * r + D * w) * z - s * ((D - a * r) * Y - b * D) * F - (a * Y + s * D) * X - (Y - D) * E)
    (nr : 0 ≤ al * X - be * F - d * E - ze * z + gm) :
    0 < (1 + P) * (E + (Y - b) * z) - c * (X + (Y - b) * F) + D * (Y + z) := by
  have y0 : 0 ≤ Y - b := (sub_pos.2 bY).le
  have t1 : 0 ≤ 1 + P - A2 * D := by
    refine nonneg_of_mul_nonneg_right (a := s) ?_ H.s0
    linear_combination hA + H.p0.le - H.sP
  have tc : 0 ≤ Y * A2 + 1 + P - A2 * D + (Y - b) * nu * d := by
    have a1 := mul_nonneg (H.b0.trans bY).le A0
    have a2 := mul_nonneg (mul_nonneg y0 nu0) d0
    linarith
  have c1 := mul_nonneg A0 ml
  have c2 := mul_nonneg (mul_nonneg y0 nu0) nr
  have c3 := mul_nonneg tc ten
  have c4 := mul_nonneg (add_nonneg fF (mul_nonneg (mul_nonneg A0 H.a0.le) (mul_nonneg H.r0.le H.s0.le))) rA
  have c5 := mul_nonneg (mul_nonneg H.b0.le fF) F0
  have c6 := mul_nonneg fz z0
  have c7 := mul_nonneg (mul_nonneg y0 fyz) z0
  have c8 := mul_nonneg (mul_nonneg (mul_nonneg y0 nu0) (add_nonneg ze0 (mul_nonneg d0 mt0))) z0
  have c9 := mul_nonneg y0 fy
  have c10 := mul_pos H.b0 fc
  have e1 : N = a * b - a * r * s + s * D := by rw [H.hN, H.hb]; ring
  subst hg hW e1
  linear_combination c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 - (Y - b) * X * hX - (Y - b) * F * hF

/-- **The second case**, in letters. -/
theorem goal_pos {e T u Y z F X E : ℝ} (e0 : 0 < e) (es : e < s) (em : p * e < M)
    (neg : D * (N * (K + p * e) + b * (a * (M - p * e))) < c * (s * D * (K + p * e) - b * (M * D + k * (p * e))))
    (l1 : 0 ≤ p * D * N - c * (p * s * D - M * b))
    (ph5 : 0 ≤ D * (b * (a * p * P + c * M) - K * s * L) + P * (p * D * N - c * (p * s * D - M * b)))
    (co : 0 ≤ k * b * c - s * D * L)
    (G0 : 0 ≤ a * p * P * ((q - t) * s * L + S * (t * (q + r * s) + (q - t) * r * (s - t))) -
      (q * S - (q - t) * t + (q - t) * a) * (K * s * L - c * M * b))
    (G1 : 0 ≤ a * p * (D * (s * (q * a) * s * L + S * (t * (p - s * q) * (q + r * s) + s * (q * a) * r * (s - t))) -
        S * t * (1 - q) * M * c) -
      (t * (p - s * q) * S + s * (q * a) * (S - t) + s * (q * a) * a) * (p * s * D * L - c * M * b))
    (Y2 : b * (a * p * P + c * M) - K * s * L < 0 → 0 ≤ p * D + c * b - s * K)
    (Z3 : b * (a * p * P + c * M) - K * s * L < 0 →
      0 ≤ K * (s * (D * D) - s * c * (b * r + D * w)) + M * D * (p * D + b * c))
    (Z4 : b * (a * p * P + c * M) - K * s * L < 0 → 0 ≤ K * (D * (c + p) - c * s * r) + c * M * D)
    (T0 : b * (a * p * P + c * M) - K * s * L < 0 →
      0 ≤ D * (t * S * K + (q - t) * (S * K - t * K - a * M * S)) * p * s -
        c * P * S * (t * (1 - q) * K + p * s * a * b * (q - t)))
    (T5 : b * (a * p * P + c * M) - K * s * L < 0 →
      0 ≤ D * (t * (2 * p * s - M) * S * K + s * (2 * p * (q - t) - M) * (S * K - t * K - a * M * S)) * p * s -
        c * P * S * (t * (1 - q) * (2 * p * s) * K + p * s * a * b * (s * (2 * p * (q - t) - M))))
    (T1 : 0 < T) (Tx : T ≤ x) (uT : u ≤ r * T) (bY : b < Y)
    (z0 : 0 ≤ z) (F0 : 0 ≤ F) (X0 : 0 ≤ X) (E0 : 0 ≤ E) (rA : 0 ≤ X - b * F)
    (ten : 0 ≤ (K + p * e) * E - a * (M - p * e) * X - (M * D + k * (p * e)) * (b + z))
    (ml : 0 ≤ s * D * Y + s * (Y * r + D * w) * z - s * ((D - a * r) * Y - b * D) * F - (a * Y + s * D) * X - (Y - D) * E)
    (nr : 0 ≤ t * (s + T) * ((1 - q) * (e / s) + (1 - e / s) * (X - (q + r * s) * F - z)) +
      (q - t - e) * ((s + T - t) * (X - s * r * F) - E + u * t * F + (s * r + u - (s + T)) * z)) :
    0 < (1 + P) * (E + (Y - b) * z) - c * (X + (Y - b) * F) + D * (Y + z) := by
  obtain ⟨em2, fz⟩ := H.half e0 em l1 ph5 neg
  have pe : 0 < p * e := mul_pos H.p0 e0
  have hKe : 0 < K + p * e := add_pos H.K0 pe
  have ep := H.eps0 em
  obtain ⟨v, hv'⟩ : ∃ v, v = 1 - e / s := ⟨_, rfl⟩
  have hs := H.s0
  have hv : v * s = s - e := by rw [hv']; field_simp
  have v0 : 0 < v := pos_of_mul_pos_left (by rw [hv]; linarith) hs.le
  have v1 : v ≤ 1 := by rw [hv']; linarith [div_pos e0 hs]
  have hes : e / s = 1 - v := by rw [hv']; ring
  obtain ⟨d, hd'⟩ : ∃ d, d = (q - t - e) / S := ⟨_, rfl⟩
  have hd : d * S = q - t - e := by rw [hd']; exact div_mul_cancel₀ _ H.S0.ne'
  have d0 : 0 ≤ d := by rw [hd']; exact (div_pos ep H.S0).le
  obtain ⟨kp, hkp'⟩ : ∃ kp, kp = a * (M - p * e) / (K + p * e) := ⟨_, rfl⟩
  have hkp : kp * (K + p * e) = a * (M - p * e) := by rw [hkp']; exact div_mul_cancel₀ _ hKe.ne'
  have kp0 : 0 ≤ kp := by rw [hkp']; exact (div_pos (mul_pos H.a0 (sub_pos.2 em)) hKe).le
  obtain ⟨mt, hmt'⟩ : ∃ mt, mt = (M * D + k * (p * e)) / (K + p * e) := ⟨_, rfl⟩
  have hmt : mt * (K + p * e) = M * D + k * (p * e) := by rw [hmt']; exact div_mul_cancel₀ _ hKe.ne'
  have mt0 : 0 ≤ mt := by
    rw [hmt']; exact (div_pos (add_pos (mul_pos H.M0 H.D0) (mul_pos H.k0 pe)) hKe).le
  have ten' : 0 ≤ E - kp * X - mt * (b + z) := by
    refine nonneg_of_mul_nonneg_right (a := K + p * e) ?_ hKe
    linear_combination ten + X * hkp + (b + z) * hmt
  have nr' := H.row (v := v) ep d0 hd T1 Tx uT z0 F0 X0 E0 (by rw [hes, sub_sub_cancel] at nr; exact nr)
  have hbe := H.be_le d0 hv hd
  have hW := H.W_ge (v := v) e0 ep hd kp0 hkp (H.between e0 em2 hv (T0 fz) (T5 fz))
  have W0 := H.W_pos ep hW
  have be0 : 0 ≤ t * v * (q + r * s) + (q - t - e) * r * (s - t) := by
    refine le_trans (mul_nonneg (mul_pos hs H.r0).le ?_) hbe
    linarith [mul_nonneg kp0 d0]
  have g0 : 0 < a + kp := by linarith [H.a0]
  obtain ⟨A2, nu, A0, nu0, hX, hF⟩ := H.multipliers W0 g0 be0
  have hA := H.A2_le A0.le nu0.le kp0 d0 rfl rfl hbe hX hF
  have hm := H.mt_ge e0 hmt
  exact H.combination rfl rfl mt0 d0 (add_nonneg (mul_pos H.t0 v0).le (mul_pos ep H.w0).le) A0.le nu0.le hA hX hF
    (H.F_nonneg e0 em2 v1 hv d0 hd kp0 hkp rfl rfl W0 hW A0.le hA hX hF)
    (H.const_pos mt0 hm A0.le hA (Y2 fz)) (H.z_nonneg mt0 hm A0.le hA (Z3 fz))
    (H.yz_nonneg hm A0.le hA (Z4 fz))
    (H.slope_nonneg e0 hv hd kp0 hkp hmt rfl rfl nu0.le hX hF (H.concave e0 em co G0 G1))
    bY z0 F0 rA ten' ml nr'

end Letters

open TricappedCornerOne in
/-- **The second case of the inequality.** -/
theorem caseTwo : CaseTwo := by
  intro p q r s D t a b w x h P J G M c L S N K₀ Fz H I e θ K kp mt Y κ T u z F X E V neg
  have hJ := H.hJ
  have hh := H.hh
  have hFz := H.hF
  subst hJ hh hFz
  have p0 : 0 < p := H.s0.trans H.sp
  have t0 : 0 < t := by linarith [H.ht, H.sp, H.p1]
  have x0 : 0 < x := pos_of_mul_pos_right (t0.trans H.lev) H.r0.le
  have D0 : 0 < D := by linarith [H.hx, x0, H.q1]
  have q0 : 0 < q := by linarith [H.hx, x0, H.D1]
  have b0 : 0 < b := by linarith [H.hb, mul_pos H.r0 H.s0]
  have G0 : 0 < G := by rw [H.hG, H.hw]; linarith [H.r0, mul_pos q0 (sub_pos.2 H.r1)]
  have M0 : 0 < M := pos_of_mul_pos_left ((mul_pos q0 (mul_pos b0 D0)).trans H.wall) G0.le
  have Lt : Letters p q r s D t a w b x M (p + q - 1) P c L S K₀ N :=
    ⟨H.s0, H.sp, H.p1, H.q1, H.r0, H.r1, H.D1, H.lev, M0, H.ht, H.ha, H.hw, H.hb, H.hx, H.hM, rfl, H.hP, H.hc, H.hL, H.hS, H.hK, H.hN⟩
  have hK : K = K₀ + p * e := by linear_combination V.hK - V.hθ - θ * Lt.KM
  have hKe : 0 < K := by rw [hK]; exact add_pos Lt.K0 (mul_pos p0 V.e0)
  have hkp : kp * K = a * (M - p * e) := by linear_combination V.hkp + a * V.hθ
  have hmt : mt * K = M * D + (p + q - 1) * (p * e) := by
    linear_combination V.hmt - (p + q - 1) * V.hθ + M * θ * H.hP
  have neg' := mul_pos hKe (sub_pos.2 neg)
  have th1 : θ < 1 := by
    refine lt_of_le_of_ne V.θ1 fun h1 => ?_
    have e1 : K = p * P := by rw [V.hK, h1]; ring
    have e2 := V.hkp
    have e3 := V.hmt
    rw [h1] at e2 e3
    have h2 := mul_nonneg Lt.P0.le I.l1
    have h3 : K * (c * (s * D - b * mt) - D * (N + b * kp)) = -(P * (p * D * N - c * (p * s * D - M * b))) := by
      linear_combination (c * s * D - D * N) * e1 - c * b * e3 - D * b * e2
    linarith
  have em : p * e < M := by
    rw [V.hθ]; linarith [mul_pos (sub_pos.2 th1) M0]
  have hT : 0 < T := pos_of_mul_pos_right ((t0.trans_le V.tu).trans V.uT) H.r0.le
  have Y0 : 0 < Y := b0.trans V.bY
  refine Lt.goal_pos V.e0 V.es em ?_ I.l1 I.ph5 I.co I.G0 I.G1 I.Y2 ?_ I.Z4 I.T0 I.T5 hT V.Tx V.uT.le V.bY V.z0 V.F0 V.X0 V.E0
    (sub_nonneg.2 V.A) ?_ ?_ ?_
  · rw [← hK]
    linear_combination neg' - D * b * hkp - c * b * hmt
  · intro h
    linear_combination I.Z3 h
  · rw [← hK]
    linear_combination mul_nonneg hKe.le (sub_nonneg.2 V.ten) - X * hkp - (b + z) * hmt
  · have h1 := mul_nonneg Y0.le V.ML
    linear_combination h1 + (-(s * w * z) - s * b * F + s * X - E) * V.hκ - s * Y * z * H.hw + X * Y * H.ha
  · have h1 := V.NR (Lt.eps0 em)
    linear_combination h1 + (q - t - e) * (X - s * r * F) * H.ht

end MinimalityExtra.CornerOneSecondCase
