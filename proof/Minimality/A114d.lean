module

public import Mathlib
public import Minimality.A118core

@[expose] public section

set_option autoImplicit false

namespace Minimality.A114d

/-- pure-real model of A114 (5),(6),(20),(22),(23) at `V = 0` (sec. 3c/3d inputs). `σ = 1-θ`, `η = 1-lam`. -/
structure Sc4 (p m h κ u v0 R lam θ d Q D4 R0 L : ℝ) : Prop where
  hp : 0 < p
  hl0 : 0 < lam
  hl1 : lam < 1
  hθ0 : 0 < θ
  hθ1 : θ < 1
  hh : 0 < h
  hhη : h ≤ 1 - lam
  hκ0 : 0 ≤ κ
  hκm : κ < m
  hmL : m ≤ lam
  hd : 0 < d
  hD4 : 0 < D4
  hD4d : D4 ≤ d
  hR0 : 0 ≤ R0
  hu : 1 < u
  hv0 : 0 < v0
  hv01 : v0 < 1
  hRv : v0 ≤ R
  e1 : lam * u = v0 * (u - (1 - lam))
  e2 : R * u = v0 * (u + κ)
  ep : p * u = v0 * u - m * (u - v0)
  hRp : R ≤ p + m
  hup : u ≤ p + h
  hQv : Q ≤ lam * (θ - lam)
  hQη : Q ≤ (1 - lam) * (R * (1 - θ) + κ * θ)
  eQ : Q = p * d * (R0 + θ * (1 - θ))
  hsd : (1 - θ) * d ≤ m
  htd : θ * d ≤ h
  hpd : p * d * R0 ≤ m * h
  k4 : h * R ≤ p * d * (R0 + θ)
  hQhR : h * R * (1 - θ) ≤ Q
  hQmu : m * u * θ ≤ Q
  hpL1 : p * L < 1
  hpL : lam ≤ v0 * (p * L)
  hL0 : 0 < L

variable {p m h κ u v0 R lam θ d Q D4 R0 L : ℝ}

theorem Q_pos4 (c : Sc4 p m h κ u v0 R lam θ d Q D4 R0 L) : 0 < Q := by
  rw [c.eQ]; have := c.hR0; have := c.hθ0; have := c.hθ1
  have : 0 < R0 + θ * (1 - θ) := by nlinarith [mul_pos c.hθ0 (sub_pos.2 c.hθ1)]
  exact mul_pos (mul_pos c.hp c.hd) this

theorem m_pos4 (c : Sc4 p m h κ u v0 R lam θ d Q D4 R0 L) : 0 < m := lt_of_le_of_lt c.hκ0 c.hκm

theorem m_le4 (c : Sc4 p m h κ u v0 R lam θ d Q D4 R0 L) : m ≤ lam * (1 - lam) := by
  have hQ := Q_pos4 c
  have h1 : m * u * θ ≤ lam * (θ - lam) := le_trans c.hQmu c.hQv
  have hm := m_pos4 c
  have h2 : m * θ ≤ m * u * θ := by nlinarith [mul_pos hm c.hθ0, c.hu]
  have h3 : m * θ ≤ lam * (θ - lam) := le_trans h2 h1
  -- m θ ≤ λ(θ - λ) ≤ λ(1-λ) θ  (θ - λ ≤ θ(1-λ) since λθ ≤ λ... θ-λ ≤ θ - λθ)
  have h4 : lam * (θ - lam) ≤ lam * (1 - lam) * θ := by nlinarith [mul_pos c.hl0 c.hθ0, mul_pos c.hl0 (sub_pos.2 c.hθ1)]
  have := le_trans h3 h4
  exact le_of_mul_le_mul_right (by linarith) c.hθ0

theorem p_lt_v04 (c : Sc4 p m h κ u v0 R lam θ d Q D4 R0 L) : p < v0 := by
  have := m_pos4 c
  have h1 : p * u < v0 * u := by nlinarith [c.ep, c.hu, c.hv01]
  exact lt_of_mul_lt_mul_right h1 (by linarith [c.hu])

theorem p_ge4 (c : Sc4 p m h κ u v0 R lam θ d Q D4 R0 L) : v0 - m ≤ p := by
  have := m_pos4 c
  nlinarith [c.ep, c.hu, c.hv0, c.hv01, mul_pos this c.hv0]

/-- (25) -/
theorem X4_ge4
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) :
    (R * (1 - θ) + κ * θ) + L * (Q + κ * (R + D4 * θ)) ≤ D4 * R0 + κ * θ := by linarith

theorem Y4_sub4 (hD : h * (1 - θ) - p * R0 < L * (Q - κ * (p * θ + h))) (hD4 : 0 < D4) :
    (Q + h * (D4 * (1 - θ) - κ)) - p * (D4 * R0 + κ * θ) < (1 + D4 * L) * (Q - κ * (p * θ + h)) := by
  nlinarith [mul_lt_mul_of_pos_left hD hD4]

theorem Y4_lt_p1_4 (c : Sc4 p m h κ u v0 R lam θ d Q D4 R0 L)
    (hD : h * (1 - θ) - p * R0 < L * (Q - κ * (p * θ + h)))
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) :
    Q + h * (D4 * (1 - θ) - κ) < (p + 1) * (D4 * R0 + κ * θ) := by
  have hs := Y4_sub4 hD c.hD4
  have hX := X4_ge4 hG
  have hQ := Q_pos4 c
  have hσ : 0 < 1 - θ := sub_pos.2 c.hθ1
  have hB : 0 ≤ R * (1 - θ) + κ * θ := by nlinarith [mul_pos (lt_of_lt_of_le c.hv0 c.hRv) hσ, mul_nonneg c.hκ0 c.hθ0.le]
  have hQB : Q ≤ R * (1 - θ) + κ * θ := by nlinarith [c.hQη, c.hl0, c.hl1]
  have hD4L : D4 ≤ 1 := by
    have := le_trans c.hD4d (show d ≤ 1 by nlinarith [c.hsd, c.htd, c.hhη, c.hmL])
    exact this
  have hLQ : 0 ≤ L * (κ * (R + D4 * θ)) := by
    have : 0 ≤ R + D4 * θ := by nlinarith [lt_of_lt_of_le c.hv0 c.hRv, mul_pos c.hD4 c.hθ0]
    exact mul_nonneg c.hL0.le (mul_nonneg c.hκ0 this)
  by_cases hT : Q - κ * (p * θ + h) ≤ 0
  · have : (1 + D4 * L) * (Q - κ * (p * θ + h)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (by nlinarith [c.hL0, c.hD4]) hT
    have hX0 : 0 ≤ D4 * R0 + κ * θ := by nlinarith [mul_nonneg c.hκ0 c.hθ0.le, mul_nonneg c.hD4.le c.hR0]
    nlinarith
  · push Not at hT
    have h1 : (1 + D4 * L) * (Q - κ * (p * θ + h)) ≤ (1 + D4 * L) * Q := by
      apply mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg c.hκ0 (show 0 ≤ p * θ + h by nlinarith [mul_pos c.hp c.hθ0, c.hh])]) (by nlinarith [c.hL0, c.hD4])
    have h2 : (1 + D4 * L) * Q ≤ Q + L * Q := by nlinarith [mul_nonneg c.hL0.le hQ.le, mul_nonneg (sub_nonneg.2 hD4L) (mul_nonneg c.hL0.le hQ.le)]
    nlinarith [mul_nonneg c.hL0.le hQ.le]


theorem K_gt_one4 (c : Sc4 p m h κ u v0 R lam θ d Q D4 R0 L) {K : ℝ}
    (hK : K * v0 = (u - h) * v0 + h * u) : 1 < K := by
  have : v0 < K * v0 := by nlinarith [c.hh, c.hu, c.hv0, c.hv01]
  by_contra hc; push Not at hc
  nlinarith [c.hv0]

theorem K_ge_p1_4 (c : Sc4 p m h κ u v0 R lam θ d Q D4 R0 L) {K : ℝ}
    (hK : K * v0 = (u - h) * v0 + h * u) (hv : v0 ≤ 1 / 2) : p + 1 ≤ K := by
  have hp := p_lt_v04 c
  have h1 : u - p ≤ h := by linarith [c.hup]
  have key : (p + 1) * v0 ≤ K * v0 := by
    have e : K * v0 = u * v0 + h * (u - v0) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ u - v0 by linarith [c.hu, c.hv01]), c.hp, c.hu]
  exact le_of_mul_le_mul_right key c.hv0

theorem final28 (c : Sc4 p m h κ u v0 R lam θ d Q D4 R0 L) {K : ℝ}
    (hK : K * v0 = (u - h) * v0 + h * u) (hv : 1 / 2 < v0) :
    h * ((1 - lam) * (1 - p * L) - p) < p * θ * (K - (1 - lam)) := by
  have hσ : 0 < 1 - θ := sub_pos.2 c.hθ1
  have s1 : h * (1 - θ) * v0 < lam * θ := by
    have a : h * (1 - θ) * v0 ≤ h * (1 - θ) * R := mul_le_mul_of_nonneg_left c.hRv (by nlinarith [c.hh])
    nlinarith [c.hQhR, c.hQv, mul_pos c.hl0 c.hl0]
  have s2 : h * p * (1 - θ) * (1 - v0) < p * θ * lam := by
    have : h * (1 - θ) * (1 - v0) ≤ h * (1 - θ) * v0 :=
      mul_le_mul_of_nonneg_left (by linarith) (by nlinarith [c.hh])
    nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_lt this s1) c.hp]
  have s3 : (1 - lam) * v0 * (1 - p * L) ≤ p := by
    have a := p_ge4 c
    have b := m_le4 c
    have e : (1 - lam) * v0 * (1 - p * L) ≤ (1 - lam) * (v0 - lam) := by
      nlinarith [mul_le_mul_of_nonneg_left c.hpL (show 0 ≤ 1 - lam by linarith [c.hl1])]
    nlinarith [mul_pos c.hl0 c.hv0]
  have s4 : lam + h * (1 - v0) ≤ v0 * (K - (1 - lam)) := by
    have : v0 * (K - (1 - lam)) = v0 * (u - h - (1 - lam)) + h * u := by linarith
    nlinarith [c.e1, mul_nonneg c.hh.le (sub_nonneg.2 c.hu.le), mul_nonneg c.hl0.le (sub_nonneg.2 c.hu.le)]
  have hpθ : 0 < p * θ := mul_pos c.hp c.hθ0
  have t1 := mul_le_mul_of_nonneg_left s4 hpθ.le
  have t2 := mul_le_mul_of_nonneg_left s3 c.hh.le
  have : v0 * (h * ((1 - lam) * (1 - p * L) - p)) < v0 * (p * θ * (K - (1 - lam))) := by
    nlinarith
  exact lt_of_mul_lt_mul_left this c.hv0.le


/-- (26) -/
theorem eq26_4 (c : Sc4 p m h κ u v0 R lam θ d Q D4 R0 L)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) :
    (p * (1 - θ) + p * L * κ) * (R + d * θ) ≤ (1 - p * L) * Q := by
  have hR : 0 < R := lt_of_lt_of_le c.hv0 c.hRv
  have hσ : 0 < 1 - θ := sub_pos.2 c.hθ1
  have hQ := Q_pos4 c
  have hG0 : 0 < R * (1 - θ) + L * (Q + κ * R) := by
    have := mul_nonneg c.hL0.le (mul_nonneg c.hκ0 hR.le)
    nlinarith [mul_pos hR hσ, mul_pos c.hL0 hQ]
  have e : D4 * (R * (1 - θ) - d * R0 + L * (Q + κ * (R + d * θ)))
      = (R * (1 - θ) + L * (Q + κ * R)) * (D4 - d) + d * (R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ))) := by
    ring
  have h1 : D4 * (R * (1 - θ) - d * R0 + L * (Q + κ * (R + d * θ))) ≤ 0 := by
    rw [e]
    nlinarith [mul_nonneg hG0.le (sub_nonneg.2 c.hD4d), mul_nonneg c.hd.le (neg_nonneg.2 hG)]
  have h2 : R * (1 - θ) - d * R0 + L * (Q + κ * (R + d * θ)) ≤ 0 := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos c.hD4 hc]
  have e2 : p * (R * (1 - θ) - d * R0 + L * (Q + κ * (R + d * θ)))
      = (p * (1 - θ) + p * L * κ) * (R + d * θ) - (1 - p * L) * Q + (Q - p * d * (R0 + θ * (1 - θ))) := by ring
  have hq0 : Q - p * d * (R0 + θ * (1 - θ)) = 0 := sub_eq_zero.2 c.eQ
  rw [hq0, add_zero] at e2
  nlinarith [mul_nonpos_of_nonneg_of_nonpos c.hp.le h2]

theorem YK_big4 (c : Sc4 p m h κ u v0 R lam θ d Q D4 R0 L) {K : ℝ}
    (hK : K * v0 = (u - h) * v0 + h * u) (hv : 1 / 2 < v0)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) :
    Q + h * (D4 * (1 - θ) - κ) < K * (D4 * R0 + κ * θ) := by
  have hR : 0 < R := lt_of_lt_of_le c.hv0 c.hRv
  have hσ : 0 < 1 - θ := sub_pos.2 c.hθ1
  have hη : 0 < 1 - lam := sub_pos.2 c.hl1
  have hQ := Q_pos4 c
  have hX := X4_ge4 hG
  have hK1 := K_gt_one4 c hK
  have h26 := eq26_4 c hG
  have hS : 0 ≤ R + d * θ := by nlinarith [mul_pos c.hd c.hθ0]
  have hpσS : p * (1 - θ) * (R + d * θ) ≤ (1 - p * L) * Q := by
    nlinarith [mul_nonneg (mul_nonneg c.hp.le (mul_nonneg c.hL0.le c.hκ0)) hS]
  have hBη : Q ≤ (1 - lam) * (R * (1 - θ) + κ * θ) := c.hQη
  have hB : 0 < R * (1 - θ) + κ * θ := by nlinarith [mul_pos hR hσ, mul_nonneg c.hκ0 c.hθ0.le]
  have hLQ : 0 ≤ L * (Q + κ * (R + D4 * θ)) := by
    have : 0 ≤ R + D4 * θ := by nlinarith [mul_pos c.hD4 c.hθ0]
    exact mul_nonneg c.hL0.le (by nlinarith [mul_nonneg c.hκ0 this])
  have hX0 : R * (1 - θ) + κ * θ ≤ D4 * R0 + κ * θ := by linarith
  -- key: p η θ (dσ - κ) ≤ Q N, N = η(1-pL) - p
  have key : p * (1 - lam) * (θ * (d * (1 - θ) - κ))
      ≤ Q * ((1 - lam) * (1 - p * L) - p) := by
    have e : θ * (d * (1 - θ) - κ) = (1 - θ) * (R + d * θ) - (R * (1 - θ) + κ * θ) := by ring
    rw [show p * (1 - lam) * (θ * (d * (1 - θ) - κ)) = (1 - lam) * (p * (1 - θ) * (R + d * θ)) - p * ((1 - lam) * (R * (1 - θ) + κ * θ)) by rw [e]; ring]
    nlinarith [mul_le_mul_of_nonneg_left hpσS hη.le, mul_le_mul_of_nonneg_left hBη c.hp.le]
  have hpηθ : 0 < p * (1 - lam) * θ := mul_pos (mul_pos c.hp hη) c.hθ0
  have hKX : K * (R * (1 - θ) + κ * θ) ≤ K * (D4 * R0 + κ * θ) :=
    mul_le_mul_of_nonneg_left hX0 (by linarith)
  by_cases hN : (1 - lam) * (1 - p * L) - p < 0
  · have hz : d * (1 - θ) - κ < 0 := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg (mul_nonneg c.hp.le hη.le) (mul_nonneg c.hθ0.le hc), mul_pos hQ (neg_pos.2 hN)]
    have hz4 : D4 * (1 - θ) - κ ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_right c.hD4d hσ.le]
    have hQB : Q ≤ R * (1 - θ) + κ * θ := by nlinarith [mul_pos c.hl0 hB]
    have hXK : D4 * R0 + κ * θ < K * (D4 * R0 + κ * θ) := by
      nlinarith [mul_pos (show 0 < K - 1 by linarith) (show 0 < D4 * R0 + κ * θ by linarith)]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos c.hh.le hz4]
  · push Not at hN
    have f := final28 c hK hv
    have hz : D4 * (1 - θ) - κ ≤ d * (1 - θ) - κ := by nlinarith [mul_le_mul_of_nonneg_right c.hD4d hσ.le]
    have a1 : p * (1 - lam) * θ * (Q + h * (D4 * (1 - θ) - κ)) ≤ Q * (p * (1 - lam) * θ + h * ((1 - lam) * (1 - p * L) - p)) := by
      have t1 := mul_le_mul_of_nonneg_left hz (mul_nonneg hpηθ.le c.hh.le)
      have t2 := mul_le_mul_of_nonneg_left key c.hh.le
      linarith [t1, t2]
    have a2 : Q * (p * (1 - lam) * θ + h * ((1 - lam) * (1 - p * L) - p)) < Q * (p * θ * K) := by
      apply mul_lt_mul_of_pos_left _ hQ
      linarith [f, show p * θ * (K - (1 - lam)) = p * θ * K - p * (1 - lam) * θ by ring]
    have hk0 : 0 ≤ p * θ * K := mul_nonneg (mul_pos c.hp c.hθ0).le (by linarith)
    have a3 : p * θ * K * Q ≤ p * (1 - lam) * θ * (K * (R * (1 - θ) + κ * θ)) := by
      have t := mul_le_mul_of_nonneg_left hBη hk0
      calc p * θ * K * Q ≤ p * θ * K * ((1 - lam) * (R * (1 - θ) + κ * θ)) := t
        _ = _ := by ring
    have a4 : p * (1 - lam) * θ * (K * (R * (1 - θ) + κ * θ)) ≤ p * (1 - lam) * θ * (K * (D4 * R0 + κ * θ)) :=
      mul_le_mul_of_nonneg_left hKX hpηθ.le
    have e : Q * (p * θ * K) = p * θ * K * Q := by ring
    have : p * (1 - lam) * θ * (Q + h * (D4 * (1 - θ) - κ)) < p * (1 - lam) * θ * (K * (D4 * R0 + κ * θ)) := by
      exact lt_of_le_of_lt a1 (lt_of_lt_of_le a2 (by rw [e]; exact le_trans a3 a4))
    exact lt_of_mul_lt_mul_left this hpηθ.le

/-- 3c scalar sign 1: `Y4 < K X4`. -/
theorem YK4 (c : Sc4 p m h κ u v0 R lam θ d Q D4 R0 L) {K : ℝ}
    (hK : K * v0 = (u - h) * v0 + h * u)
    (hD : h * (1 - θ) - p * R0 < L * (Q - κ * (p * θ + h)))
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) :
    Q + h * (D4 * (1 - θ) - κ) < K * (D4 * R0 + κ * θ) := by
  by_cases hv : v0 ≤ 1 / 2
  · have h1 := Y4_lt_p1_4 c hD hG
    have h2 := K_ge_p1_4 c hK hv
    have hX : 0 ≤ D4 * R0 + κ * θ := by nlinarith [mul_nonneg c.hκ0 c.hθ0.le, mul_nonneg c.hD4.le c.hR0]
    nlinarith
  · exact YK_big4 c hK (not_le.1 hv) hG


/-- (29): `(1+dL) T' > b0 A0` -/
theorem eq29_4 (c : Sc4 p m h κ u v0 R lam θ d Q D4 R0 L)
    (hD : h * (1 - θ) - p * R0 < L * (Q - κ * (p * θ + h))) :
    (d * (1 - θ) - κ) * (p * θ + h) < (1 + d * L) * (Q - κ * (p * θ + h)) := by
  have e : d * (h * (1 - θ) - p * R0) = d * (1 - θ) * (p * θ + h) - Q := by
    rw [c.eQ]; ring
  have := mul_lt_mul_of_pos_left hD c.hd
  nlinarith

/-- the cap `hR <= pd(R0 + θ)` gives `Q - h B' >= θ (T' - pθ b0)` -/
theorem cap30_4 (c : Sc4 p m h κ u v0 R lam θ d Q D4 R0 L) :
    θ * ((Q - κ * (p * θ + h)) - p * θ * (d * (1 - θ) - κ)) ≤ Q - h * (R * (1 - θ) + κ * θ) := by
  have hσ : 0 < 1 - θ := sub_pos.2 c.hθ1
  have := mul_le_mul_of_nonneg_left c.k4 hσ.le
  have e := c.eQ
  nlinarith

/-- `p <= η (1 - pL)` when `b0 >= 0` -/
theorem p_le_eta4 (c : Sc4 p m h κ u v0 R lam θ d Q D4 R0 L)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) (hb : 0 ≤ d * (1 - θ) - κ) :
    p ≤ (1 - lam) * (1 - p * L) := by
  have h26 := eq26_4 c hG
  have hR : 0 < R := lt_of_lt_of_le c.hv0 c.hRv
  have hσ : 0 < 1 - θ := sub_pos.2 c.hθ1
  have hη : 0 < 1 - lam := sub_pos.2 c.hl1
  have hQ := Q_pos4 c
  have hS : 0 < R + d * θ := by nlinarith [mul_pos c.hd c.hθ0]
  have hBS : R * (1 - θ) + κ * θ ≤ (1 - θ) * (R + d * θ) := by nlinarith [mul_nonneg c.hθ0.le hb]
  have h1 : p * (1 - θ) * (R + d * θ) ≤ (1 - p * L) * ((1 - lam) * ((1 - θ) * (R + d * θ))) := by
    have := c.hQη
    have h2 : 0 ≤ p * L * κ * (R + d * θ) := by
      exact mul_nonneg (mul_nonneg (mul_nonneg c.hp.le c.hL0.le) c.hκ0) hS.le
    nlinarith [mul_le_mul_of_nonneg_left (le_trans c.hQη (mul_le_mul_of_nonneg_left hBS hη.le)) (sub_nonneg.2 c.hpL1.le)]
  have h3 : 0 < (1 - θ) * (R + d * θ) := mul_pos hσ hS
  nlinarith

/-- A118 sec. 2 (7): the lower bound `hlow : B'(1+dL) <= θ h (1-pL)` of 3c.
Extra input beyond `Sc4`: `h6 : m θ <= h σ` (A113 (6) / A114 (7)) and `hG` (positive endpoint, G4(D4) <= 0). -/
theorem hlow_118 (c : Sc4 p m h κ u v0 R lam θ d Q D4 R0 L)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0)
    (h6 : m * θ ≤ h * (1 - θ)) (hd : 1 - lam + κ ≤ d) :
    (R * (1 - θ) + κ * θ) * (1 + d * L) ≤ θ * h * (1 - p * L) := by
  have hR : 0 < R := lt_of_lt_of_le c.hv0 c.hRv
  have hl : 0 < p * L := mul_pos c.hp c.hL0
  have hpR : lam * u ≤ p * R := by
    have h1 : u - (1 - lam) ≤ p := by linarith [c.hup, c.hhη]
    have hu' : 0 < u - (1 - lam) := by linarith [c.hu, c.hl0]
    have h2 : lam * u ≤ R * (u - (1 - lam)) := by
      have : v0 * (u - (1 - lam)) = lam * u := by linarith [c.e1]
      nlinarith [mul_le_mul_of_nonneg_right c.hRv hu'.le]
    nlinarith [mul_le_mul_of_nonneg_left h1 hR.le]
  have core : Minimality.A118.Core p m h κ u R lam θ d Q R0 (p * L) :=
    { hp := c.hp, hl0 := c.hl0, hθ0 := c.hθ0, hθ1 := c.hθ1, hh := c.hh, hhη := c.hhη, hκ0 := c.hκ0,
      hκm := c.hκm, hd := c.hd, hR0 := c.hR0, hu := c.hu.le, hR := hR, eQ := c.eQ, hsd := c.hsd,
      htd := c.htd, h6 := h6, hRp := c.hRp, hQv := c.hQv, hQη := c.hQη, hQmu := c.hQmu,
      hpR := hpR, hl := hl, hl1 := c.hpL1, hlle := by nlinarith [c.hpL, c.hv01],
      h1 := eq26_4 c hG }
  have h0 := Minimality.A118.hlow_core core hd
  have e1 : (R * (1 - θ) + κ * θ) * (p + d * (p * L)) = p * ((R * (1 - θ) + κ * θ) * (1 + d * L)) := by ring
  have e2 : p * θ * h * (1 - p * L) = p * (θ * h * (1 - p * L)) := by ring
  rw [e1, e2] at h0
  exact le_of_mul_le_mul_left h0 c.hp

/-- conditional contradiction for `d >= η + κ` (now without the hypothesis `hlow`) -/
theorem D4_lt_cond4 (c : Sc4 p m h κ u v0 R lam θ d Q D4 R0 L)
    (hD : h * (1 - θ) - p * R0 < L * (Q - κ * (p * θ + h)))
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0)
    (h6 : m * θ ≤ h * (1 - θ)) :
    d < (1 - lam) + κ := by
  by_contra hc; push Not at hc
  have hσ : 0 < 1 - θ := sub_pos.2 c.hθ1
  have hR : 0 < R := lt_of_lt_of_le c.hv0 c.hRv
  have hB : 0 < R * (1 - θ) + κ * θ := by nlinarith [mul_pos hR hσ, mul_nonneg c.hκ0 c.hθ0.le]
  have hb : 0 ≤ d * (1 - θ) - κ := by nlinarith [c.htd, c.hhη]
  have hdL : 0 < 1 + d * L := by nlinarith [mul_pos c.hd c.hL0]
  have e29 := eq29_4 c hD
  have e30 := cap30_4 c
  have hQη := c.hQη
  have hlow := hlow_118 c hG h6 hc
  -- (η - h) B' >= θ (T' - pθ b0)
  have h1 : θ * ((Q - κ * (p * θ + h)) - p * θ * (d * (1 - θ) - κ)) ≤ ((1 - lam) - h) * (R * (1 - θ) + κ * θ) := by
    nlinarith
  have h2 : θ * (d * (1 - θ) - κ) * (h * (1 - p * L)) < θ * ((1 + d * L) * ((Q - κ * (p * θ + h)) - p * θ * (d * (1 - θ) - κ))) := by
    have hh : h * (1 - p * L) ≤ h - p * θ * d * L := by
      nlinarith [mul_nonneg (mul_nonneg c.hp.le c.hL0.le) (sub_nonneg.2 c.htd)]
    have := mul_le_mul_of_nonneg_left hh hb
    have h3 : (d * (1 - θ) - κ) * (h - p * θ * d * L) < (1 + d * L) * ((Q - κ * (p * θ + h)) - p * θ * (d * (1 - θ) - κ)) := by
      nlinarith
    nlinarith [mul_lt_mul_of_pos_left h3 c.hθ0, mul_le_mul_of_nonneg_left this c.hθ0.le]
  have h4 : (d * (1 - θ) - κ) * ((R * (1 - θ) + κ * θ) * (1 + d * L)) ≤ (d * (1 - θ) - κ) * (θ * h * (1 - p * L)) :=
    mul_le_mul_of_nonneg_left hlow hb
  have h5 : (d * (1 - θ) - κ) * ((R * (1 - θ) + κ * θ) * (1 + d * L)) < ((1 - lam) - h) * (R * (1 - θ) + κ * θ) * (1 + d * L) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hdL.le]
  have h6 : d * (1 - θ) - κ < (1 - lam) - h := by
    have : (R * (1 - θ) + κ * θ) * (1 + d * L) > 0 := mul_pos hB hdL
    nlinarith
  nlinarith [c.htd]

end Minimality.A114d
