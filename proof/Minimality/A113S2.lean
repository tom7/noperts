module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace Minimality.A113a

/-- pure-real model of the WCtx scalar consequences (3) of A113 plus (6), t >= 1. `sigma = 1-θ`, `eta = 1-lam`. -/
structure Sc (p m h κ u v0 R lam θ d Q D4 R0 : ℝ) : Prop where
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
  hR0 : 0 ≤ R0
  hu : 1 ≤ u
  hv0 : 0 < v0
  hv01 : v0 ≤ 1
  hRv : v0 ≤ R
  e1 : (1 - lam) * v0 + lam * u = u * v0
  e2 : R * u = v0 * (u + κ)
  hRp : R ≤ p + m
  hup : u ≤ p + h
  tang : p * ((1 - θ) * v0 + θ * u) ≤ u * v0
  hQv : Q ≤ lam * (θ - lam)
  hQη : Q ≤ (1 - lam) * (R * (1 - θ) + κ * θ)
  eQ : Q = p * d * (R0 + θ * (1 - θ))
  hsd : (1 - θ) * d ≤ m
  htd : θ * d ≤ h
  hpd : p * d * R0 ≤ m * h
  k3 : m * u ≤ p * d * (R0 + (1 - θ))
  k4 : h * R ≤ p * d * (R0 + θ)
  h6 : m * θ ≤ h * (1 - θ)
  hD4d : D4 ≤ d

variable {p m h κ u v0 R lam θ d Q D4 R0 : ℝ}

theorem Q_pos (c : Sc p m h κ u v0 R lam θ d Q D4 R0) : 0 < Q := by
  rw [c.eQ]; have := c.hθ0; have := c.hθ1
  have : 0 < R0 + θ * (1 - θ) := by nlinarith [c.hR0, mul_pos c.hθ0 (sub_pos.2 c.hθ1)]
  exact mul_pos (mul_pos c.hp c.hd) this

theorem Q_mu (c : Sc p m h κ u v0 R lam θ d Q D4 R0) : m * u * θ ≤ Q := by
  have h1 := mul_le_mul_of_nonneg_right c.k3 c.hθ0.le
  have h2 : θ * (R0 + (1 - θ)) ≤ R0 + θ * (1 - θ) := by nlinarith [c.hR0, c.hθ0, c.hθ1]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos c.hp c.hd).le
  rw [c.eQ]; nlinarith

theorem Q_hR (c : Sc p m h κ u v0 R lam θ d Q D4 R0) : h * R * (1 - θ) ≤ Q := by
  have hσ : 0 ≤ 1 - θ := by linarith [c.hθ1]
  have h1 := mul_le_mul_of_nonneg_right c.k4 hσ
  have h2 : (1 - θ) * (R0 + θ) ≤ R0 + θ * (1 - θ) := by nlinarith [c.hR0, c.hθ0, c.hθ1]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos c.hp c.hd).le
  rw [c.eQ]; nlinarith

theorem hm_pos (c : Sc p m h κ u v0 R lam θ d Q D4 R0) : 0 < m := lt_of_le_of_lt c.hκ0 c.hκm

/-- (4) `θ > λ` -/
theorem lam_lt_θ (c : Sc p m h κ u v0 R lam θ d Q D4 R0) : lam < θ := by
  have := Q_pos c; have := c.hQv
  by_contra hh; push Not at hh
  nlinarith [c.hl0]

/-- (4) `p <= 1` -/
theorem p_le_one (c : Sc p m h κ u v0 R lam θ d Q D4 R0) : p ≤ 1 := by
  have hθ := lam_lt_θ c
  have hX : 0 < (1 - θ) * v0 + θ * u := by
    have := mul_pos (sub_pos.2 c.hθ1) c.hv0; have := mul_pos c.hθ0 (show 0 < u by linarith [c.hu]); linarith
  have hY : u * v0 ≤ (1 - θ) * v0 + θ * u := by
    nlinarith [mul_nonneg (sub_nonneg.2 hθ.le) (sub_nonneg.2 (le_trans c.hv01 c.hu)), c.e1]
  by_contra hp1; push Not at hp1
  nlinarith [c.tang, mul_pos hX (sub_pos.2 hp1)]

theorem u_sub_η_pos (c : Sc p m h κ u v0 R lam θ d Q D4 R0) : 0 < u - (1 - lam) := by linarith [c.hu, c.hl0]

/-- (4) `p >= u - η`, `p R >= λ u` -/
theorem pR_ge (c : Sc p m h κ u v0 R lam θ d Q D4 R0) : lam * u ≤ p * R := by
  have h1 : u - (1 - lam) ≤ p := by linarith [c.hup, c.hhη]
  have h2 : lam * u ≤ R * (u - (1 - lam)) := by
    have : v0 * (u - (1 - lam)) = lam * u := by nlinarith [c.e1]
    have hh := mul_le_mul_of_nonneg_right c.hRv (u_sub_η_pos c).le
    nlinarith
  have := mul_le_mul_of_nonneg_left h1 (le_trans c.hv0.le c.hRv)
  nlinarith

/-- (4) `m u <= λ η` -/
theorem mu_le (c : Sc p m h κ u v0 R lam θ d Q D4 R0) : m * u ≤ lam * (1 - lam) := by
  have h1 := Q_mu c; have h2 := c.hQv
  have hθ := lam_lt_θ c
  have : m * u * θ ≤ lam * (θ - lam) := le_trans h1 h2
  have h3 : lam * (θ - lam) ≤ lam * (1 - lam) * θ := by nlinarith [mul_pos (mul_pos c.hl0 c.hl0) (sub_pos.2 c.hθ1)]
  have := le_trans this h3
  exact le_of_mul_le_mul_right this c.hθ0

/-- `m/λ <= η/u` i.e. `m <= λ (1 - λ/v0)`, in the form `m v0 <= ... ` : `m ≤ λ - λ²/v0`... use `(1-lam)/u = 1 - lam/v0` -/
theorem m_le_v0 (c : Sc p m h κ u v0 R lam θ d Q D4 R0) : m * v0 ≤ lam * (v0 - lam) := by
  have h := mu_le c
  have hu : 0 < u := by linarith [c.hu]
  -- m u v0 <= lam (1-lam) v0 = lam * (u v0 - lam u)  [e1: (1-lam) v0 = u v0 - lam u]
  have e : lam * (v0 - lam) * u = lam * (1 - lam) * v0 := by linear_combination (-lam) * c.e1
  have : m * v0 * u ≤ lam * (v0 - lam) * u := by nlinarith [mul_le_mul_of_nonneg_right h c.hv0.le]
  exact le_of_mul_le_mul_right this hu

theorem lam_lt_v0 (c : Sc p m h κ u v0 R lam θ d Q D4 R0) : lam < v0 := by
  have := m_le_v0 c; have := hm_pos c
  by_contra hh; push Not at hh
  nlinarith [mul_pos (hm_pos c) c.hv0, mul_nonneg c.hl0.le (sub_nonneg.2 hh)]

/-- (7) `λ/v0 <= pL`: `(λ - m)/(λ - κ) >= λ/v0`, stated multiplied out -/
theorem pL_ge (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m) :
    lam ≤ p * L * v0 := by
  have h1 := m_le_v0 c
  have hlk : 0 < lam - κ := by linarith [c.hκm, c.hmL]
  have hL' : p * L * (lam - κ) = lam - m := by rw [← hL]; ring
  have hpL : 0 ≤ p * L := by
    have : 0 ≤ (p * L) * (lam - κ) := by rw [hL']; linarith [c.hmL]
    exact nonneg_of_mul_nonneg_left this hlk
  have A : lam * lam ≤ p * L * (lam - κ) * v0 := by rw [hL']; nlinarith
  have B : 0 ≤ p * L * v0 * κ := mul_nonneg (mul_nonneg hpL c.hv0.le) c.hκ0
  have C : lam * lam ≤ lam * (p * L * v0) := by nlinarith
  exact le_of_mul_le_mul_left C c.hl0

theorem pL_lt_one (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m) :
    p * L < 1 := by
  have hlk : 0 < lam - κ := by linarith [c.hκm, c.hmL]
  have hL' : p * L * (lam - κ) = lam - m := by rw [← hL]; ring
  by_contra hh; push Not at hh
  nlinarith [mul_le_mul_of_nonneg_right hh hlk.le, c.hκm]

theorem L_pos (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m) : 0 < L := by
  have hlk : 0 < lam - κ := by linarith [c.hκm, c.hmL]
  have := pL_ge c hL
  have h2 : 0 < p * L * v0 := lt_of_lt_of_le c.hl0 this
  have : 0 < p * L := pos_of_mul_pos_left h2 c.hv0.le
  exact pos_of_mul_pos_right this c.hp.le

/-- (7) `p S > v0 - λ` with `S = R + dθ` -/
theorem pS_gt (c : Sc p m h κ u v0 R lam θ d Q D4 R0) : v0 - lam < p * (R + d * θ) := by
  have hθ := lam_lt_θ c
  have hl := lam_lt_v0 c
  have hcap : h * R ≤ Q + p * d * θ ^ 2 := by rw [c.eQ]; nlinarith [c.k4]
  have hph : θ ≤ p * θ + h := by
    have h1 : 1 ≤ p + h := le_trans c.hu c.hup
    nlinarith [mul_le_mul_of_nonneg_left h1 c.hθ0.le, mul_nonneg c.hh.le (sub_nonneg.2 c.hθ1.le)]
  have hRp : 0 ≤ R := le_trans c.hv0.le c.hRv
  have h1 : R * (p * θ + h) - Q ≤ p * θ * (R + d * θ) := by nlinarith
  have h2 : R * θ - lam * (θ - lam) ≤ R * (p * θ + h) - Q := by nlinarith [mul_le_mul_of_nonneg_left hph hRp, c.hQv]
  have h3 : θ * (v0 - lam) < R * θ - lam * (θ - lam) := by nlinarith [mul_le_mul_of_nonneg_right c.hRv c.hθ0.le, sq_pos_of_pos c.hl0]
  have : θ * (v0 - lam) < θ * (p * (R + d * θ)) := by nlinarith
  exact lt_of_mul_lt_mul_left this c.hθ0.le

/-- (9) from `G4 <= 0`: `(1 - pL) Q >= (p σ + p L κ) S` -/
theorem eq9 (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) :
    (p * (1 - θ) + p * L * κ) * (R + d * θ) ≤ (1 - p * L) * Q := by
  have hLp := L_pos c hL
  have hQp := Q_pos c
  have hσ : 0 < 1 - θ := by linarith [c.hθ1]
  have hRp : 0 ≤ R := le_trans c.hv0.le c.hRv
  -- G4 affine in D4, positive at D4 = 0
  have hG0 : 0 < R * (1 - θ) + L * (Q + κ * R) := by
    nlinarith [mul_pos hLp hQp, mul_nonneg hLp.le (mul_nonneg c.hκ0 hRp), mul_nonneg hRp hσ.le,
      mul_pos (lt_of_lt_of_le c.hv0 c.hRv) hσ]
  have hslope : -R0 + L * κ * θ ≤ 0 := by
    by_contra hh; push Not at hh
    nlinarith [mul_pos c.hD4 hh]
  have hGd : R * (1 - θ) - d * R0 + L * (Q + κ * (R + d * θ)) ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 c.hD4d) (neg_nonneg.2 hslope)]
  have := mul_le_mul_of_nonneg_left hGd c.hp.le
  have hQe : p * d * R0 = Q - p * d * θ * (1 - θ) := by rw [c.eQ]; ring
  nlinarith [hQe]


theorem pL_pos (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m) : 0 < p * L := by
  have := L_pos c hL; exact mul_pos c.hp this

theorem hR_pos (c : Sc p m h κ u v0 R lam θ d Q D4 R0) : 0 < R := lt_of_lt_of_le c.hv0 c.hRv

/-- 2a: `p R σ < p d R0 <= m h` -/
theorem pRσ_lt (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) : p * R * (1 - θ) < p * d * R0 := by
  have h9 := eq9 c hL hG
  have hpL := pL_pos c hL; have hQp := Q_pos c
  have hσ : 0 < 1 - θ := by linarith [c.hθ1]
  have hS : 0 < R + d * θ := by nlinarith [hR_pos c, mul_pos c.hd c.hθ0]
  have h1 : p * (1 - θ) * (R + d * θ) ≤ (p * (1 - θ) + p * L * κ) * (R + d * θ) := by
    nlinarith [mul_nonneg (mul_nonneg hpL.le c.hκ0) hS.le]
  have h2 : (1 - p * L) * Q < Q := by nlinarith
  have hQe : p * d * R0 = Q - p * d * θ * (1 - θ) := by rw [c.eQ]; ring
  nlinarith

theorem pRσ_lt_mh (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) : p * R * (1 - θ) < m * h :=
  lt_of_lt_of_le (pRσ_lt c hL hG) c.hpd

theorem pRθ_lt (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) : p * R * θ < h ^ 2 := by
  have h1 := pRσ_lt_mh c hL hG
  have hσ : 0 < 1 - θ := by linarith [c.hθ1]
  have h2 : p * R * (1 - θ) * θ < m * h * θ := mul_lt_mul_of_pos_right h1 c.hθ0
  have h3 : m * h * θ ≤ h * (1 - θ) * h := by nlinarith [mul_le_mul_of_nonneg_left c.h6 c.hh.le]
  have : p * R * θ * (1 - θ) < h ^ 2 * (1 - θ) := by nlinarith
  exact lt_of_mul_lt_mul_right this hσ.le

theorem pR_lt (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) : p * R < h * (h + m) := by
  have := pRσ_lt_mh c hL hG; have := pRθ_lt c hL hG; nlinarith

/-- (11) `h > R - m >= v0 - m` -/
theorem h_gt_R (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) : R - m < h := by
  have h1 := pR_lt c hL hG
  by_contra hh; push Not at hh
  have hm := hm_pos c
  have h2 : h * (h + m) ≤ (R - m) * R := by nlinarith [c.hh]
  have h3 : (R - m) * R ≤ p * R := mul_le_mul_of_nonneg_right (by linarith [c.hRp]) (hR_pos c).le
  linarith

theorem h_gt_v0 (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) : v0 - m < h := by
  have := h_gt_R c hL hG; linarith [c.hRv]

theorem pθ_le (c : Sc p m h κ u v0 R lam θ d Q D4 R0) : p * θ ≤ v0 := by
  have hu : 0 < u := by linarith [c.hu]
  have h1 : p * θ * u ≤ u * v0 := by nlinarith [c.tang, mul_nonneg c.hp.le (mul_nonneg (sub_nonneg.2 c.hθ1.le) c.hv0.le)]
  nlinarith

/-- (11) `h > p - v0` -/
theorem h_gt_p (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) : p - v0 < h := by
  have h1 := pRσ_lt_mh c hL hG
  have hm : m < R := by linarith [lam_lt_v0 c, c.hmL, c.hRv]
  have hσ : 0 < 1 - θ := by linarith [c.hθ1]
  have h2 : p * (1 - θ) < h := by
    have : p * (1 - θ) * R < h * R := by nlinarith [mul_lt_mul_of_pos_left hm c.hh]
    exact lt_of_mul_lt_mul_right this (hR_pos c).le
  linarith [pθ_le c]

theorem D4_le_one (c : Sc p m h κ u v0 R lam θ d Q D4 R0) : D4 ≤ 1 := by
  have : d ≤ 1 := by nlinarith [c.hsd, c.htd, c.hmL, c.hhη]
  linarith [c.hD4d]

/-- 2a (12): `Y4 < (p+1) X4` -/
theorem Y4_lt (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0)
    (hz : h * (1 - θ) - p * R0 < L * (Q - κ * (p * θ + h))) :
    Q + h * (D4 * (1 - θ) - κ) < (p + 1) * (D4 * R0 + κ * θ) := by
  have hLp := L_pos c hL; have hQp := Q_pos c; have hD1 := D4_le_one c
  have hσ : 0 < 1 - θ := by linarith [c.hθ1]
  have hRp := hR_pos c
  have hX : R * (1 - θ) + κ * θ + L * (Q + κ * (R + D4 * θ)) ≤ D4 * R0 + κ * θ := by linarith
  have hB : Q ≤ R * (1 - θ) + κ * θ := by
    have := c.hQη; nlinarith [mul_nonneg c.hκ0 c.hθ0.le, mul_pos hRp hσ, c.hl0]
  have hκ : 0 ≤ κ * (R + D4 * θ) := mul_nonneg c.hκ0 (by nlinarith [c.hD4, c.hθ0])
  have hX0 : Q + L * Q ≤ D4 * R0 + κ * θ := by nlinarith [mul_nonneg hLp.le hκ]
  have hid : Q + h * (D4 * (1 - θ) - κ) - p * (D4 * R0 + κ * θ) = (Q - κ * (p * θ + h)) + D4 * (h * (1 - θ) - p * R0) := by ring
  have hA0 : 0 ≤ κ * (p * θ + h) := mul_nonneg c.hκ0 (by nlinarith [c.hp, c.hθ0, c.hh])
  by_cases hT : Q - κ * (p * θ + h) ≤ 0
  · have : D4 * (h * (1 - θ) - p * R0) ≤ D4 * (L * (Q - κ * (p * θ + h))) := mul_le_mul_of_nonneg_left hz.le c.hD4.le
    have h5 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg c.hD4.le hLp.le) hT
    have h6 : D4 * (L * (Q - κ * (p * θ + h))) ≤ 0 := by linarith [h5]  -- reassociation
    nlinarith [mul_pos hQp hLp]
  · push Not at hT
    have h1 : D4 * (h * (1 - θ) - p * R0) < D4 * (L * (Q - κ * (p * θ + h))) := mul_lt_mul_of_pos_left hz c.hD4
    have h2 : D4 * (L * (Q - κ * (p * θ + h))) ≤ L * (Q - κ * (p * θ + h)) := by nlinarith [mul_pos hLp hT]
    have h3 : L * (Q - κ * (p * θ + h)) ≤ L * Q := by nlinarith [mul_nonneg hLp.le hA0]
    linarith


theorem m_le_lamη (c : Sc p m h κ u v0 R lam θ d Q D4 R0) : m ≤ lam * (1 - lam) := by
  have := mu_le c; nlinarith [hm_pos c, c.hu, c.hl0, c.hl1]

/-- 2a, case `p <= 1 - v0`: `(p+1) v0 <= (u-h) v0 + h u` (`K - p >= 1`, multiplied by `v0`) -/
theorem K_ge (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) (hp : p ≤ 1 - v0) :
    (p + 1) * v0 ≤ (u - h) * v0 + h * u := by
  have h1 := h_gt_v0 c hL hG
  have huv : 0 ≤ u - v0 := by linarith [c.hu, c.hv01]
  have h2 : (v0 - m) * (u - v0) ≤ h * (u - v0) := mul_le_mul_of_nonneg_right h1.le huv
  have h3 : m * (u - v0) ≤ lam * (u - v0) := mul_le_mul_of_nonneg_right c.hmL huv
  have h4 : lam * (u - v0) = u * v0 - v0 := by linarith [c.e1]
  have h5 : 0 ≤ v0 * (u - p - v0) := mul_nonneg c.hv0.le (by linarith [c.hu])
  nlinarith

/-- (14a) -/
theorem eq14a (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) (hp : 1 - v0 < p) :
    h * p * (1 - θ) * (1 - v0) < p * θ * lam + h * (p - (1 - lam) * v0 * (1 - p * L)) := by
  have hpL := pL_ge c hL
  have hη : 0 < 1 - lam := by linarith [c.hl1]
  have hσ : 0 < 1 - θ := by linarith [c.hθ1]
  have hlv := lam_lt_v0 c
  have hml := m_le_lamη c
  have hpv : v0 ≤ p + m := le_trans c.hRv c.hRp
  set C := p - (1 - lam) * v0 * (1 - p * L) with hCdef
  have hC1 : p - v0 + lam * v0 + (1 - lam) * lam ≤ C := by
    nlinarith [mul_le_mul_of_nonneg_left hpL hη.le]
  have hC2 : lam * v0 ≤ C := by nlinarith
  have hCp : 0 < C := lt_of_lt_of_le (mul_pos c.hl0 c.hv0) hC2
  have hLB : h * (1 - θ) * v0 ≤ lam * θ := by
    have h1 := Q_hR c
    have h2 : h * (1 - θ) * v0 ≤ h * (1 - θ) * R := mul_le_mul_of_nonneg_left c.hRv (mul_nonneg c.hh.le hσ.le)
    nlinarith [c.hQv, mul_pos c.hl0 c.hl0]
  have hpθ := pθ_le c
  have key : p * θ * lam * (1 - 2 * v0) < v0 * (h * C) := by
    by_cases hv : 1 / 2 ≤ v0
    · have : p * θ * lam * (1 - 2 * v0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg c.hp.le c.hθ0.le) c.hl0.le) (by linarith)
      nlinarith [mul_pos c.hv0 (mul_pos c.hh hCp)]
    · push Not at hv
      have hg : 0 < 1 - 2 * v0 := by linarith
      have h1 : p * θ * lam * (1 - 2 * v0) ≤ v0 * lam * (1 - 2 * v0) := by
        have := mul_le_mul_of_nonneg_right hpθ (mul_nonneg c.hl0.le hg.le); nlinarith
      have hh1 : 1 - 2 * v0 < h := by linarith [h_gt_p c hL hG]
      have hC3 : lam < C := by nlinarith
      have h2 : lam * (1 - 2 * v0) < h * C := by nlinarith [mul_pos hg c.hl0]
      nlinarith [mul_lt_mul_of_pos_left h2 c.hv0]
  have hmul : h * p * (1 - θ) * (1 - v0) * v0 ≤ lam * θ * (p * (1 - v0)) := by
    have := mul_le_mul_of_nonneg_left hLB (mul_nonneg c.hp.le (by linarith [c.hv01] : (0:ℝ) ≤ 1 - v0))
    nlinarith
  by_contra hh; push Not at hh
  have := mul_le_mul_of_nonneg_right hh c.hv0.le
  nlinarith


set_option maxHeartbeats 3200000 in
/-- 2a case `p > 1 - v0`: `v0 Y4 < ((u-h) v0 + h u) X4` -/
theorem Y4_lt_K (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) (hp : 1 - v0 < p) :
    v0 * (Q + h * (D4 * (1 - θ) - κ)) < ((u - h) * v0 + h * u) * (D4 * R0 + κ * θ) := by
  have h14 := eq14a c hL hG hp
  have h9 := eq9 c hL hG
  have hLp := L_pos c hL; have hQp := Q_pos c; have hpL := pL_pos c hL
  have hη : 0 < 1 - lam := by linarith [c.hl1]
  have hσ : 0 < 1 - θ := by linarith [c.hθ1]
  have hRp := hR_pos c
  have hlv := lam_lt_v0 c
  set B := R * (1 - θ) + κ * θ with hBdef
  have hBQ : Q ≤ (1 - lam) * B := c.hQη
  have hκ : 0 ≤ κ * (R + D4 * θ) := mul_nonneg c.hκ0 (by nlinarith [c.hD4, c.hθ0])
  have hX : B ≤ D4 * R0 + κ * θ := by nlinarith [mul_nonneg hLp.le hκ, mul_pos hLp hQp]
  have hBp : 0 < B := by nlinarith [mul_pos hRp hσ, mul_nonneg c.hκ0 c.hθ0.le]
  have hX0 : 0 < D4 * R0 + κ * θ := by linarith
  have hηX : Q ≤ (1 - lam) * (D4 * R0 + κ * θ) := by nlinarith
  have hS : 0 < R + d * θ := by nlinarith [mul_pos c.hd c.hθ0]
  -- p σ S <= (1-pL) Q
  have h9' : p * (1 - θ) * (R + d * θ) ≤ (1 - p * L) * Q := by
    nlinarith [mul_nonneg (mul_nonneg hpL.le c.hκ0) hS.le]
  have hb0 : θ * (D4 * (1 - θ) - κ) ≤ θ * (d * (1 - θ) - κ) := by
    nlinarith [mul_le_mul_of_nonneg_right c.hD4d (mul_nonneg c.hθ0.le hσ.le)]
  have hid : θ * (d * (1 - θ) - κ) = (1 - θ) * (R + d * θ) - B := by rw [hBdef]; ring
  have hpb : p * θ * (D4 * (1 - θ) - κ) ≤ (1 - p * L) * Q - p * B := by
    have := mul_le_mul_of_nonneg_left hb0 c.hp.le
    nlinarith
  have hηp : (1 - lam) * (p * θ * (D4 * (1 - θ) - κ)) ≤ Q * ((1 - lam) * (1 - p * L) - p) := by
    have h1 := mul_le_mul_of_nonneg_left hpb hη.le
    have h2 := mul_le_mul_of_nonneg_left hBQ c.hp.le
    nlinarith
  set W := (1 - lam) * (1 - p * L) - p with hW
  set b0 := D4 * (1 - θ) - κ with hb0def
  set X4 := D4 * R0 + κ * θ with hX4
  set KK := (u - h) * v0 + h * u with hKK
  have hKKv : v0 ≤ KK := by nlinarith [mul_nonneg (sub_nonneg.2 c.hu) c.hv0.le, mul_nonneg c.hh.le (sub_nonneg.2 (le_trans c.hv01 c.hu))]
  by_cases hWn : W < 0
  · have hb : b0 < 0 := by
      by_contra hh; push Not at hh
      nlinarith [mul_nonneg (mul_nonneg hη.le c.hp.le) (mul_nonneg c.hθ0.le hh), mul_pos hQp (neg_pos.2 hWn)]
    have h1 : Q + h * b0 < Q := by nlinarith [mul_neg_of_pos_of_neg c.hh hb]
    have h2 : v0 * (Q + h * b0) < v0 * ((1 - lam) * X4) := by
      have := mul_lt_mul_of_pos_left h1 c.hv0; nlinarith [mul_le_mul_of_nonneg_left hηX c.hv0.le]
    have hvk : v0 * (1 - lam) ≤ KK := by nlinarith [mul_pos c.hv0 c.hl0]
    have h3 : v0 * ((1 - lam) * X4) ≤ KK * X4 := by nlinarith [mul_le_mul_of_nonneg_right hvk hX0.le]
    linarith
  · push Not at hWn
    -- p θ v0 h W < ... from (14a)
    have h14' : h * W * v0 < p * θ * (lam + h * (1 - v0)) := by nlinarith [h14]
    have hY : (1 - lam) * (p * θ * (Q + h * b0)) ≤ Q * ((1 - lam) * p * θ + h * W) := by nlinarith [mul_le_mul_of_nonneg_left hηp c.hh.le]
    have hcoef : 0 ≤ (1 - lam) * p * θ + h * W := by nlinarith [mul_nonneg c.hh.le hWn, mul_pos hη (mul_pos c.hp c.hθ0)]
    have h1 : (1 - lam) * (p * θ * (Q + h * b0)) ≤ (1 - lam) * (X4 * ((1 - lam) * p * θ + h * W)) := by
      nlinarith [mul_le_mul_of_nonneg_right hηX hcoef]
    have h2 : p * θ * (Q + h * b0) ≤ X4 * ((1 - lam) * p * θ + h * W) := le_of_mul_le_mul_left h1 hη
    have hKK2 : (1 - lam) * v0 + lam + h * (1 - v0) ≤ KK := by
      have := c.e1; nlinarith [mul_nonneg (sub_nonneg.2 c.hu) c.hl0.le, mul_nonneg c.hh.le (sub_nonneg.2 c.hu)]
    have h3 : p * θ * (v0 * (Q + h * b0)) < p * θ * (KK * X4) := by
      have e1 := mul_le_mul_of_nonneg_left h2 c.hv0.le
      have e2 := mul_lt_mul_of_pos_left h14' hX0
      have e3 := mul_le_mul_of_nonneg_left hKK2 (mul_nonneg (mul_pos c.hp c.hθ0).le hX0.le)
      linarith
    exact lt_of_mul_lt_mul_left h3 (mul_pos c.hp c.hθ0).le

end Minimality.A113a
