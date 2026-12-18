module

public import Minimality.A113S2
public import Minimality.A118core

@[expose] public section

set_option autoImplicit false

namespace Minimality.A113a

variable {p m h κ u v0 R lam θ d Q D4 R0 : ℝ}

/-- regime `d >= η + κ`: basic consequences -/
theorem b0_nonneg (c : Sc p m h κ u v0 R lam θ d Q D4 R0) (hd : 1 - lam + κ ≤ d) :
    κ ≤ d * (1 - θ) := by
  nlinarith [c.htd, c.hhη]

theorem sig_le_lam (c : Sc p m h κ u v0 R lam θ d Q D4 R0) (hd : 1 - lam + κ ≤ d) :
    1 - θ ≤ lam := by
  have h1 := m_le_lamη c
  have hη : 0 < 1 - lam := by linarith [c.hl1]
  have hσ : 0 ≤ 1 - θ := by linarith [c.hθ1]
  have h2 : (1 - lam) * (1 - θ) ≤ lam * (1 - lam) := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 - lam ≤ d by linarith [c.hκ0]) hσ, c.hsd]
  nlinarith

theorem eta_le_θ (c : Sc p m h κ u v0 R lam θ d Q D4 R0) (hd : 1 - lam + κ ≤ d) :
    1 - lam ≤ θ := by linarith [sig_le_lam c hd]

theorem etaθ_le_h (c : Sc p m h κ u v0 R lam θ d Q D4 R0) (hd : 1 - lam + κ ≤ d) :
    (1 - lam) * θ ≤ h := by
  nlinarith [mul_le_mul_of_nonneg_right (show 1 - lam ≤ d by linarith [c.hκ0]) c.hθ0.le, c.htd]

theorem B_le_σS (c : Sc p m h κ u v0 R lam θ d Q D4 R0) (hd : 1 - lam + κ ≤ d) :
    R * (1 - θ) + κ * θ ≤ (1 - θ) * (R + d * θ) := by
  nlinarith [mul_le_mul_of_nonneg_right (b0_nonneg c hd) c.hθ0.le]

theorem p_le_eta1 (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) (hd : 1 - lam + κ ≤ d) :
    p ≤ (1 - lam) * (1 - p * L) := by
  have h9 := eq9 c hL hG
  have hBs := B_le_σS c hd
  have hpL := pL_pos c hL
  have hσ : 0 < 1 - θ := by linarith [c.hθ1]
  have hRp := hR_pos c
  have hB : 0 < R * (1 - θ) + κ * θ := by nlinarith [mul_pos hRp hσ, mul_nonneg c.hκ0 c.hθ0.le]
  have hS : 0 < R + d * θ := by nlinarith [mul_pos c.hd c.hθ0]
  have h1 : p * (R * (1 - θ) + κ * θ) ≤ (1 - p * L) * Q := by
    nlinarith [mul_le_mul_of_nonneg_left hBs c.hp.le, mul_nonneg (mul_nonneg hpL.le c.hκ0) hS.le]
  have h2 := mul_le_mul_of_nonneg_left c.hQη (show 0 ≤ 1 - p * L by linarith [pL_lt_one c hL])
  have : p * (R * (1 - θ) + κ * θ) ≤ (1 - lam) * (1 - p * L) * (R * (1 - θ) + κ * θ) := by nlinarith
  exact le_of_mul_le_mul_right (by nlinarith) hB

theorem onepL_le_eta (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m) :
    1 - p * L ≤ 1 - lam := by
  have := pL_ge c hL; nlinarith [c.hl0, c.hv01, c.hv0, mul_pos (pL_pos c hL) c.hv0]

theorem p_le_eta2 (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) (hd : 1 - lam + κ ≤ d) :
    p ≤ (1 - lam) ^ 2 := by
  have := p_le_eta1 c hL hG hd; have := onepL_le_eta c hL
  nlinarith [c.hl1]

theorem R_le_eta (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) (hd : 1 - lam + κ ≤ d) :
    R ≤ 1 - lam := by
  have := p_le_eta2 c hL hG hd; have := c.hRp; have := m_le_lamη c; nlinarith

theorem θp_ge (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) (hd : 1 - lam + κ ≤ d) :
    p + d * (1 - θ) ≤ θ := by
  have := p_le_eta2 c hL hG hd; have := eta_le_θ c hd; have := c.hsd; have := m_le_lamη c
  nlinarith [c.hl0, c.hl1]

theorem eq19 (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) (hd : 1 - lam + κ ≤ d) :
    (p + d) * Q ≤ θ * h * p * (R + d * θ) := by
  have hRη := R_le_eta c hL hG hd
  have hθp := θp_ge c hL hG hd
  have hηθ := eta_le_θ c hd
  have hηh := etaθ_le_h c hd
  have hRp := hR_pos c
  have hη : 0 < 1 - lam := by linarith [c.hl1]
  have hθS : R * (p + d) ≤ θ * (R + d * θ) := by
    nlinarith [mul_le_mul_of_nonneg_left (show R ≤ θ by linarith) (mul_pos c.hd c.hθ0).le,
      mul_le_mul_of_nonneg_left hθp hRp.le]
  have hS : 0 < R + d * θ := by nlinarith [mul_pos c.hd c.hθ0]
  have h1 : (1 - lam) * (R * (p + d)) ≤ h * (R + d * θ) := by
    nlinarith [mul_le_mul_of_nonneg_left hθS hη.le, mul_le_mul_of_nonneg_right hηh hS.le]
  have hθη : θ - lam ≤ θ * (1 - lam) := by nlinarith [c.hθ1, c.hl0]
  have hθp0 : 0 < θ * p := mul_pos c.hθ0 c.hp
  have h2 : θ * p * ((1 - lam) * (R * (p + d))) ≤ θ * p * (h * (R + d * θ)) := mul_le_mul_of_nonneg_left h1 hθp0.le
  have hpR := pR_ge c
  have hpd : 0 < p + d := add_pos c.hp c.hd
  have h3 : (θ - lam) * (p * R) * (p + d) ≤ θ * p * ((1 - lam) * (R * (p + d))) := by
    have := mul_le_mul_of_nonneg_right hθη (mul_nonneg (mul_nonneg c.hp.le hRp.le) hpd.le)
    nlinarith
  have hθl := lam_lt_θ c
  have h4 : (θ - lam) * (lam * 1) * (p + d) ≤ (θ - lam) * (p * R) * (p + d) := by
    have := mul_le_mul_of_nonneg_left (show lam * 1 ≤ p * R by nlinarith [c.hu, c.hl0]) (sub_nonneg.2 hθl.le)
    nlinarith [mul_le_mul_of_nonneg_right this hpd.le]
  have h5 : Q * (p + d) ≤ lam * (θ - lam) * (p + d) := mul_le_mul_of_nonneg_right c.hQv hpd.le
  nlinarith

/-- the Sc fields plus `hL`, `hG` give the A118 `Core` hypotheses with `l = p L` -/
theorem toCore (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) :
    Minimality.A118.Core p m h κ u R lam θ d Q R0 (p * L) := by
  have hl := pL_pos c hL
  have hge := pL_ge c hL
  exact { hp := c.hp, hl0 := c.hl0, hθ0 := c.hθ0, hθ1 := c.hθ1, hh := c.hh, hhη := c.hhη, hκ0 := c.hκ0,
          hκm := c.hκm, hd := c.hd, hR0 := c.hR0, hu := c.hu, hR := hR_pos c, eQ := c.eQ, hsd := c.hsd,
          htd := c.htd, h6 := c.h6, hRp := c.hRp, hQv := c.hQv, hQη := c.hQη, hQmu := Q_mu c,
          hpR := pR_ge c, hl := hl, hl1 := pL_lt_one c hL,
          hlle := by nlinarith [c.hv01, c.hv0],
          h1 := eq9 c hL hG }

/-- the scalar inequality closing 2b: `θ (h - θ d l) >= B (1 + d L)` with `l = p L` (A118 sec. 2) -/
theorem keyK (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0) (hd : 1 - lam + κ ≤ d) :
    (R * (1 - θ) + κ * θ) * (1 + d * L) ≤ θ * (h - θ * d * (p * L)) := by
  have h0 := Minimality.A118.keyK_core (toCore c hL hG) hd
  have e1 : (R * (1 - θ) + κ * θ) * (p + d * (p * L)) = p * ((R * (1 - θ) + κ * θ) * (1 + d * L)) := by ring
  rw [e1] at h0
  exact le_of_mul_le_mul_left h0 c.hp

theorem two_b (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
    (hG : R * (1 - θ) - D4 * R0 + L * (Q + κ * (R + D4 * θ)) ≤ 0)
    (hz : h * (1 - θ) - p * R0 < L * (Q - κ * (p * θ + h))) (hd : 1 - lam + κ ≤ d) : False := by
  have hK := keyK c hL hG hd
  have hLp := L_pos c hL
  have hσ : 0 < 1 - θ := by linarith [c.hθ1]
  have hRp := hR_pos c
  have hY : 0 < 1 + d * L := by nlinarith [mul_pos c.hd hLp]
  have hB : 0 < R * (1 - θ) + κ * θ := by nlinarith [mul_pos hRp hσ, mul_nonneg c.hκ0 c.hθ0.le]
  have hb0 := b0_nonneg c hd
  have hηh : 1 - lam - h ≤ d * (1 - θ) - κ := by nlinarith [c.htd]
  have hA0 : 0 < p * θ + h := by nlinarith [mul_pos c.hp c.hθ0, c.hh]
  have hQe : Q = p * d * (R0 + θ * (1 - θ)) := c.eQ
  -- (16)
  have h16 : (d * (1 - θ) - κ) * (p * θ + h) < (1 + d * L) * (Q - κ * (p * θ + h)) := by
    have := mul_lt_mul_of_pos_left hz c.hd
    nlinarith
  -- cap
  have hcap : θ * (p * d * R0 - h * κ) ≤ Q - h * (R * (1 - θ) + κ * θ) := by
    have := mul_le_mul_of_nonneg_left c.k4 (show 0 ≤ 1 - θ by linarith)
    nlinarith
  have hT : p * d * R0 - h * κ = (Q - κ * (p * θ + h)) - p * θ * (d * (1 - θ) - κ) := by rw [hQe]; ring
  have h17 : (1 + d * L) * ((1 - lam - h) * (R * (1 - θ) + κ * θ)) > θ * (d * (1 - θ) - κ) * (h - p * θ * d * L) := by
    have h1 : Q - h * (R * (1 - θ) + κ * θ) ≤ (1 - lam - h) * (R * (1 - θ) + κ * θ) := by nlinarith [c.hQη]
    have h2 := mul_le_mul_of_nonneg_left (hcap.trans h1) hY.le
    have h3 := mul_lt_mul_of_pos_left h16 c.hθ0
    rw [hT] at h2
    nlinarith
  -- b0 >= 0 and conclude
  have hb0' : 0 ≤ d * (1 - θ) - κ := by linarith
  have h18 : (1 + d * L) * (R * (1 - θ) + κ * θ) * (d * (1 - θ) - κ) ≤ θ * (h - θ * d * (p * L)) * (d * (1 - θ) - κ) :=
    mul_le_mul_of_nonneg_right (by linarith [hK]) hb0'
  have h20 : (1 + d * L) * ((1 - lam - h) * (R * (1 - θ) + κ * θ)) ≤ (1 + d * L) * ((d * (1 - θ) - κ) * (R * (1 - θ) + κ * θ)) := by
    have := mul_le_mul_of_nonneg_right hηh hB.le
    exact mul_le_mul_of_nonneg_left this hY.le
  nlinarith

end Minimality.A113a
