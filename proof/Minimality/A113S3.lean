module

public import Minimality.A113S2
public import Minimality.A118core

@[expose] public section

set_option autoImplicit false

namespace Minimality.A113a

variable {p m h κ u v0 R lam θ d Q D4 R0 : ℝ}

/-- regime `d >= η + κ`: basic consequences -/
private theorem b0_nonneg (c : Sc p m h κ u v0 R lam θ d Q D4 R0) (hd : 1 - lam + κ ≤ d) :
    κ ≤ d * (1 - θ) := by
  linarith [c.htd, c.hhη]

/-- the Sc fields plus `hL`, `hG` give the A118 `Core` hypotheses with `l = p L` -/
private theorem toCore (c : Sc p m h κ u v0 R lam θ d Q D4 R0) {L : ℝ} (hL : L * p * (lam - κ) = lam - m)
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
  have hY : 0 < 1 + d * L := by linarith only [mul_pos c.hd hLp]
  have hB : 0 < R * (1 - θ) + κ * θ := by linarith only [mul_pos hRp hσ, mul_nonneg c.hκ0 c.hθ0.le]
  have hb0 := b0_nonneg c hd
  have hηh : 1 - lam - h ≤ d * (1 - θ) - κ := by linarith [c.htd]
  have hA0 : 0 < p * θ + h := by linarith only [mul_pos c.hp c.hθ0, c.hh]
  have hQe : Q = p * d * (R0 + θ * (1 - θ)) := c.eQ
  -- (16)
  have h16 : (d * (1 - θ) - κ) * (p * θ + h) < (1 + d * L) * (Q - κ * (p * θ + h)) := by
    have := mul_lt_mul_of_pos_left hz c.hd
    linarith
  -- cap
  have hcap : θ * (p * d * R0 - h * κ) ≤ Q - h * (R * (1 - θ) + κ * θ) := by
    have := mul_le_mul_of_nonneg_left c.k4 (show 0 ≤ 1 - θ by linarith)
    linarith
  have hT : p * d * R0 - h * κ = (Q - κ * (p * θ + h)) - p * θ * (d * (1 - θ) - κ) := by rw [hQe]; ring
  have h17 : (1 + d * L) * ((1 - lam - h) * (R * (1 - θ) + κ * θ)) > θ * (d * (1 - θ) - κ) * (h - p * θ * d * L) := by
    have h1 : Q - h * (R * (1 - θ) + κ * θ) ≤ (1 - lam - h) * (R * (1 - θ) + κ * θ) := by linarith only [c.hQη]
    have h2 := mul_le_mul_of_nonneg_left (hcap.trans h1) hY.le
    have h3 := mul_lt_mul_of_pos_left h16 c.hθ0
    rw [hT] at h2
    linarith
  -- b0 >= 0 and conclude
  have hb0' : 0 ≤ d * (1 - θ) - κ := by linarith
  have h18 : (1 + d * L) * (R * (1 - θ) + κ * θ) * (d * (1 - θ) - κ) ≤ θ * (h - θ * d * (p * L)) * (d * (1 - θ) - κ) :=
    mul_le_mul_of_nonneg_right (by linarith [hK]) hb0'
  have h20 : (1 + d * L) * ((1 - lam - h) * (R * (1 - θ) + κ * θ)) ≤ (1 + d * L) * ((d * (1 - θ) - κ) * (R * (1 - θ) + κ * θ)) := by
    have := mul_le_mul_of_nonneg_right hηh hB.le
    exact mul_le_mul_of_nonneg_left this hY.le
  linarith

end Minimality.A113a
