module

public import MathlibSubset

@[expose] public section

set_option autoImplicit false

namespace Minimality.A118

/-- Scalar hypotheses of the `A118` argument (σ = 1-θ, η = 1-lam, `l = p L`, B = Rσ+κθ, S = R+dθ).
Note that `l` appears only through `0 < l < 1`, `lam ≤ l` and the inequality `h1`; no formula for `L` is
used. -/
structure Core (p m h κ u R lam θ d Q R0 l : ℝ) : Prop where
  hp : 0 < p
  hl0 : 0 < lam
  hθ0 : 0 < θ
  hθ1 : θ < 1
  hh : 0 < h
  hhη : h ≤ 1 - lam
  hκ0 : 0 ≤ κ
  hκm : κ < m
  hd : 0 < d
  hR0 : 0 ≤ R0
  hu : 1 ≤ u
  hR : 0 < R
  eQ : Q = p * d * (R0 + θ * (1 - θ))
  hsd : (1 - θ) * d ≤ m
  htd : θ * d ≤ h
  h6 : m * θ ≤ h * (1 - θ)
  hRp : R ≤ p + m
  hQv : Q ≤ lam * (θ - lam)
  hQη : Q ≤ (1 - lam) * (R * (1 - θ) + κ * θ)
  hQmu : m * u * θ ≤ Q
  hpR : lam * u ≤ p * R
  hl : 0 < l
  hl1 : l < 1
  hlle : lam ≤ l
  h1 : (p * (1 - θ) + l * κ) * (R + d * θ) ≤ (1 - l) * Q

variable {p m h κ u R lam θ d Q R0 l : ℝ}

private theorem Q_pos (c : Core p m h κ u R lam θ d Q R0 l) : 0 < Q := by
  rw [c.eQ]
  have : 0 < R0 + θ * (1 - θ) := by nlinarith [c.hR0, mul_pos c.hθ0 (sub_pos.2 c.hθ1)]
  exact mul_pos (mul_pos c.hp c.hd) this

private theorem lam_lt_θ (c : Core p m h κ u R lam θ d Q R0 l) : lam < θ := by
  have := Q_pos c; have := c.hQv
  by_contra hh; push Not at hh
  nlinarith [c.hl0]

private theorem lam_lt_one (c : Core p m h κ u R lam θ d Q R0 l) : lam < 1 := by
  have := lam_lt_θ c; linarith [c.hθ1]

theorem m_pos (c : Core p m h κ u R lam θ d Q R0 l) : 0 < m := lt_of_le_of_lt c.hκ0 c.hκm

/-- `m ≤ λ η` -/
private theorem m_le (c : Core p m h κ u R lam θ d Q R0 l) : m ≤ lam * (1 - lam) := by
  have hθ := lam_lt_θ c
  have h1 : m * θ ≤ m * u * θ := by nlinarith [mul_nonneg (m_pos c).le (sub_nonneg.2 c.hu), c.hθ0]
  have h2 : lam * (θ - lam) ≤ lam * (1 - lam) * θ := by
    nlinarith [mul_pos (mul_pos c.hl0 c.hl0) (sub_pos.2 c.hθ1)]
  have : m * θ ≤ lam * (1 - lam) * θ := by linarith [c.hQmu, c.hQv]
  exact le_of_mul_le_mul_right this c.hθ0

private theorem sig_le_lam (c : Core p m h κ u R lam θ d Q R0 l) (hd : 1 - lam + κ ≤ d) : 1 - θ ≤ lam := by
  have h1 := m_le c
  have hη : 0 < 1 - lam := by linarith [lam_lt_one c]
  have hσ : 0 ≤ 1 - θ := by linarith [c.hθ1]
  have h2 : (1 - lam) * (1 - θ) ≤ lam * (1 - lam) := by
    linarith only [mul_le_mul_of_nonneg_right (show 1 - lam ≤ d by linarith [c.hκ0]) hσ,
      c.hsd, hd, h1, hσ]
  nlinarith

private theorem eta_le_θ (c : Core p m h κ u R lam θ d Q R0 l) (hd : 1 - lam + κ ≤ d) : 1 - lam ≤ θ := by
  linarith [sig_le_lam c hd]

private theorem etaθ_le_h (c : Core p m h κ u R lam θ d Q R0 l) (hd : 1 - lam + κ ≤ d) : (1 - lam) * θ ≤ h := by
  nlinarith [mul_le_mul_of_nonneg_right (show 1 - lam ≤ d by linarith [c.hκ0]) c.hθ0.le, c.htd]

private theorem b_nonneg (c : Core p m h κ u R lam θ d Q R0 l) (hd : 1 - lam + κ ≤ d) : κ ≤ d * (1 - θ) := by
  nlinarith [c.htd, c.hhη]

/-- (2a) `θ (m - κ) ≤ b = dσ - κ` -/
private theorem est2a (c : Core p m h κ u R lam θ d Q R0 l) (hd : 1 - lam + κ ≤ d) :
    θ * (m - κ) ≤ d * (1 - θ) - κ := by
  have hσ : 0 ≤ 1 - θ := by linarith [c.hθ1]
  have h1 : h * (1 - θ) ≤ (1 - lam) * (1 - θ) := mul_le_mul_of_nonneg_right c.hhη hσ
  have h2 : (1 - lam) * (1 - θ) ≤ (d - κ) * (1 - θ) :=
    mul_le_mul_of_nonneg_right (by linarith) hσ
  linarith only [c.h6, h1, h2]

private theorem B_pos (c : Core p m h κ u R lam θ d Q R0 l) : 0 < R * (1 - θ) + κ * θ := by
  nlinarith [mul_pos c.hR (sub_pos.2 c.hθ1), mul_nonneg c.hκ0 c.hθ0.le]

/-- (2b) `B ≥ θσ` -/
private theorem B_ge (c : Core p m h κ u R lam θ d Q R0 l) (hd : 1 - lam + κ ≤ d) :
    θ * (1 - θ) ≤ R * (1 - θ) + κ * θ := by
  have hη : 0 < 1 - lam := by linarith [lam_lt_one c]
  have hσ : 0 ≤ 1 - θ := by linarith [c.hθ1]
  have hm := m_pos c
  have h1 : d * (1 - θ) ≤ m * u := by nlinarith [mul_nonneg hm.le (sub_nonneg.2 c.hu), c.hsd]
  have h2 : θ * ((1 - lam) * (1 - θ)) ≤ θ * (m * u) := by
    have : (1 - lam) * (1 - θ) ≤ d * (1 - θ) :=
      mul_le_mul_of_nonneg_right (by linarith [c.hκ0]) hσ
    exact mul_le_mul_of_nonneg_left (this.trans h1) c.hθ0.le
  have h3 : (1 - lam) * (θ * (1 - θ)) ≤ (1 - lam) * (R * (1 - θ) + κ * θ) := by
    nlinarith [c.hQmu, c.hQη]
  exact le_of_mul_le_mul_left h3 hη

private theorem B_ge_hσ (c : Core p m h κ u R lam θ d Q R0 l) (hd : 1 - lam + κ ≤ d) :
    h * (1 - θ) ≤ R * (1 - θ) + κ * θ := by
  have := B_ge c hd
  have hσ : 0 ≤ 1 - θ := by linarith [c.hθ1]
  have : h ≤ θ := by linarith [eta_le_θ c hd, c.hhη]
  nlinarith [mul_le_mul_of_nonneg_right this hσ]

/-- (3) exact compensation inequality -/
private theorem est3 (c : Core p m h κ u R lam θ d Q R0 l) (hd : 1 - lam + κ ≤ d) :
    θ * h * ((R * (1 - θ) + κ * θ) - (p * (1 - θ) + κ)) ≤
      (R * (1 - θ) + κ * θ) * (d * (1 - θ) - κ) := by
  have hσ : 0 ≤ 1 - θ := by linarith [c.hθ1]
  have h2a := est2a c hd
  have hBh := B_ge_hσ c hd
  have hb : 0 ≤ d * (1 - θ) - κ := by linarith only [c.hκm, c.hθ0, mul_pos c.hθ0 (sub_pos.2 c.hκm), h2a]
  have e : (R * (1 - θ) + κ * θ) - (p * (1 - θ) + κ) = (1 - θ) * (R - p - κ) := by ring
  have s1 : θ * h * ((1 - θ) * (R - p - κ)) ≤ θ * h * ((1 - θ) * (m - κ)) := by
    have : R - p - κ ≤ m - κ := by linarith [c.hRp]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hσ) (mul_nonneg c.hθ0.le c.hh.le)
  have s2 : θ * h * ((1 - θ) * (m - κ)) ≤ h * (1 - θ) * (d * (1 - θ) - κ) := by
    have := mul_le_mul_of_nonneg_left h2a (mul_nonneg c.hh.le hσ)
    nlinarith
  have s3 : h * (1 - θ) * (d * (1 - θ) - κ) ≤ (R * (1 - θ) + κ * θ) * (d * (1 - θ) - κ) :=
    mul_le_mul_of_nonneg_right hBh hb
  rw [e]; linarith

private theorem p_le_eta (c : Core p m h κ u R lam θ d Q R0 l) (hd : 1 - lam + κ ≤ d) :
    p ≤ (1 - lam) * (1 - l) := by
  have hσ : 0 < 1 - θ := sub_pos.2 c.hθ1
  have hη : 0 < 1 - lam := by linarith [lam_lt_one c]
  have hQp := Q_pos c
  have hb := b_nonneg c hd
  have hS : 0 < R + d * θ := by nlinarith [mul_pos c.hd c.hθ0, c.hR]
  have hBS : R * (1 - θ) + κ * θ ≤ (1 - θ) * (R + d * θ) := by nlinarith [mul_nonneg c.hθ0.le (sub_nonneg.2 hb)]
  have h2 : 0 ≤ l * κ * (R + d * θ) := mul_nonneg (mul_nonneg c.hl.le c.hκ0) hS.le
  have h3 : p * (1 - θ) * (R + d * θ) ≤ (1 - l) * ((1 - lam) * ((1 - θ) * (R + d * θ))) := by
    have := mul_le_mul_of_nonneg_left (c.hQη.trans (mul_le_mul_of_nonneg_left hBS hη.le)) (sub_nonneg.2 c.hl1.le)
    linarith only [c.h1, h2, this]
  have h4 : 0 < (1 - θ) * (R + d * θ) := mul_pos hσ hS
  nlinarith only [h3, h4]

private theorem p_le_eta2 (c : Core p m h κ u R lam θ d Q R0 l) (hd : 1 - lam + κ ≤ d) :
    p ≤ (1 - lam) ^ 2 := by
  have := p_le_eta c hd
  nlinarith [lam_lt_one c, c.hlle, c.hl0]

private theorem R_le_eta (c : Core p m h κ u R lam θ d Q R0 l) (hd : 1 - lam + κ ≤ d) : R ≤ 1 - lam := by
  have := p_le_eta2 c hd; have := c.hRp; have := m_le c; nlinarith

private theorem θp_ge (c : Core p m h κ u R lam θ d Q R0 l) (hd : 1 - lam + κ ≤ d) :
    p + d * (1 - θ) ≤ θ := by
  have := p_le_eta2 c hd; have := eta_le_θ c hd; have := c.hsd; have := m_le c
  nlinarith [c.hl0, lam_lt_one c]

/-- (4) `(p+d) Q ≤ θ h p S` -/
private theorem est4 (c : Core p m h κ u R lam θ d Q R0 l) (hd : 1 - lam + κ ≤ d) :
    (p + d) * Q ≤ θ * h * p * (R + d * θ) := by
  have hRη := R_le_eta c hd
  have hθp := θp_ge c hd
  have hηθ := eta_le_θ c hd
  have hηh := etaθ_le_h c hd
  have hη : 0 < 1 - lam := by linarith [lam_lt_one c]
  have hθS : R * (p + d) ≤ θ * (R + d * θ) := by
    linarith only [mul_le_mul_of_nonneg_left (show R ≤ θ by linarith) (mul_pos c.hd c.hθ0).le,
      mul_le_mul_of_nonneg_left hθp c.hR.le, hRη, hηθ, hθp]
  have hS : 0 < R + d * θ := by nlinarith [mul_pos c.hd c.hθ0, c.hR]
  have h1 : (1 - lam) * (R * (p + d)) ≤ h * (R + d * θ) := by
    nlinarith [mul_le_mul_of_nonneg_left hθS hη.le, mul_le_mul_of_nonneg_right hηh hS.le]
  have hθη : θ - lam ≤ θ * (1 - lam) := by nlinarith only [c.hθ1, c.hl0, hηθ, hη]
  have hθp0 : 0 < θ * p := mul_pos c.hθ0 c.hp
  have h2 : θ * p * ((1 - lam) * (R * (p + d))) ≤ θ * p * (h * (R + d * θ)) :=
    mul_le_mul_of_nonneg_left h1 hθp0.le
  have hpd : 0 < p + d := add_pos c.hp c.hd
  have h3 : (θ - lam) * (p * R) * (p + d) ≤ θ * p * ((1 - lam) * (R * (p + d))) := by
    have := mul_le_mul_of_nonneg_right hθη (mul_nonneg (mul_nonneg c.hp.le c.hR.le) hpd.le)
    linarith only [this]
  have hθl := lam_lt_θ c
  have h4 : (θ - lam) * (lam * 1) * (p + d) ≤ (θ - lam) * (p * R) * (p + d) := by
    have := mul_le_mul_of_nonneg_left (show lam * 1 ≤ p * R by nlinarith only [c.hpR, c.hu, c.hl0, hη])
      (sub_nonneg.2 hθl.le)
    linarith only [mul_le_mul_of_nonneg_right this hpd.le, this, hpd]
  have h5 : Q * (p + d) ≤ lam * (θ - lam) * (p + d) := mul_le_mul_of_nonneg_right c.hQv hpd.le
  linarith only [h2, h3, h4, h5]

/-- (5)/(6) identities, in the form used -/
private theorem id5 (p l κ Q S σ : ℝ) :
    (1 - l) * (Q + κ * S) = S * (p * σ + κ) + ((1 - l) * Q - (p * σ + l * κ) * S) := by ring

private theorem id6 (p d l κ Q S σ : ℝ) :
    (p + d * l) * (Q + κ * S) =
      (p + d) * Q - p * S * (d * σ - κ) - d * ((1 - l) * Q - (p * σ + l * κ) * S) := by ring

/-- (7) hlow, multiplied by p:  `B (p + d l) ≤ p θ h (1 - l)` -/
theorem hlow_core (c : Core p m h κ u R lam θ d Q R0 l) (hd : 1 - lam + κ ≤ d) :
    (R * (1 - θ) + κ * θ) * (p + d * l) ≤ p * θ * h * (1 - l) := by
  have hB := B_pos c
  have hS : 0 < R + d * θ := by nlinarith [mul_pos c.hd c.hθ0, c.hR]
  have hQp := Q_pos c
  have hC : 0 < Q + κ * (R + d * θ) := by nlinarith [mul_nonneg c.hκ0 hS.le]
  have hF : 0 ≤ (1 - l) * Q - (p * (1 - θ) + l * κ) * (R + d * θ) := by linarith [c.h1]
  have e3 := est3 c hd
  have e4 := est4 c hd
  have i5 := id5 p l κ Q (R + d * θ) (1 - θ)
  have i6 := id6 p d l κ Q (R + d * θ) (1 - θ)
  set B := R * (1 - θ) + κ * θ with hBd
  set S := R + d * θ with hSd
  set C := Q + κ * S with hCd
  set F := (1 - l) * Q - (p * (1 - θ) + l * κ) * S with hFd
  set b := d * (1 - θ) - κ with hbd
  -- B (p + d l) C <= p θ h (1-l) C
  have s1 : B * ((p + d * l) * C) ≤ B * ((p + d) * Q - p * S * b) := by
    rw [i6]; linarith only [mul_nonneg hB.le (mul_nonneg c.hd.le hF), hB, hF]
  have s2 : B * ((p + d) * Q - p * S * b) ≤ p * S * (θ * h * B - B * b) := by
    linarith only [mul_le_mul_of_nonneg_left e4 hB.le, e4, hB]
  have s3 : p * S * (θ * h * B - B * b) ≤ p * S * (θ * h * (p * (1 - θ) + κ)) := by
    have := mul_le_mul_of_nonneg_left (show θ * h * B - B * b ≤ θ * h * (p * (1 - θ) + κ) by linarith only [e3])
      (mul_pos c.hp hS).le
    exact this
  have s4 : p * S * (θ * h * (p * (1 - θ) + κ)) ≤ p * θ * h * ((1 - l) * C) := by
    have : S * (p * (1 - θ) + κ) ≤ (1 - l) * C := by rw [i5]; linarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg (mul_nonneg c.hp.le c.hθ0.le) c.hh.le)
    linarith only [this]
  have : B * (p + d * l) * C ≤ p * θ * h * (1 - l) * C := by linarith only [s1, s2, s3, s4]
  exact le_of_mul_le_mul_right this hC

theorem keyK_core (c : Core p m h κ u R lam θ d Q R0 l) (hd : 1 - lam + κ ≤ d) :
    (R * (1 - θ) + κ * θ) * (p + d * l) ≤ p * (θ * (h - θ * d * l)) := by
  have := hlow_core c hd
  nlinarith [mul_nonneg (mul_nonneg c.hp.le c.hθ0.le) (mul_nonneg c.hl.le (sub_nonneg.2 c.htd))]

end Minimality.A118
