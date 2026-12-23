module

public import MathlibSubset
public import Minimality.A91

@[expose] public section

set_option autoImplicit false

namespace Minimality.A114a

section Scalars
variable {p m h κ u v R lam θ d0 Q B0 v0 R0 P U V D4 D5 : ℝ}

/-- (9) of A114 2a: `θ η H0 n <= (η - H0) Q` with `H0 = u - p`, `n = m - κ`. -/
private theorem sc9 (hp : 0 < p) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hl1 : lam < 1) (hR : 0 ≤ R)
    (hH0 : 0 < u - p)
    (eP : P = R0 + θ * (1 - θ)) (eQ : Q = p * d0 * P) (eB0 : B0 = v * (1 - θ) + κ) (eR : R = v + κ)
    (k2 : u ≤ p + h) (k3 : m * u ≤ p * d0 * (R0 + (1 - θ))) (k4 : h * R ≤ p * d0 * (R0 + θ))
    (c1 : (1 - θ) * d0 ≤ m) (q2 : Q ≤ (1 - lam) * B0) :
    θ * (1 - lam) * (u - p) * (m - κ) ≤ ((1 - lam) - (u - p)) * Q := by
  have hσ : 0 < 1 - θ := by linarith only [hθ1]
  have hη : 0 < 1 - lam := by linarith only [hl1]
  have hH0h : u - p ≤ h := by linarith only [k2]
  have hτ1 : m * (u - p) ≤ p * d0 * R0 := by
    linarith only [mul_le_mul_of_nonneg_left c1 hp.le, k3]
  have hτ2 : (u - p) * R ≤ p * d0 * R0 + p * d0 * θ := by
    linarith only [mul_le_mul_of_nonneg_right hH0h hR, k4]
  have hB0 : B0 = R * (1 - θ) + κ * θ := by rw [eB0, eR]; ring
  have hQe : Q = p * d0 * (R0 + θ * (1 - θ)) := by rw [eQ, eP]
  have hQge : θ * (u - p) * m + (1 - θ) * (u - p) * R ≤ Q := by
    rw [hQe]
    linarith only [mul_le_mul_of_nonneg_left hτ1 hθ0.le, mul_le_mul_of_nonneg_left hτ2 hσ.le]
  have hQge' : θ * (u - p) * (m - κ) + (u - p) * B0 ≤ Q := by
    rw [hB0]; linarith only [hQge]
  linarith only [mul_le_mul_of_nonneg_left hQge' hη.le, mul_le_mul_of_nonneg_left q2 hH0.le]

set_option maxHeartbeats 1600000 in
/-- `V > 0` for `p < η v` (A114 2a). -/
theorem sc_Vpos (hp : 0 < p) (hm : 0 < m) (hh : 0 < h) (hκ0 : 0 ≤ κ) (hmL : m ≤ lam)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd0 : 0 < d0)
    (hR0 : 0 ≤ R0) (hκ : κ < m) (hl1 : lam < 1)
    (hu1 : 1 ≤ u) (hv0 : 0 < v0) (hv01 : v0 ≤ 1) (hv : 0 < v) (hvv0 : v ≤ v0)
    (e1 : (1 - lam) / u + lam / v0 = 1) (e2 : R = v0 * (1 + κ / u))
    (eP : P = R0 + θ * (1 - θ)) (eQ : Q = p * d0 * P) (eB0 : B0 = v * (1 - θ) + κ) (eR : R = v + κ)
    (k2 : u ≤ p + h) (k3 : m * u ≤ p * d0 * (R0 + (1 - θ)))
    (k4 : h * R ≤ p * d0 * (R0 + θ))
    (c1 : (1 - θ) * d0 ≤ m) (q1 : Q ≤ u * lam * θ) (q2 : Q ≤ (1 - lam) * B0)
    (hpη : p < (1 - lam) * v)
    (hU : (1 - U) * u = (1 - V) * v0) (hδ : v - p = U * (m - κ) + V * (h + R)) : 0 < V := by
  have hl0 : 0 < lam := lt_of_lt_of_le hm hmL
  have hu : 0 < u := by linarith only [hu1, hθ0, hθ1]
  have hη : 0 < 1 - lam := by linarith only [hl1]
  have hσ : 0 < 1 - θ := by linarith only [hθ1]
  have e1' : (1 - lam) * v0 + lam * u = u * v0 := by field_simp at e1; linarith only [e1]
  have hul : u * lam = v0 * (u - (1 - lam)) := by linarith only [e1']
  have hκu : 0 ≤ κ / u := div_nonneg hκ0 hu.le
  have hRv0 : v0 ≤ R := by rw [e2]; exact le_mul_of_one_le_right hv0.le (by linarith only [hκu])
  have hR : 0 ≤ R := by linarith only [eR, hv, hκ0]
  have hpv : p < v := by linarith only [hpη, mul_pos hl0 hv]
  have hH0 : 0 < u - p := by linarith only [hpv, hu1, hv01, hvv0]
  have hQpos : 0 < Q := by
    rw [eQ, eP]; have : 0 < R0 + θ * (1 - θ) := by exact add_pos_of_nonneg_of_pos hR0 (mul_pos hθ0 hσ)
    positivity
  have key := sc9 hp hθ0 hθ1 hl1 hR hH0 eP eQ eB0 eR k2 k3 k4 c1 q2
  have hn : 0 < m - κ := by linarith only [hκ]
  have hlhs : 0 < θ * (1 - lam) * (u - p) * (m - κ) := by positivity
  have hηH : 0 < (1 - lam) - (u - p) := by
    by_contra hc; push Not at hc
    have := mul_nonneg (neg_nonneg.2 hc) hQpos.le
    linarith only [hlhs, key, this]
  -- (9): η H0 n <= (η - H0) u λ
  have k9 : (1 - lam) * (u - p) * (m - κ) ≤ ((1 - lam) - (u - p)) * (u * lam) := by
    have h1 : ((1 - lam) - (u - p)) * Q ≤ ((1 - lam) - (u - p)) * (u * lam * θ) :=
      mul_le_mul_of_nonneg_left q1 hηH.le
    have : θ * ((1 - lam) * (u - p) * (m - κ)) ≤ θ * (((1 - lam) - (u - p)) * (u * lam)) := by
      linarith only [h1, key]
    exact le_of_mul_le_mul_left this hθ0
  by_contra hV; push Not at hV
  have hUu : U * u ≤ u - v0 := by linarith only [hU, mul_nonpos_of_nonpos_of_nonneg hV hv0.le]
  have hδu : (v - p) * u ≤ (m - κ) * (u - v0) := by
    have : (v - p) * u ≤ U * u * (m - κ) := by
      rw [hδ]; linarith only [mul_nonpos_of_nonpos_of_nonneg hV (mul_nonneg (by linarith only [eR, hh, hm, hmL, hpv, hu1, hηH, hκ0]) hu.le : (0:ℝ) ≤ (h + R) * u)]
    linarith only [this, mul_le_mul_of_nonneg_right hUu hn.le]
  have hδl : lam * v ≤ v - p := by linarith only [hpη]
  have h2 : lam * v * u ≤ (m - κ) * (u - v0) := by linarith only [hδu, mul_le_mul_of_nonneg_right hδl hu.le]
  have huv0 : 0 < u - v0 :=
    pos_of_mul_pos_right ((mul_pos (sub_pos.2 hpv) hu).trans_le hδu) hn.le
  have h3 : (1 - lam) * (u - p) * lam * v * u ≤ ((1 - lam) - (u - p)) * (u * lam) * (u - v0) := by
    have := mul_le_mul_of_nonneg_left h2 (mul_pos hη hH0).le
    linarith only [this, mul_le_mul_of_nonneg_right k9 huv0.le]
  have h4 : (1 - lam) * (u - p) * v ≤ ((1 - lam) - (u - p)) * (u - v0) := by
    have hul0 : 0 < u * lam := by positivity
    have : (u * lam) * ((1 - lam) * (u - p) * v) ≤ (u * lam) * (((1 - lam) - (u - p)) * (u - v0)) := by
      linarith only [h3]
    exact le_of_mul_le_mul_left this hul0
  have h5 : (u - p) * (u - lam * v) ≤ (1 - lam) * (u - v) := by
    have := mul_le_mul_of_nonneg_left (sub_le_sub_left hvv0 u) hηH.le
    linarith only [h4, this]
  have h6 : (u - (1 - lam) * v) * (u - lam * v) ≤ (1 - lam) * (u - v) := by
    have : 0 < u - lam * v := by linarith only [mul_pos hη hv, hvv0, hv01, hu1]
    have := mul_le_mul_of_nonneg_right (by linarith only [hpη] : u - (1 - lam) * v ≤ u - p) this.le
    linarith only [this, h5]
  have h7 : 0 < (u - (1 - lam)) * (u - v) + (1 - lam) * lam * v ^ 2 := by
    have : 0 ≤ u - v := by linarith only [huv0, hvv0]
    have : 0 < u - (1 - lam) := by linarith only [hm, hmL, hu1]
    positivity
  linarith only [h6, h7]

/-- (14) and (6): `K = v R0 - κ θ > 0`, `θ (R - p) <= p R0`. -/
theorem sc_K (hp : 0 < p) (hκ0 : 0 ≤ κ) (hθ0 : 0 < θ)
    (hd0 : 0 < d0) (hv : 0 < v) (hpv : p < v) (eR : R = v + κ)
    (k4 : h * R ≤ p * d0 * (R0 + θ)) (c2 : θ * d0 ≤ h) :
    θ * (R - p) ≤ p * R0 ∧ 0 < v * R0 - κ * θ := by
  have hRp : 0 < R - p := by linarith only [eR, hpv, hκ0]
  have h1 : θ * d0 * (R - p) ≤ p * d0 * R0 := by
    linarith only [mul_le_mul_of_nonneg_right c2 hRp.le, mul_le_mul_of_nonneg_left c2 hp.le, k4]
  have h2 : θ * (R - p) ≤ p * R0 := by
    have : d0 * (θ * (R - p)) ≤ d0 * (p * R0) := by linarith only [h1]
    exact le_of_mul_le_mul_left this hd0
  refine ⟨h2, ?_⟩
  have h3 : θ * (v * (R - p) - p * κ) ≤ p * (v * R0 - κ * θ) := by
    linarith only [mul_le_mul_of_nonneg_left h2 hv.le]
  have h4 : 0 < θ * (v * (R - p) - p * κ) := by
    have : v * (R - p) - p * κ = (v - p) * R := by rw [eR]; ring
    rw [this]; have h5 : 0 < v - p := by linarith only [hpv]
    exact mul_pos hθ0 (mul_pos h5 (by linarith only [eR, hp, hpv, hκ0]))
  have : 0 < p * (v * R0 - κ * θ) := lt_of_lt_of_le h4 h3
  exact pos_of_mul_pos_right this hp.le

set_option maxHeartbeats 1600000 in
/-- strict `d0 K < Q` (A114 2c): `δ Q < p d0 θ B0` with `δ = v - p`. -/
theorem sc_dK (hp : 0 < p) (hm : 0 < m) (hκ0 : 0 ≤ κ) (hmL : m ≤ lam)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd0 : 0 < d0)
    (hR0 : 0 ≤ R0) (hκ : κ < m) (hl1 : lam < 1) (hhη : h ≤ 1 - lam)
    (hu1 : 1 ≤ u) (hv0 : 0 < v0)
    (e1 : (1 - lam) / u + lam / v0 = 1) (e2 : R = v0 * (1 + κ / u))
    (eP : P = R0 + θ * (1 - θ)) (eQ : Q = p * d0 * P) (eB0 : B0 = v * (1 - θ) + κ) (eR : R = v + κ)
    (k1 : R ≤ p + m) (k3 : m * u ≤ p * d0 * (R0 + (1 - θ)))
    (k4 : h * R ≤ p * d0 * (R0 + θ))
    (c2 : θ * d0 ≤ h) (c3 : p * d0 * R0 ≤ m * h) (q1 : Q ≤ u * lam * θ) (q2 : Q ≤ (1 - lam) * B0) :
    (v - p) * Q < p * d0 * θ * B0 := by
  have hl0 : 0 < lam := lt_of_lt_of_le hm hmL
  have hu : 0 < u := by linarith only [hu1, hθ0, hθ1]
  have hη : 0 < 1 - lam := by linarith only [hl1]
  have hσ : 0 < 1 - θ := by linarith only [hθ1]
  have e1' : (1 - lam) * v0 + lam * u = u * v0 := by field_simp at e1; linarith only [e1]
  have hul : u * lam = v0 * (u - (1 - lam)) := by linarith only [e1']
  have hκu : 0 ≤ κ / u := div_nonneg hκ0 hu.le
  have hRv0 : v0 ≤ R := by rw [e2]; exact le_mul_of_one_le_right hv0.le (by linarith only [hκu])
  have hQe : Q = p * d0 * (R0 + θ * (1 - θ)) := by rw [eQ, eP]
  have hQpos : 0 < Q := by
    rw [hQe]; have : 0 < R0 + θ * (1 - θ) := by exact add_pos_of_nonneg_of_pos hR0 (mul_pos hθ0 hσ)
    positivity
  have hn : 0 < m - κ := by linarith only [hκ]
  have huη : 0 < u - (1 - lam) := by linarith only [hm, hmL, hu1]
  have hB0 : B0 = R * (1 - θ) + κ * θ := by rw [eB0, eR]; ring
  -- slack decomposition
  have s1 : 0 ≤ p * d0 * θ * (B0 - v0 * (1 - θ)) := by
    have : 0 ≤ B0 - v0 * (1 - θ) := by rw [hB0]; linarith only [mul_nonneg hκ0 hθ0.le, mul_le_mul_of_nonneg_right hRv0 hσ.le]
    positivity
  have hs3 : m * u - m * h ≤ p * d0 * (1 - θ) := by linarith only [k3, c3]
  have s2 : 0 ≤ θ * v0 * (p * d0 * (1 - θ) - m * (u - h)) := by
    have : 0 ≤ p * d0 * (1 - θ) - m * (u - h) := by linarith only [hs3]
    positivity
  have s3 : 0 ≤ θ * v0 * (κ * (u - (1 - lam)) + m * ((1 - lam) - h)) := by
    have : 0 ≤ κ * (u - (1 - lam)) + m * ((1 - lam) - h) := by
      have := mul_nonneg hκ0 huη.le
      have := mul_nonneg hm.le (sub_nonneg.2 hhη)
      linarith
    positivity
  have s4 : 0 ≤ (m - κ) * (u * lam * θ - Q) := mul_nonneg hn.le (sub_nonneg.2 q1)
  have s5 : 0 ≤ (p + m - R) * Q := mul_nonneg (by linarith only [k1]) hQpos.le
  have iden : p * d0 * θ * B0 - (v - p) * Q =
      p * d0 * θ * (B0 - v0 * (1 - θ)) + θ * v0 * (p * d0 * (1 - θ) - m * (u - h)) +
      θ * v0 * (κ * (u - (1 - lam)) + m * ((1 - lam) - h)) + (m - κ) * (u * lam * θ - Q) +
      (p + m - R) * Q := by
    have hnu : (m - κ) * (u * lam * θ) = (m - κ) * (v0 * (u - (1 - lam)) * θ) := by
      rw [show u * lam * θ = (u * lam) * θ by ring, hul]
    have : (v - p) = (m - κ) - (p + m - R) := by rw [eR]; ring
    rw [this]
    linarith only [hnu]
  by_contra hcon; push Not at hcon
  have hsum : 0 ≤ p * d0 * θ * B0 - (v - p) * Q := by rw [iden]; positivity
  have hX : p * d0 * θ * B0 - (v - p) * Q = 0 := by linarith only [hcon, iden, s1, s2, s3, s4, s5]
  have z5 : (p + m - R) * Q = 0 := by
    rw [iden] at hX; linarith only [hX, s1, s2, s3, s4, s5]
  have z3 : θ * v0 * (κ * (u - (1 - lam)) + m * ((1 - lam) - h)) = 0 := by
    rw [iden] at hX; linarith only [hX, s1, s2, s3, s4, s5]
  have z2 : θ * v0 * (p * d0 * (1 - θ) - m * (u - h)) = 0 := by
    rw [iden] at hX; linarith only [hX, s1, s2, s3, s4, s5]
  have hR' : R = p + m := by
    rcases mul_eq_zero.1 z5 with h | h
    · linarith only [h, k1]
    · exact absurd h hQpos.ne'
  have hin : 0 < θ * v0 := by positivity
  have z3' : κ * (u - (1 - lam)) + m * ((1 - lam) - h) = 0 := by
    rcases mul_eq_zero.1 z3 with h | h
    · exact absurd h hin.ne'
    · exact h
  have z2' : p * d0 * (1 - θ) - m * (u - h) = 0 := by
    rcases mul_eq_zero.1 z2 with h | h
    · exact absurd h hin.ne'
    · exact h
  have hκ00 : κ = 0 := by
    have a1 := mul_nonneg hκ0 huη.le
    have a2 := mul_nonneg hm.le (sub_nonneg.2 hhη)
    have : κ * (u - (1 - lam)) = 0 := by linarith only [a1, a2, z3']
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h huη.ne'
  have hhe : h = 1 - lam := by
    have a1 := mul_nonneg hκ0 huη.le
    have a2 := mul_nonneg hm.le (sub_nonneg.2 hhη)
    have : m * ((1 - lam) - h) = 0 := by linarith only [a1, a2, z3']
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hm.ne'
    · linarith only [h', hhη]
  have hτ : p * d0 * R0 = m * h := by linarith only [k3, c3, z2']
  subst hκ00
  have hτ' : p * d0 * R0 = m * (1 - lam) := by rw [← hhe]; exact hτ
  have hk4 : (1 - lam) * (p + m) ≤ p * d0 * R0 + p * d0 * θ := by
    have := k4; rw [hhe, hR'] at this; linarith only [this]
  have hdθ : (1 - lam) ≤ d0 * θ := by
    have : p * (1 - lam) ≤ p * (d0 * θ) := by linarith only [hk4, hτ']
    exact le_of_mul_le_mul_left this hp
  have hdθ' : d0 * θ = 1 - lam := by
    have := c2; rw [hhe] at this; exact le_antisymm (by linarith only [this]) hdθ
  have hq : Q ≤ (1 - lam) * ((p + m) * (1 - θ)) := by
    have := q2; rw [hB0, hR'] at this; linarith only [this]
  have hQ2 : Q = m * (1 - lam) + p * (1 - lam) * (1 - θ) := by
    have e := congrArg (fun z => p * (1 - θ) * z) hdθ'
    rw [hQe]; linarith only [hτ', e]
  linarith only [hq, hQ2, mul_pos (mul_pos hm hη) hθ0]

set_option maxHeartbeats 3200000 in
/-- the cross-multiplied depth gap `z4 - z5 > 0` at `M` for `p < η v` (A114 2c, (16)-(19)). -/
theorem sc_gq (hp : 0 < p) (hm : 0 < m) (hκ0 : 0 ≤ κ) (hmL : m ≤ lam)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd0 : 0 < d0) (hl1 : lam < 1) (hhη : h ≤ 1 - lam)
    (hu1 : 1 ≤ u) (hv0 : 0 < v0) (hv01 : v0 ≤ 1) (hv : 0 < v) (hvv0 : v ≤ v0)
    (e1 : (1 - lam) / u + lam / v0 = 1) (e2 : R = v0 * (1 + κ / u))
    (eP : P = R0 + θ * (1 - θ)) (eQ : Q = p * d0 * P) (eB0 : B0 = v * (1 - θ) + κ) (eR : R = v + κ)
    (k1 : R ≤ p + m) (k2 : u ≤ p + h) (k4 : h * R ≤ p * d0 * (R0 + θ))
    (c3 : p * d0 * R0 ≤ m * h) (q2 : Q ≤ (1 - lam) * B0)
    (hpv : p < v) (hQpos : 0 < Q) (hK : 0 < v * R0 - κ * θ) (hdK : d0 * (v * R0 - κ * θ) < Q)
    (hD5 : 0 < D5) (hD4d : D4 ≤ d0)
    (h10 : m ≤ D4 → p * d0 * (1 - θ) - u * (lam - m) ≤ p * D5) (hH : u - p ≤ 1 - lam) :
    0 < Q * (u + κ) - D4 * ((1 - lam) * Q + (1 - lam) * u * (v * R0 - κ * θ)) +
      D5 * (Q * ((1 - lam) + R) + (1 - lam) * v * (v * R0 - κ * θ)) := by
  have hl0 : 0 < lam := lt_of_lt_of_le hm hmL
  have hu : 0 < u := by linarith only [hu1, hθ0, hθ1]
  have hη : 0 < 1 - lam := by linarith only [hl1]
  have e1' : (1 - lam) * v0 + lam * u = u * v0 := by field_simp at e1; linarith only [e1]
  have hul : u * lam = v0 * (u - (1 - lam)) := by linarith only [e1']
  have hκu : 0 ≤ κ / u := div_nonneg hκ0 hu.le
  have hRv0 : v0 ≤ R := by rw [e2]; exact le_mul_of_one_le_right hv0.le (by linarith only [hκu])
  have hQe : Q = p * d0 * (R0 + θ * (1 - θ)) := by rw [eQ, eP]
  have hB0 : B0 = R * (1 - θ) + κ * θ := by rw [eB0, eR]; ring
  generalize hKd : v * R0 - κ * θ = K at *
  have hK2 : 0 ≤ (1 - lam) * Q + (1 - lam) * u * K := by positivity
  have hDK : 0 < (1 - lam) * Q + (1 - lam) * u * K := by positivity
  have hX5 : 0 < D5 * (Q * ((1 - lam) + R) + (1 - lam) * v * K) := by
    have : 0 < R := by linarith only [eR, hp, hpv, hκ0]
    positivity
  rcases le_total D4 m with hc | hc
  · have X1 : D4 * ((1 - lam) * Q) ≤ m * ((1 - lam) * Q) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    have X2 : D4 * ((1 - lam) * u * K) ≤ d0 * ((1 - lam) * u * K) :=
      mul_le_mul_of_nonneg_right hD4d (by positivity)
    have X3 : (1 - lam) * u * (d0 * K) ≤ (1 - lam) * u * Q :=
      mul_le_mul_of_nonneg_left hdK.le (by positivity)
    have X4 : 0 < Q * (lam * u + κ - m * (1 - lam)) := by
      apply mul_pos hQpos
      linarith only [hmL, hκ0, mul_pos hm hl0, mul_nonneg hl0.le (sub_nonneg.2 hu1), mul_pos hm hη]
    linarith only [X1, X2, X3, X4, hX5]
  · have h10' := h10 hc
    have hpR : p < R := by linarith only [eR, hpv, hκ0]
    have hpl : lam ≤ p := by linarith only [hhη, hu1, k2]
    have hH0 : 0 < u - p := by linarith only [hpv, hu1, hv01, hvv0]
    have hRm : 0 ≤ R - m := by linarith only [eR, hhη, hmL, hpv, hu1, hκ0, k2]
    have hnd : 0 ≤ p + m - R := by linarith only [k1]
    have hphp : (u - p) * (R - m) ≤ p * d0 * θ := by
      have h1 : h * (R - m) ≤ p * d0 * θ := by linarith only [k4, c3]
      have h2 := mul_le_mul_of_nonneg_right (by linarith only [k2] : u - p ≤ h) hRm
      linarith only [h1, h2]
    have hvl : (1 - lam) * v0 ≤ u * p := by
      have hle : v0 ≤ p + lam := by linarith only [hRv0, k1, hmL]
      linarith only [e1', mul_le_mul_of_nonneg_left hle hu.le]
    have hetal : (1 - lam) * lam ≤ p * (u - (1 - lam)) := by
      have h1 : v0 * ((1 - lam) * lam) ≤ v0 * (p * (u - (1 - lam))) := by
        have := mul_le_mul_of_nonneg_right hvl hl0.le
        linarith only [this, congrArg (p * ·) hul]
      exact le_of_mul_le_mul_left h1 hv0
    have huη : 0 ≤ u - (1 - lam) := by linarith only [hm, hmL, hu1]
    have hb : (u - (1 - lam)) * (u - p) ≤ (1 - lam) * u := by
      have := mul_le_mul_of_nonneg_left hH huη
      linarith only [this, mul_nonneg hη.le hη.le]
    have G1 := mul_le_mul_of_nonneg_left hphp huη
    have G2 := mul_le_mul_of_nonneg_right hb hnd
    have G3 := mul_le_mul_of_nonneg_right hetal (by linarith only [hm, hmL, hpv, hu1, hv01, hvv0] : 0 ≤ lam + (u - p))
    have G3' : 0 ≤ (1 - lam) * lam * lam := by positivity
    have G4 := mul_le_mul_of_nonneg_left h10' hη.le
    have G5 : 0 < p * p * D5 := by positivity
    have G6 : 0 ≤ p * D5 * (R - p) := mul_nonneg (by positivity) (by linarith only [eR, hpv, hκ0])
    have hE : 0 < p * (u + κ) - p * d0 * (1 - lam) - (1 - lam) * u * v + u * p * d0 * θ +
        p * D5 * ((1 - lam) + R) := by
      subst eR
      nlinarith only [G1, G2, G3, G3', G4, G5, G6, mul_nonneg hκ0 hp.le, mul_nonneg hκ0 hη.le, mul_nonneg hκ0 hu.le, hl1, hθ0, hθ1]

    have a1 : p * d0 * K = v * Q - p * d0 * θ * B0 := by
      rw [← hKd, hQe, eB0]; ring
    have a2 : D4 * ((1 - lam) * Q + (1 - lam) * u * K) ≤ d0 * ((1 - lam) * Q + (1 - lam) * u * K) :=
      mul_le_mul_of_nonneg_right hD4d hK2
    have a3 : u * p * d0 * θ * Q ≤ u * p * d0 * θ * ((1 - lam) * B0) :=
      mul_le_mul_of_nonneg_left q2 (by positivity)
    have a4 : 0 ≤ p * D5 * ((1 - lam) * v * K) := by positivity
    have key : Q * (p * (u + κ) - p * d0 * (1 - lam) - (1 - lam) * u * v + u * p * d0 * θ +
        p * D5 * ((1 - lam) + R)) ≤ p * (Q * (u + κ) - D4 * ((1 - lam) * Q + (1 - lam) * u * K) +
        D5 * (Q * ((1 - lam) + R) + (1 - lam) * v * K)) := by
      have a1' := congrArg (fun z => (1 - lam) * u * z) a1
      have := mul_le_mul_of_nonneg_left a2 hp.le
      linarith only [a1', a3, a4, this]
    have := mul_pos hQpos hE
    by_contra hneg; push Not at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hp.le hneg
    linarith

end Scalars
end Minimality.A114a
