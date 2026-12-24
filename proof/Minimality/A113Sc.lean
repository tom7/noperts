module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

set_option autoImplicit false

namespace Minimality.A113b

/-- (20), multiplied out: `δ h (p θ) <= (λ - m)(v0 - λ)(θ - λ)` with `δ = m - d σ`. -/
private theorem est20 {p m h θ lam d R Q v0 : ℝ} (hp : 0 < p) (hm : 0 < m) (hθ0 : 0 < θ)
    (hlt : lam < θ) (hd : 0 < d) (hh : 0 < h)
    (h6 : m * θ ≤ h * (1 - θ))
    (cap : h * R ≤ Q + p * d * θ ^ 2) (hRp : p * θ ≤ R) (hQ : Q ≤ lam * (θ - lam))
    (hm4 : m * v0 ≤ lam * (v0 - lam)) :
    (m - d * (1 - θ)) * h * (p * θ) ≤ (lam - m) * (v0 - lam) * (θ - lam) := by
  have hδh : (m - d * (1 - θ)) * h ≤ m * (h - d * θ) := by linarith only [mul_le_mul_of_nonneg_left h6 hd.le]
  have hε : p * θ * (h - d * θ) ≤ lam * (θ - lam) := by
    linarith only [mul_le_mul_of_nonneg_left hRp hh.le, cap, hQ]
  have s1 : (m - d * (1 - θ)) * h * (p * θ) ≤ m * (p * θ * (h - d * θ)) := by
    have := mul_le_mul_of_nonneg_right hδh (mul_pos hp hθ0).le
    linarith only [this]
  have s2 : m * (p * θ * (h - d * θ)) ≤ m * (lam * (θ - lam)) := mul_le_mul_of_nonneg_left hε hm.le
  have s3 : m * lam ≤ (lam - m) * (v0 - lam) := by linarith only [hm4]
  have s4 : m * lam * (θ - lam) ≤ (lam - m) * (v0 - lam) * (θ - lam) :=
    mul_le_mul_of_nonneg_right s3 (by linarith)
  linarith only [s1, s2, s4]

/-- (21), multiplied out -/
private theorem est21 {p θ lam d h : ℝ} (hp : 0 < p) (hl0 : 0 < lam) (hlt : lam < θ) (hθ1 : θ < 1) (hd : 0 < d)
    (hlh : lam < h) (hθd : θ * d ≤ h) (hph : 1 ≤ p + h) :
    (θ - lam) * (lam * (p + d) + d * h) ≤ θ * h * (p + d) := by
  have hθ0 : 0 < θ := by linarith
  have hh : 0 < h := by linarith
  rcases le_or_gt θ h with hθh | hθh
  · -- h >= θ
    have a1 : lam * θ ≤ lam * h := by exact mul_le_mul_of_nonneg_left hθh hl0.le
    have : (θ - lam) * (lam * (p + d) + d * h) ≤ θ * h * (p + d) := by
      linarith only [mul_nonneg (mul_nonneg hθ0.le hp.le) (sub_nonneg.2 hlh.le), mul_nonneg (sq_nonneg lam) (add_pos hp hd).le,
        mul_nonneg (mul_pos hl0 hd).le (sub_nonneg.2 hθh)]
    exact this
  · -- h < θ
    have b1 : d * (p * θ) ≤ h * p := by linarith only [mul_le_mul_of_nonneg_right hθd hp.le]
    have b2 : θ ≤ p * θ + h := by linarith only [mul_le_mul_of_nonneg_left hph hθ0.le, mul_le_mul_of_nonneg_right hθ1.le hh.le]
    linarith only [mul_le_mul_of_nonneg_left b2 (mul_pos hl0 hd).le, mul_le_mul_of_nonneg_left b1 hl0.le,
      mul_nonneg (mul_nonneg hp.le (sub_nonneg.2 hlh.le)) (sub_nonneg.2 hlt.le), mul_nonneg (sq_nonneg lam) hd.le]

/-- (22): `δ (λ (p+d) + d h) < (λ - m) (R + dθ) (p + d)` -/
theorem est22 {p m h θ lam d R Q v0 : ℝ} (hp : 0 < p) (hm : 0 < m) (hml : m < lam) (hl0 : 0 < lam)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hlt : lam < θ) (hd : 0 < d) (hh : 0 < h) (hlh : lam < h) (hph : 1 ≤ p + h)
    (h6 : m * θ ≤ h * (1 - θ)) (c1 : (1 - θ) * d ≤ m) (hθd : θ * d ≤ h)
    (cap : h * R ≤ Q + p * d * θ ^ 2) (hRp : p * θ ≤ R) (hQ : Q ≤ lam * (θ - lam))
    (hm4 : m * v0 ≤ lam * (v0 - lam)) (h7 : v0 - lam < p * (R + d * θ)) :
    (m - d * (1 - θ)) * (lam * (p + d) + d * h) < (lam - m) * (R + d * θ) * (p + d) := by
  have e20 := est20 hp hm hθ0 hlt hd hh h6 cap hRp hQ hm4
  have e21 := est21 hp hl0 hlt hθ1 hd hlh hθd hph
  have hδ : 0 ≤ m - d * (1 - θ) := by linarith
  have hlm : 0 < lam - m := by linarith
  set δ := m - d * (1 - θ) with hδdef
  set Kk := lam * (p + d) + d * h with hK
  have hKp : 0 < Kk := by positivity
  have i1 : δ * h * (p * θ) * Kk ≤ (lam - m) * (v0 - lam) * (θ - lam) * Kk :=
    mul_le_mul_of_nonneg_right e20 hKp.le
  have i2 : (lam - m) * (v0 - lam) * ((θ - lam) * Kk) ≤ (lam - m) * (v0 - lam) * (θ * h * (p + d)) := by
    have hv : 0 ≤ (lam - m) * (v0 - lam) := by
      have : 0 ≤ v0 - lam := by nlinarith only [hm4, hm, hl0, hml]
      exact mul_nonneg hlm.le this
    exact mul_le_mul_of_nonneg_left e21 hv
  have i3 : (θ * h) * (δ * p * Kk) ≤ (θ * h) * ((lam - m) * (v0 - lam) * (p + d)) := by linarith only [i1, i2]
  have i4 : δ * p * Kk ≤ (lam - m) * (v0 - lam) * (p + d) := le_of_mul_le_mul_left i3 (mul_pos hθ0 hh)
  have i5 : (lam - m) * (v0 - lam) * (p + d) < (lam - m) * (p * (R + d * θ)) * (p + d) := by
    have := mul_lt_mul_of_pos_left h7 hlm
    exact mul_lt_mul_of_pos_right this (by linarith)
  have i6 : p * (δ * Kk) < p * ((lam - m) * (R + d * θ) * (p + d)) := by linarith only [i4, i5]
  exact lt_of_mul_lt_mul_left i6 hp.le

/-- (24): `(p + d) w + p R - d h > 0` from the (23) relation, (14) and (22) -/
theorem est24 {p m h θ lam d R D l w : ℝ} (hp : 0 < p) (hd : 0 < d) (hR : 0 < R) (hl : p * l = lam - m)
    (hml : m < lam) (hδ : 0 ≤ m - d * (1 - θ))
    (h23 : (l * (p + d) + (m - d * (1 - θ))) * w = d * (-D + l * (p * θ + h)))
    (h14 : d * D ≤ lam * (m - d * (1 - θ)))
    (h22 : (m - d * (1 - θ)) * (lam * (p + d) + d * h) < (lam - m) * (R + d * θ) * (p + d)) :
    0 < (p + d) * w + p * R - d * h := by
  have hlp : 0 < l := by
    have : 0 < p * l := by rw [hl]; linarith
    exact (mul_pos_iff_of_pos_left hp).1 this
  set δ := m - d * (1 - θ) with hδdef
  have hN : 0 < l * (p + d) + δ := by exact add_pos_of_pos_of_nonneg (mul_pos hlp (add_pos hp hd)) hδ
  have key : (l * (p + d) + δ) * ((p + d) * w + p * R - d * h) =
      (p + d) * (d * (-D + l * (p * θ + h))) + (l * (p + d) + δ) * (p * R - d * h) := by
    linear_combination (p + d) * h23
  have lb : (lam - m) * (p + d) * (d * θ + R) - δ * ((p + d) * lam + d * h) + δ * p * R ≤
      (l * (p + d) + δ) * ((p + d) * w + p * R - d * h) := by
    rw [key]
    have e : (p + d) * (d * (-D + l * (p * θ + h))) + (l * (p + d) + δ) * (p * R - d * h) -
        ((lam - m) * (p + d) * (d * θ + R) - δ * ((p + d) * lam + d * h) + δ * p * R) =
        (p + d) * (lam * δ - d * D) + ((p + d) * (d * θ + R)) * (p * l - (lam - m)) := by ring
    have h0 : 0 ≤ (p + d) * (lam * δ - d * D) := mul_nonneg (add_pos hp hd).le (by linarith)
    rw [hl, sub_self, mul_zero, add_zero] at e
    linarith
  have pos : 0 < (lam - m) * (p + d) * (d * θ + R) - δ * ((p + d) * lam + d * h) + δ * p * R := by
    linarith only [h22, mul_nonneg hδ (mul_pos hp hR).le]
  have := lt_of_lt_of_le pos lb
  exact (mul_pos_iff_of_pos_left hN).1 this

end Minimality.A113b
