module

public import Minimality.Type29.ThetaTails

/-!
# Type 29: the high-theta tail (A203 section 1b, 1d)
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.H29.ThetaTails

noncomputable section

/-- A203 1b: the two moving bounds (6), (7) in cleared form, for any `sg` with
`(1+(2z-1)θζ)² ≤ 4 sg`. -/
theorem moving {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r) (sg : ℝ)
    (hsg : (1 + (2*z-1)*θ*ζ)^2 ≤ 4*sg) :
    (y - θ*(1-z))*(1+k*θ*z+z) ≤ sg * (k*(1-θ+θ*z)) ∧
    θ*(1+k*θ*z+z)*(y - θ*(1-z)) ≤ sg * y := by
  obtain ⟨hh, hhk, hk1, hθ0, hθ1, hz0, hz1, hT, hDv, hdy, hy1, hζ1, hζθ, hr0, hry, hrz, c0, c1,
    c1b, c2a, c2, c3a, c3b, c3c, cv, c4, c5⟩ := I
  have hk0 : 0 < k := hh.trans hhk
  have hU0 : 0 < 1 - θ := by linarith
  have hP0 : 0 < 1-θ+θ*z := by linarith [mul_pos hθ0 hz0]
  have hD0 : 0 < k*(1-θ+θ*z) := mul_pos hk0 hP0
  have hl0 : 0 < k*θ*z := by positivity
  have hS0 : 0 < 1 + k*θ*z := by linarith
  have hv0 : 0 < v := lt_of_lt_of_le hD0 hDv
  have hy0 : 0 < y := lt_trans (mul_pos hk0 hU0) hdy
  have hS2 : 0 < (1+k*θ*z)^2 := by positivity
  have hTS : T * (1+k*θ*z)^2 ≤ z := (le_div_iff₀ hS2).1 c3a
  have hsg0 : 0 ≤ sg := by linarith [sq_nonneg (1 + (2*z-1)*θ*ζ)]
  have h1 : v ≤ k*θ*z + r + (1-r)*(T*v) := by
    have : (0:ℝ) ≤ r*(ζ-1)*(T*v) :=
      mul_nonneg (mul_nonneg hr0.le (by linarith)) (mul_pos hT hv0).le
    have cv' : v ≤ k*θ*z + r + (1 - r*ζ)*(T*v) := cv
    linarith only [this, cv']
  have h3 : v*(1+k*θ*z)^2 ≤ (k*θ*z+r)*(1+k*θ*z)^2 + (1-r)*z*v := by
    have e1 := mul_le_mul_of_nonneg_right h1 hS2.le
    have e2 : (1-r)*v*(T*(1+k*θ*z)^2) ≤ (1-r)*v*z :=
      mul_le_mul_of_nonneg_left hTS (mul_nonneg (by linarith) hv0.le)
    linarith [e1, e2]
  have hv2 : v*(1+k*θ*z+z) ≤ (1+k*θ*z)^2 := by
    have hA : 0 < (1+k*θ*z)^2 - (1-r)*z := by
      linarith [mul_pos hr0 hz0, hl0, sq_nonneg (k*θ*z)]
    have e3 : (k*θ*z+r)*(1+k*θ*z+z) ≤ (1+k*θ*z)^2 - (1-r)*z := by
      linarith [mul_nonneg hS0.le (show (0:ℝ) ≤ 1-z-r by linarith)]
    have e3' : v*((1+k*θ*z)^2 - (1-r)*z) ≤ (k*θ*z+r)*(1+k*θ*z)^2 := by linarith [h3]
    have e4 : v*(1+k*θ*z+z)*((1+k*θ*z)^2 - (1-r)*z) ≤
        (1+k*θ*z)^2*((1+k*θ*z)^2 - (1-r)*z) := by
      linarith [mul_le_mul_of_nonneg_right e3' (show (0:ℝ) ≤ 1+k*θ*z+z by linarith),
        mul_le_mul_of_nonneg_left e3 hS2.le]
    exact le_of_mul_le_mul_right e4 hA
  have hp : T*v*(1+k*θ*z+z) ≤ z := by
    have := mul_le_mul_of_nonneg_left hv2 hT.le
    linarith [this, hTS]
  have c5a : (y - θ*(1-z))*(4*θ*z) ≤ T*v*y*(1+(2*z-1)*θ*ζ)^2 :=
    (le_div_iff₀ (by positivity)).1 c5
  have hTvy : 0 ≤ T*v*y := by positivity
  have c5b : θ*z*(y-θ*(1-z)) ≤ T*v*y*sg := by
    linarith [mul_le_mul_of_nonneg_left hsg hTvy]
  have hS1 : 0 ≤ 1+k*θ*z+z := by linarith
  have e5 : (θ*z*(y-θ*(1-z)))*(1+k*θ*z+z) ≤ (T*v*y*sg)*(1+k*θ*z+z) :=
    mul_le_mul_of_nonneg_right c5b hS1
  constructor
  · have g1 : T*(k*(1+k*θ*z)^2*y) ≤ k*θ*z*(k*(1-θ+θ*z)) :=
      (le_div_iff₀ (by positivity)).1 c3b
    have g3 : (T*v*y*k*(1+k*θ*z+z))*(1+k*θ*z)^2 ≤
        (k*θ*z*(k*(1-θ+θ*z)))*(1+k*θ*z)^2 := by
      linarith [mul_le_mul_of_nonneg_right g1 (show 0 ≤ v*(1+k*θ*z+z) from
          (mul_pos hv0 (by linarith)).le),
        mul_le_mul_of_nonneg_left hv2 (mul_pos hl0 hD0).le]
    have g4 := le_of_mul_le_mul_right g3 hS2
    have g5 : T*v*y*(1+k*θ*z+z) ≤ θ*z*(k*(1-θ+θ*z)) := by
      have : k*(T*v*y*(1+k*θ*z+z)) ≤ k*(θ*z*(k*(1-θ+θ*z))) := by linarith [g4]
      exact le_of_mul_le_mul_left this hk0
    have e6 : (θ*z*(y-θ*(1-z)))*(1+k*θ*z+z) ≤ sg*(θ*z*(k*(1-θ+θ*z))) := by
      linarith [mul_le_mul_of_nonneg_left g5 hsg0]
    have e7 : (θ*z)*((y-θ*(1-z))*(1+k*θ*z+z)) ≤ (θ*z)*(sg*(k*(1-θ+θ*z))) := by
      linarith [e5, e6]
    exact le_of_mul_le_mul_left e7 (mul_pos hθ0 hz0)
  · have e6 : (T*v*y*sg)*(1+k*θ*z+z) ≤ z*y*sg := by
      linarith [mul_le_mul_of_nonneg_left hp (mul_nonneg hy0.le hsg0)]
    have e7 : (θ*(1+k*θ*z+z)*(y-θ*(1-z)))*z ≤ (sg*y)*z := by linarith [e5, e6]
    exact le_of_mul_le_mul_right e7 hz0

/-- A203 (8) and (9), cleared: `(1-k)·E < k z (1-θ)(1+θz)` with
`E = U(1-z)+θz+kθzP`. -/
private theorem wall9 {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r) :
    (1-k)*((1-θ)*(1-z)+θ*z+k*θ*z*(1-θ+θ*z)) < k*z*(1-θ)*(1+θ*z) := by
  obtain ⟨hh, hhk, hk1, hθ0, hθ1, hz0, hz1, hT, hDv, hdy, hy1, hζ1, hζθ, hr0, hry, hrz, c0, c1,
    c1b, c2a, c2, c3a, c3b, c3c, cv, c4, c5⟩ := I
  clear c3a c3b cv c4 c5 hDv hdy hy1 hrz hry hr0 hζθ
  have hk0 : 0 < k := hh.trans hhk
  have hn0 : 0 < 1 - k := by linarith
  have hU0 : 0 < 1 - θ := by linarith
  have hd1 : 0 < 1 - k*(1-θ) := by linarith [mul_pos hk0 hθ0]
  have hP0 : 0 < 1-θ+θ*z := by linarith [mul_pos hθ0 hz0]
  have hD0 : 0 < k*(1-θ+θ*z) := mul_pos hk0 hP0
  have hl0 : 0 < k*θ*z := by positivity
  have hS0 : 0 < 1 + k*θ*z := by linarith
  have hm0 : 0 < k*θ := mul_pos hk0 hθ0
  have hζ0 : 0 < ζ := by linarith
  have hS2 : 0 < (1+k*θ*z)^2 := by positivity
  have hkl : 0 ≤ k + k*θ*z := by linarith
  have hΛ0 : 0 < k*θ*ζ + (1-k) := by linarith [mul_pos hm0 hζ0]
  have hLζ : 0 < 1 + k*θ*z*ζ := by positivity
  have c0' : 0 < k*θ*(1+k*θ*z) - (1-k*(1-θ))*(h+k*θ*z) := c0
  have hX : θ ≤ A0 k θ y * (v / (k*(1-θ+θ*z))) := by
    rw [← mul_div_assoc, le_div_iff₀ hD0]; exact c1b
  have c1' : (k + k*θ*z) * A0 k θ y * (v / (k*(1-θ+θ*z))) * (k*θ*ζ + (1-k)) <
      (h + k*θ*z) * (1 - k*(1-θ)) := (div_lt_iff₀ hd1).1 c1
  have hH : (k + k*θ*z)*θ*(k*θ*ζ + (1-k)) < (h + k*θ*z)*(1-k*(1-θ)) := by
    linarith [mul_nonneg (mul_nonneg hkl hΛ0.le) (sub_nonneg.2 hX)]
  have hG : k*θ*(1+k*θ*z) - (1-k*(1-θ))*(h+k*θ*z) <
      k*θ*(k*(1-θ)*(1+θ*z) - (1-k)*θ*z) := by
    linarith [mul_nonneg (mul_nonneg (mul_nonneg hkl hθ0.le) hm0.le) (sub_nonneg.2 hζ1)]
  have c3c' : T * ((1+k*θ*z)*(1+k*θ*z*ζ)*(k*θ*ζ+(1-k))) ≤ z*(1-k*(1-θ)) :=
    (le_div_iff₀ (mul_pos (mul_pos hS0 hLζ) hΛ0)).1 c3c
  have X0 : T*((1+k*θ*z)^2*(k*θ*ζ+(1-k))) ≤ z*(1-k*(1-θ)) := by
    linarith [mul_nonneg hT.le (mul_nonneg (mul_nonneg hS0.le
      (mul_nonneg hl0.le (sub_nonneg.2 hζ1))) hΛ0.le), c3c']
  obtain ⟨Gv, hGv⟩ : ∃ g : ℝ, g = k*θ*(1+k*θ*z) - (1-k*(1-θ))*(h+k*θ*z) := ⟨_, rfl⟩
  obtain ⟨Wv, hWv⟩ : ∃ w : ℝ, w = K k θ z h y / v := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ b : ℝ, b = k*(1-θ)*(1+θ*z) - (1-k)*θ*z := ⟨_, rfl⟩
  have c0'' : 0 < Gv := by rw [hGv]; exact c0
  have hGlt : Gv < k*θ*B := by rw [hGv, hB]; exact hG
  have c2' : (1-k)/T ≤ Gv*(Wv-ζ) + (1-k)*((1+k*θ*z)+(h+k*θ*z)*(ζ-1)) := by
    rw [hGv, hWv]; exact c2
  have hθD : 0 < θ*(k*(1-θ+θ*z)) := mul_pos hθ0 hD0
  have c2a' : Wv*(θ*(k*(1-θ+θ*z))) ≤ 1+k*θ*z := by
    rw [hWv]; exact (le_div_iff₀ hθD).1 c2a
  have hn_le : (1-k) ≤ (Gv*(Wv-ζ) + (1-k)*((1+k*θ*z)+(h+k*θ*z)*(ζ-1))) * T :=
    (div_le_iff₀ hT).1 c2'
  have hR : 0 < Gv*(Wv-ζ) + (1-k)*((1+k*θ*z)+(h+k*θ*z)*(ζ-1)) :=
    lt_of_lt_of_le (div_pos hn0 hT) c2'
  obtain ⟨R, hRd⟩ : ∃ R : ℝ, R = Gv*(Wv-ζ) + (1-k)*((1+k*θ*z)+(h+k*θ*z)*(ζ-1)) := ⟨_, rfl⟩
  rw [← hRd] at hn_le hR
  have X1 : (1-k)*((1+k*θ*z)^2*(k*θ*ζ+(1-k))) ≤ z*(1-k*(1-θ))*R := by
    have a1 := mul_le_mul_of_nonneg_right hn_le (mul_pos hS2 hΛ0).le
    have a2 := mul_le_mul_of_nonneg_left X0 hR.le
    linarith [a1, a2]
  have hQ : 0 ≤ (1-k)*(1+k*θ*z)^2*(k*θ) -
      z*(1-k*(1-θ))*((1-k)*(h+k*θ*z) - Gv) := by
    rw [hGv]
    linarith [mul_nonneg (mul_nonneg (mul_nonneg hn0.le hm0.le) hS0.le)
        (show 0 ≤ 1+k*θ*z - z by linarith),
      mul_nonneg (mul_nonneg hz0.le c0'.le) (show 0 ≤ (1-k) + (1-k*(1-θ)) by linarith)]
  have X2 : (1-k)*(1+k*θ*z)*((1+k*θ*z)-z) ≤ z*Gv*(Wv-1) := by
    have hη := mul_nonneg (show 0 ≤ ζ - 1 by linarith) hQ
    have hfin : (1-k*(1-θ))*((1-k)*(1+k*θ*z)*((1+k*θ*z)-z) - z*Gv*(Wv-1)) ≤ 0 := by
      rw [hRd] at X1
      linarith [X1, hη]
    by_contra hc; push Not at hc
    linarith [mul_pos hd1 (sub_pos.2 hc)]
  have X3 : (1-k)*(1+k*θ*z)*((1+k*θ*z)-z)*(θ*(k*(1-θ+θ*z))) ≤
      z*Gv*((1+k*θ*z) - θ*(k*(1-θ+θ*z))) := by
    have a1 := mul_le_mul_of_nonneg_right X2 hθD.le
    have a2 := mul_le_mul_of_nonneg_left c2a' (mul_nonneg hz0.le c0''.le)
    linarith [a1, a2]
  have hSz : 0 < 1+k*θ*z - z := by linarith
  have hLpos : 0 < (1-k)*(1+k*θ*z)*((1+k*θ*z)-z)*(θ*(k*(1-θ+θ*z))) :=
    mul_pos (mul_pos (mul_pos hn0 hS0) hSz) hθD
  have hSθ : 0 < (1+k*θ*z) - θ*(k*(1-θ+θ*z)) := by
    by_contra hc; push Not at hc
    linarith [mul_nonneg (mul_nonneg hz0.le c0''.le) (neg_nonneg.2 hc)]
  have X5 : (1-k)*(1+k*θ*z)*((1+k*θ*z)-z)*(θ*(k*(1-θ+θ*z))) <
      z*(k*θ*B)*((1+k*θ*z) - θ*(k*(1-θ+θ*z))) := by
    linarith [mul_pos (mul_pos hz0 (sub_pos.2 hGlt)) hSθ, X3]
  have X6 : (1-k)*(1+k*θ*z)*((1+k*θ*z)-z)*(1-θ+θ*z) <
      z*B*((1+k*θ*z) - k*θ*(1-θ+θ*z)) := by
    have : ((1-k)*(1+k*θ*z)*((1+k*θ*z)-z)*(1-θ+θ*z))*(k*θ) <
        (z*B*((1+k*θ*z) - k*θ*(1-θ+θ*z)))*(k*θ) := by linarith [X5]
    exact lt_of_mul_lt_mul_right this hm0.le
  have hSθ' : 0 < (1+k*θ*z) - k*θ*(1-θ+θ*z) := by linarith [hSθ]
  have hLpos2 : 0 < (1-k)*(1+k*θ*z)*((1+k*θ*z)-z)*(1-θ+θ*z) :=
    mul_pos (mul_pos (mul_pos hn0 hS0) hSz) hP0
  have hB0 : 0 < B := by
    by_contra hc; push Not at hc
    linarith [mul_nonneg (mul_nonneg hz0.le (neg_nonneg.2 hc)) hSθ'.le]
  have X7 : (1-k)*(1+k*θ*z)*((1+k*θ*z)-z)*(1-θ+θ*z) < z*B*(1+k*θ*z) := by
    linarith [mul_nonneg (mul_nonneg hz0.le hB0.le) (mul_pos hm0 hP0).le]
  have X8 : (1-k)*((1+k*θ*z)-z)*(1-θ+θ*z) < z*B := by
    have : ((1-k)*((1+k*θ*z)-z)*(1-θ+θ*z))*(1+k*θ*z) < (z*B)*(1+k*θ*z) := by linarith [X7]
    exact lt_of_mul_lt_mul_right this hS0.le
  rw [hB] at X8
  linarith [X8]

/-- `n < z` (A203 1b), from `wall9`. -/
theorem n_lt_z {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r) : 1 - k < z := by
  have h9 := wall9 I
  have hk0 : 0 < k := I.hh.trans I.hhk
  have hθ0 := I.hθ0
  have hθ1 := I.hθ1
  have hz0 := I.hz0
  have hz1 := I.hz1
  have hk1 := I.hk1
  have hU0 : 0 < 1 - θ := by linarith
  have hP0 : 0 < 1-θ+θ*z := add_pos hU0 (mul_pos hθ0 hz0)
  have hUθ : 0 < (1-θ)*(1+θ*z) := mul_pos hU0 (add_pos zero_lt_one (mul_pos hθ0 hz0))
  have e1 : (1-θ)*(1-z)*(1+θ*z) ≤ (1-θ)*(1-z)+θ*z+k*θ*z*(1-θ+θ*z) := by
    linarith only [mul_nonneg (mul_nonneg hθ0.le hz0.le) (mul_nonneg hU0.le (show 0 ≤ 1 - z by linarith)),
      mul_nonneg hz0.le (mul_nonneg (mul_nonneg hk0.le hθ0.le) hP0.le),
      mul_nonneg (mul_nonneg hθ0.le hz0.le) (show 0 ≤ 1 - (1-θ)*(1-z) by nlinarith), hz0, hk0,
      hθ0, hP0, hz1]
  have hn0 : 0 < 1 - k := by linarith
  by_contra hc; push Not at hc
  have a := mul_le_mul_of_nonneg_left e1 hn0.le
  have b : (1-k)*(1-z) < k*z := by
    by_contra hb; push Not at hb
    linarith only [mul_nonneg hUθ.le (sub_nonneg.2 hb), h9, a, hUθ, hb]
  linarith only [hc, b]

/-- A203 (11): `t1/z < 1/(1+z/2)` in the form `(1-k)(1+z/2) < kz`. -/
private theorem tail11 {k θ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ : 13/20 ≤ θ) (hθ1 : θ < 1)
    (hz0 : 0 < z) (hz1 : z < 1)
    (h9 : (1-k)*((1-θ)*(1-z)+θ*z+k*θ*z*(1-θ+θ*z)) < k*z*(1-θ)*(1+θ*z)) :
    (1-k)*(1+z/2) < k*z := by
  have hn0 : 0 < 1-k := by linarith
  have hU0 : 0 < 1-θ := by linarith
  have hθ0 : 0 < θ := by linarith
  have hP0 : 0 < 1-θ+θ*z := add_pos hU0 (mul_pos hθ0 hz0)
  have hq1 : 0 ≤ θ^2+θ-1 := by nlinarith only [hθ, hk0, hθ1, hk1]
  have hUθ : 0 < (1-θ)*(1+θ*z) := mul_pos hU0 (add_pos zero_lt_one (mul_pos hθ0 hz0))
  have e1 : (1-θ)*(1+θ*z) ≤ (1-θ)*(1-z)+θ*z+k*θ*z*(1-θ+θ*z) := by
    linarith only [mul_nonneg hz0.le hq1,
      mul_nonneg hz0.le (mul_nonneg (mul_nonneg hk0.le hθ0.le) hP0.le)]
  have e2 : 1-k < k*z := by
    by_contra hc; push Not at hc
    linarith only [mul_le_mul_of_nonneg_left e1 hn0.le,
      mul_nonneg hUθ.le (show (0:ℝ) ≤ (1-k) - k*z by linarith), h9, e1, hn0, hUθ, hc]
  have e3 : (1-θ) ≤ k*(1-θ+θ*z) := by
    have : 0 < k + k*z - 1 := by linarith
    nlinarith only [mul_pos hU0 this,
      mul_nonneg hk0.le (mul_nonneg hz0.le (show 0 ≤ θ-(1-θ) by linarith)), hU0, this, hk0, hz0, hθ,
      hθ1]
  have e4 : (1+θ*z)*(1+z/2)*(1-θ) ≤ (1-θ)*(1-z)+θ*z+k*θ*z*(1-θ+θ*z) := by
    have a : θ*z*(1-θ) ≤ k*θ*z*(1-θ+θ*z) := by
      linarith only [mul_nonneg (mul_nonneg hθ0.le hz0.le) (sub_nonneg.2 e3)]
    have b : 0 ≤ θ - 3/2*(1-θ) - 1/2*(1-θ)*θ*z := by
      nlinarith only [mul_nonneg (mul_nonneg hU0.le hθ0.le) (sub_nonneg.2 hz1.le),
        mul_nonneg (sub_nonneg.2 hθ) (sub_nonneg.2 hθ), hθ, hθ1, hU0, hθ0, hz1]
    linarith only [a, mul_nonneg hz0.le b]
  by_contra hc; push Not at hc
  linarith only [h9, mul_le_mul_of_nonneg_left e4 hn0.le, mul_nonneg hUθ.le (sub_nonneg.2 hc)]

/-- A203 (12), cleared (multiplied by `θ`), with `t = t1 k`. -/
theorem far {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r) :
    θ*(θ - (1-k)*z) ≤ (θ + t1 k*(1-θ) - (1-k)*z*θ)*y := by
  have hθ0 := I.hθ0
  have c4 : θ - y ≤ t1 k * ((1-θ)/θ) * y + (1-k)*z*(1-y) := I.c4
  have e := mul_le_mul_of_nonneg_left c4 hθ0.le
  have hne := hθ0.ne'
  have : θ*(t1 k*((1-θ)/θ)*y) = t1 k*(1-θ)*y := by field_simp
  linarith only [e, this]

/-- case `1/10 ≤ z ≤ 1/2`: numerics after (6). -/
private theorem caseA {θ z n t y : ℝ} (hθ : 13/20 ≤ θ) (hθ1 : θ < 1) (hz : 0 < z) (hz2 : z ≤ 1/2)
    (hn0 : 0 < n) (ht0 : 0 < t) (hn : n*(1+3/2*z) < z) (ht : t*(1+z/2) < z)
    (hfar : θ*(θ - n*z) ≤ (θ + t*(1-θ) - n*z*θ)*y)
    (hy : y ≤ θ*(1-z) + 37/100*(72/125)*z) : False := by
  have hθ0 : 0 < θ := by linarith
  have ht4 : t ≤ 2/5 := by nlinarith only [mul_pos ht0 hz, hz2, hθ, ht, hθ1, hz]
  have hnz : n < z := by nlinarith only [mul_pos hn0 hz, hn, hn0, hz]
  have hn1 : n*z < 1/4 := by nlinarith only [mul_lt_mul_of_pos_right hnz hz, hz2, hnz, hz]
  have hC0 : 0 ≤ θ + t*(1-θ) - n*z*θ := by
    nlinarith only [mul_nonneg ht0.le (show 0 ≤ 1-θ by linarith),
      mul_nonneg hθ0.le (show 0 ≤ 1 - n*z by linarith), ht0, hθ1, hθ0, hz2, hn0, hn, hnz]
  have hC1 : θ + t*(1-θ) - n*z*θ ≤ 152/125*θ := by
    nlinarith only [mul_le_mul_of_nonneg_right ht4 (show 0 ≤ 1-θ by linarith),
      mul_nonneg (mul_nonneg hn0.le hz.le) hθ0.le, hθ, hz2, hn0, hnz, ht4, hθ1, hz, hθ0]
  have e1 : θ*(θ - n*z) ≤ (θ + t*(1-θ) - n*z*θ)*(θ*(1-z) + 37/100*(72/125)*z) :=
    hfar.trans (mul_le_mul_of_nonneg_left hy hC0)
  have e2 : θ*(θ - n*z) ≤
      θ*((θ + t*(1-θ) - n*z*θ)*(1-z) + 152/125*(37/100*(72/125))*z) := by
    linarith only [e1, mul_le_mul_of_nonneg_right hC1 (show 0 ≤ 37/100*(72/125)*z by positivity)]
  have e3 := le_of_mul_le_mul_left e2 hθ0
  have hZ1 : 0 < 1+z/2 := by linarith
  have hZ2 : 0 < 1+3/2*z := by linarith
  have nu1 : (z*(7/20+13/20*z)*n + 7/20*(1-z)*t)*((1+z/2)*(1+3/2*z)) ≤
      7/20*z*((1+z/2)*(1+3/2*z)) := by
    have h1z : 0 ≤ 1 - z := by linarith
    have a1 := mul_le_mul_of_nonneg_left hn.le
      (show 0 ≤ z*(7/20+13/20*z)*(1+z/2) by positivity)
    have a2 := mul_le_mul_of_nonneg_left ht.le
      (show 0 ≤ 7/20*(1-z)*(1+3/2*z) by positivity)
    have hp : 0 ≤ z^2*(7/40 - 3/80*z - 13/40*z^2) := by
      apply mul_nonneg (sq_nonneg z); nlinarith only [hz2, hθ, hθ1, hz]
    linarith only [a1, a2, hp]
  have nu2 := le_of_mul_le_mul_right nu1 (mul_pos hZ1 hZ2)
  have e5 : z*n*(1-θ+θ*z) ≤ z*n*(7/20+13/20*z) := by
    nlinarith only [mul_nonneg (mul_nonneg hz.le hn0.le)
      (mul_nonneg (sub_nonneg.2 hθ) (show 0 ≤ 1-z by linarith)),
      hz, hn0, hθ, hz2, hnz]
  have e6 : t*(1-θ)*(1-z) ≤ 7/20*t*(1-z) := by
    nlinarith only [mul_nonneg (mul_nonneg ht0.le (show 0 ≤ 1-z by linarith)) (sub_nonneg.2 hθ),
      ht0, hz2, hn0, hnz, hθ]
  have e7 : z*θ ≤ z*(61/100) := by linarith only [e3, e5, e6, nu2, hz]
  have := le_of_mul_le_mul_left e7 hz
  linarith

set_option maxHeartbeats 650000 in
/-- case `1/2 ≤ z < 1`: numerics after (7), (14). `s = S + z`. -/
private theorem caseB {θ z n q y s : ℝ} (hθ : 13/20 ≤ θ) (hθ1 : θ < 1) (hz : 1/2 ≤ z) (hz1 : z < 1)
    (hn0 : 0 < n) (hq0 : 0 ≤ q) (hn : n*(1+3/2*z) < z) (hq : q*(1+z/2) < 1)
    (hfar : θ*(θ - n*z) ≤ (θ + q*z*(1-θ) - n*z*θ)*y)
    (hs : 1 + 27/20*z ≤ s) (hm7 : θ*s*(y - θ*(1-z)) ≤ z^2*y) : False := by
  have hθ0 : 0 < θ := by linarith
  have hz0 : 0 < z := by linarith
  have hn4 : n ≤ 2/5 := by nlinarith only [hz1, hθ, hn, hθ1, hz]
  have hq1 : q ≤ 1 := by nlinarith only [mul_nonneg hq0 hz0.le, hq, hq0, hz0]
  have hs0 : 0 < s := by linarith
  have hΦ : 0 < θ*s - z^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hθ hs0.le, hz1, hs, hθ, hs0, hz]
  have hC0 : 0 ≤ θ + q*z*(1-θ) - n*z*θ := by
    nlinarith only [mul_nonneg (mul_nonneg hq0 hz0.le) (show 0 ≤ 1-θ by linarith),
      mul_nonneg hθ0.le (show 0 ≤ 1 - n*z by nlinarith), hq0, hz0, hθ1, hθ0, hθ, hz1, hn0, hn]
  have m7' : y*(θ*s - z^2) ≤ θ^2*s*(1-z) := by linarith only [hm7]
  have f1 : θ*(θ - n*z)*(θ*s - z^2) ≤ (θ + q*z*(1-θ) - n*z*θ)*(θ^2*s*(1-z)) := by
    linarith only [mul_le_mul_of_nonneg_right hfar hΦ.le, mul_le_mul_of_nonneg_left m7' hC0]
  have f2 : (θ - n*z)*(θ*s - z^2) ≤ (θ + q*z*(1-θ) - n*z*θ)*(θ*s*(1-z)) := by
    have : θ*((θ - n*z)*(θ*s - z^2)) ≤ θ*((θ + q*z*(1-θ) - n*z*θ)*(θ*s*(1-z))) := by
      linarith only [f1]
    exact le_of_mul_le_mul_left this hθ0
  have f3 : θ*s*(θ - n*(1-θ+θ*z) - q*(1-θ)*(1-z)) ≤ z*(θ - n*z) := by
    have : z*(θ*s*(θ - n*(1-θ+θ*z) - q*(1-θ)*(1-z))) ≤ z*(z*(θ - n*z)) := by linarith only [f2]
    exact le_of_mul_le_mul_left this hz0
  have hRc : n*(7/20+13/20*z) + 7/20*(1-z)*q ≤ 23/40 := by
    nlinarith only [mul_nonneg hn0.le (show 0 ≤ 1 - (7/20+13/20*z) by linarith),
      mul_nonneg (show 0 ≤ 1-z by linarith) (show 0 ≤ 1-q by linarith), hθ, hθ1, hz1, hn0, hn, hq1]
  by_cases hY : θ ≤ n*(7/20+13/20*z) + 7/20*(1-z)*q
  · linarith
  push Not at hY
  have hXY : θ - n*(7/20+13/20*z) - 7/20*(1-z)*q ≤ θ - n*(1-θ+θ*z) - q*(1-θ)*(1-z) := by
    nlinarith only [mul_nonneg hn0.le (mul_nonneg (sub_nonneg.2 hθ) (show 0 ≤ 1-z by linarith)),
      mul_nonneg hq0 (mul_nonneg (sub_nonneg.2 hθ) (show 0 ≤ 1-z by linarith)), hn0, hθ, hz1, hq0]
  have hYp : 0 < θ - n*(7/20+13/20*z) - 7/20*(1-z)*q := by linarith
  have f4 : θ*((1+27/20*z)*(θ - n*(7/20+13/20*z) - 7/20*(1-z)*q)) ≤ z*(θ - n*z) := by
    have : (1+27/20*z)*(θ - n*(7/20+13/20*z) - 7/20*(1-z)*q) ≤
        s*(θ - n*(1-θ+θ*z) - q*(1-θ)*(1-z)) := by
      nlinarith only [mul_nonneg (sub_nonneg.2 hs)
          (show 0 ≤ θ - n*(1-θ+θ*z) - q*(1-θ)*(1-z) by linarith),
        mul_nonneg (show (0:ℝ) ≤ 1+27/20*z by linarith) (sub_nonneg.2 hXY), hs, hθ, hRc, hXY, hθ1,
        hz]
    linarith only [mul_le_mul_of_nonneg_left this hθ0.le, f3]
  have hin : 0 ≤ (1+27/20*z)*(θ + 13/20 - (n*(7/20+13/20*z) + 7/20*(1-z)*q)) - z := by
    nlinarith only [mul_nonneg (show (0:ℝ) ≤ 1+27/20*z by linarith)
      (show 0 ≤ θ + 13/20 - (n*(7/20+13/20*z) + 7/20*(1-z)*q) - 29/40 by linarith),
      hθ, hθ1, hz1, hz, hRc]
  have hf0 : 13/20*((1+27/20*z)*(13/20 - (n*(7/20+13/20*z) + 7/20*(1-z)*q)) - z) + n*z^2 ≤ 0 := by
    linarith only [mul_nonneg (sub_nonneg.2 hθ) hin, f4]
  have hf : (1+27/20*z)*(13/20 - (n*(7/20+13/20*z) + 7/20*(1-z)*q)) - z + 3/2*n*z^2 ≤ 0 := by
    linarith only [hf0, mul_nonneg hn0.le (sq_nonneg z)]
  have hc0 : 0 ≤ (1+27/20*z)*(7/20+13/20*z) - 3/2*z^2 := by nlinarith only [hθ, hθ1, hz, hz1]
  have hnZ : n*(1+3/2*z) ≤ z := hn.le
  have hqZ : q*(1+z/2) ≤ 1 := hq.le
  have a1 := mul_le_mul_of_nonneg_left hnZ
    (mul_nonneg hc0 (show (0:ℝ) ≤ 1+z/2 by linarith))
  have a2 := mul_le_mul_of_nonneg_left hqZ
    (show 0 ≤ (1+27/20*z)*(7/20)*(1-z)*(1+3/2*z) by
      have : 0 ≤ 1 - z := by linarith
      positivity)
  have hpoly : 0 < 3/10 + 9/50*z - 613/800*z^2 + 217/320*z^3 + 249/800*z^4 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1 - z by linarith) (show 0 ≤ 3/10 + 12/25*z by linarith),
      mul_nonneg (sq_nonneg z) (show 0 ≤ z - 1/2 by linarith), sq_nonneg z, pow_pos hz0 4, hθ, hθ1,
      hz, hz1, hz0]
  have hmul := mul_le_mul_of_nonneg_right hf
    (show 0 ≤ (1+z/2)*(1+3/2*z) by positivity)
  linarith only [a1, a2, hmul, hpoly]

set_option maxHeartbeats 450000 in
/-- A203 section 1d: the high-θ tail, `13/20 ≤ θ`, `1/10 ≤ z`, contradicts `TailInputs`. -/
theorem high_false {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r)
    (hθ : 13/20 ≤ θ) (hz : 1/10 ≤ z) : False := by
  have hk0 : 0 < k := I.hh.trans I.hhk
  have hk1 := I.hk1
  have hθ1 := I.hθ1
  have hz1 := I.hz1
  have hθ0 := I.hθ0
  have hz0 : 0 < z := I.hz0
  have hn0 : 0 < 1 - k := by linarith
  have h9 := wall9 I
  have h11 := tail11 hk0 hk1 hθ hθ1 hz0 hz1 h9
  have hnz : (1-k)*(1+3/2*z) < z := by linarith
  have hn4 : 1 - k ≤ 2/5 := by nlinarith only [hz1, h11, hz]
  have hk6 : 3/5 ≤ k := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = t1 k := ⟨_, rfl⟩
  have htk : t*k = 1-k := by rw [ht]; unfold t1 n; field_simp
  have ht0 : 0 < t := by
    by_contra hc; push Not at hc
    linarith only [mul_nonneg (neg_nonneg.2 hc) hk0.le, hk1, htk, hc, hk0]
  have htz : t*(1+z/2) < z := by
    by_contra hc; push Not at hc
    have e : t*k*(1+z/2) = (1-k)*(1+z/2) := by rw [htk]
    nlinarith only [mul_le_mul_of_nonneg_left hc hk0.le, e, h11, hc, hk0]
  have hfar := far I
  rw [← ht] at hfar
  have hζθ' : θ*ζ < 1 := by
    have := (lt_div_iff₀ hθ0).1 I.hζθ
    linarith
  have hζ1 := I.hζ1
  have hS0 : 0 < 1 + k*θ*z := by positivity
  rcases le_total z (1/2) with hzh | hzh
  · -- 1/10 ≤ z ≤ 1/2
    have hf0 : 0 ≤ 1 + (2*z-1)*θ*ζ := by
      linarith only [hz0, mul_nonneg (show 0 ≤ 1-2*z by linarith only [hzh]) (sub_nonneg.mpr hζθ'.le)]
    have hfg : 1 + (2*z-1)*θ*ζ ≤ 1 - θ + 2*θ*z := by
      nlinarith only [mul_nonneg (show 0 ≤ 1-2*z by linarith)
        (mul_nonneg hθ0.le (show 0 ≤ ζ - 1 by linarith)),
        hzh, hθ0, hζ1]
    have hsg : (1 + (2*z-1)*θ*ζ)^2 ≤ 4*((1-θ+2*θ*z)^2/4) := by
      have := pow_le_pow_left₀ hf0 hfg 2
      linarith
    have m6 := (moving I _ hsg).1
    have hg1 : 1-θ+2*θ*z ≤ 7/20 + 13/10*z := by
      linarith only [mul_nonneg (sub_nonneg.2 hθ) (show 0 ≤ 1-2*z by linarith only [hzh])]
    have hg0 : 0 ≤ 1-θ+2*θ*z := by linarith only [mul_pos hθ0 hz0, hf0, hfg]
    have hsg1 : (1-θ+2*θ*z)^2/4 ≤ 72/125*z := by
      have h1 : (1-θ+2*θ*z)^2 ≤ (7/20 + 13/10*z)^2 := pow_le_pow_left₀ hg0 hg1 2
      linarith only [h1, mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hzh), hz]
    have hP0 : 0 < 1-θ+θ*z := by nlinarith only [mul_pos hθ0 hz0, hθ1, hf0, hfg]
    have hkP : k*(1-θ+θ*z) ≤ 37/100*(1+k*θ*z+z) := by
      have hB1 : 0 ≤ 1 - θ + 63/100*θ*z := by nlinarith only [mul_pos hθ0 hz0, hθ1, hP0]
      have hB2 : 1 - θ + 63/100*θ*z ≤ 7/20 + 4095/10000*z := by
        nlinarith only [mul_nonneg (sub_nonneg.2 hθ) (show 0 ≤ 1 - 63/100*z by linarith), hθ, hg1]
      linarith only [hB2, hzh, mul_nonneg (sub_nonneg.2 hk1.le) hB1]
    have hy : y ≤ θ*(1-z) + 37/100*(72/125)*z := by
      have e1 : ((1-θ+2*θ*z)^2/4) * (k*(1-θ+θ*z)) ≤ (72/125*z) * (37/100*(1+k*θ*z+z)) :=
        mul_le_mul hsg1 hkP (mul_pos hk0 hP0).le (by linarith)
      have e2 : (y - θ*(1-z))*(1+k*θ*z+z) ≤ (37/100*(72/125)*z)*(1+k*θ*z+z) := by
        linarith only [m6, e1]
      have := le_of_mul_le_mul_right e2 (by linarith)
      linarith
    exact caseA hθ hθ1 hz0 hzh hn0 ht0 hnz htz hfar hy
  · -- 1/2 ≤ z < 1
    have hf0 : 0 ≤ 1 + (2*z-1)*θ*ζ := by
      nlinarith only [mul_nonneg (show 0 ≤ 2*z-1 by linarith) (mul_pos hθ0 (show 0 < ζ by linarith)).le,
        hθ, hθ1, hzh, hθ0, hζ1]
    have hfg : 1 + (2*z-1)*θ*ζ ≤ 2*z := by
      linarith only [mul_nonneg (show 0 ≤ 2*z-1 by linarith only [hzh]) (sub_nonneg.mpr hζθ'.le)]
    have hsg : (1 + (2*z-1)*θ*ζ)^2 ≤ 4*(z^2) := by
      have := pow_le_pow_left₀ hf0 hfg 2
      linarith
    have m7 := (moving I _ hsg).2
    obtain ⟨q, hq⟩ : ∃ q, t = q*z := ⟨t/z, by field_simp⟩
    have hq0 : 0 ≤ q := by
      by_contra hc; push Not at hc
      linarith only [mul_pos (neg_pos.2 hc) hz0, ht0, hq, hc, hz0]
    have hqz : q*(1+z/2) < 1 := by
      by_contra hc; push Not at hc
      rw [hq] at htz
      linarith only [htz, mul_le_mul_of_nonneg_left hc hz0.le]
    rw [hq] at hfar
    have hs : 1 + 27/20*z ≤ 1 + k*θ*z + z := by
      nlinarith only [mul_le_mul hk6 hθ (by norm_num) hk0.le, hz0, hθ, hk1, hz1, h11, hz, hn4]
    exact caseB hθ hθ1 hzh hz1 hn0 hq0 hnz hqz hfar hs m7

end

end Minimality.H29.ThetaTails
