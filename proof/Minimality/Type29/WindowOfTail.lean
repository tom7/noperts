module

public import Minimality.Type29.ThetaTails
public import Minimality.Type29.ThetaHigh
public import Minimality.Type29.WindowFinal

/-!
# Type 29: the theta-tail inputs imply the hypotheses of the A204 window scalar exclusion

`window_false_of_tail`: the reduced inputs `TailInputs` (A203 1a) with `2/5 < θ < 13/20`, `1/10 ≤ z`
are inconsistent.  We derive all hypotheses of `WindowScalar.window_scalar_false`
(`Y < 1`, `G > 0`, (1)-(4) of A204 1a) from `TailInputs` (A204 1a: `Y`, `T`, `G` are the `Ylo`, `Tcap`,
`Gcap` of A203 section 3; the inequalities are transported along `Ylo ≤ y`, `T ≤ Tcap`, `Elo ≤ E`).
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.H29.WindowOfTail

open Minimality.H29

/-! ### The Wall18 comparison (A203 section 3, (18)) in abstract atoms -/

set_option maxHeartbeats 1000000 in
private lemma wall18_abs (k θ z T v y ζ n m l d P D S H G K A0 : ℝ)
    (hk0 : 0 < k) (hk1 : k < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hz0 : 0 < z) (hz1 : z < 1)
    (hT : 0 < T) (hDv : D ≤ v) (hζ : 1 ≤ ζ) (hA0 : 0 < A0)
    (hn : n = 1 - k) (hmd : m + d = k) (hm : m = k * θ) (hl : l = m * z) (hD : D = k * P)
    (hP : P = 1 - θ + θ * z) (hS : S = 1 + l) (hG : G = m * S - (1 - d) * H)
    (hd : d = k * (1 - θ))
    (c0 : 0 < G)
    (c1 : (k + l) * A0 * (v / D) * (m * ζ + n) / (1 - d) < H)
    (c1b : θ * D ≤ A0 * v)
    (c2a : K / v ≤ S / (θ * D))
    (c2 : n / T ≤ G * (K / v - ζ) + n * (S + H * (ζ - 1))) :
    G < m * S - (k + l) * (1 - d) * max θ A0 ∧
    n * (1 / T - S) ≤ (m * S - (k + l) * (1 - d) * max θ A0) * (S / (θ * D) - 1) ∧
    (k + l) * (m * ζ + n) < k * S := by
  have hn0 : 0 < n := by rw [hn]; linarith
  have hm0 : 0 < m := by rw [hm]; positivity
  have hd0 : 0 < d := by rw [hd]; nlinarith only [hk0, hθ1]
  have hm1 : m < 1 := by rw [hm]; linarith only [hk1, hmd, hm, hd0]
  have h1d : 0 < 1 - d := by rw [hd]; linarith only [hk1, hm, hm0]
  have hl0 : 0 < l := by rw [hl]; positivity
  have hP0 : 0 < P := by rw [hP]; linarith only [mul_pos hθ0 hz0, hθ1, hθ0, hz0]
  have hD0 : 0 < D := by rw [hD]; positivity
  have hS0 : 0 < S := by rw [hS]; linarith
  have hv0 : 0 < v := lt_of_lt_of_le hD0 hDv
  have hkl : 0 < k + l := by linarith
  have hklE : k + l = k * (1 + θ * z) := by rw [hl, hm]; ring
  have hw1 : 1 ≤ v / D := (one_le_div hD0).2 hDv
  have hAv : A0 * v = A0 * (v / D) * D := by field_simp
  have hAw : θ ≤ A0 * (v / D) := by
    have : θ * D ≤ A0 * (v / D) * D := by rw [← hAv]; exact c1b
    exact le_of_mul_le_mul_right this hD0
  have hE : max θ A0 ≤ A0 * (v / D) :=
    max_le hAw (le_mul_of_one_le_right hA0.le hw1)
  have hEθ : θ ≤ max θ A0 := le_max_left _ _
  have hEpos : 0 < max θ A0 := lt_of_lt_of_le hθ0 hEθ
  have hnmd : n = 1 - d - m := by linarith
  have hmz : 0 < m * ζ + n := by nlinarith only [hn, hmd, hl, hk0, hl0, hk1, hm0, hd0, hz1, hζ]
  have c1' : (k + l) * A0 * (v / D) * (m * ζ + n) < H * (1 - d) := (div_lt_iff₀ h1d).1 c1
  have R1 : (k + l) * max θ A0 * (m * ζ + n) < (1 - d) * H := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hkl.le) hmz.le
    linarith only [this, c1']
  have hHd : (1 - d) * H < m * S := by rw [hG] at c0; linarith
  have hη : 0 ≤ ζ - 1 := by linarith
  have s1 : G < m * S - (k + l) * (1 - d) * max θ A0 - (k + l) * max θ A0 * m * (ζ - 1) := by
    rw [hnmd] at R1
    rw [hG]
    linarith only [R1]
  have hG0 : 0 < m * S - (k + l) * (1 - d) * max θ A0 := by
    have : 0 ≤ (k + l) * max θ A0 * m * (ζ - 1) := by positivity
    linarith
  refine ⟨by linarith [(by positivity : 0 ≤ (k + l) * max θ A0 * m * (ζ - 1))], ?_, ?_⟩
  · -- the Wall18 comparison
    have hθD0 : 0 < θ * D := by positivity
    set c := S / (θ * D) with hcdef
    have hc : c * (θ * D) = S := div_mul_cancel₀ _ hθD0.ne'
    have hc0 : 0 < c := div_pos hS0 hθD0
    have hPS : P ≤ S := by
      have : S - P = θ * (1 - z) + k * θ * z := by rw [hS, hl, hm, hP]; ring
      linarith only [mul_pos hθ0 (sub_pos.2 hz1), mul_pos (mul_pos hk0 hθ0) hz0, hP, hS, hl0, hθ0,
        hz1]
    have hkθc : 1 ≤ k * θ * c := by
      have : 1 * P ≤ (k * θ * c) * P := by
        have e : (k * θ * c) * P = S := by rw [← hc, hD]; ring
        rw [e]; linarith
      exact le_of_mul_le_mul_right this hP0
    have hc1 : 1 ≤ c := by
      by_contra hcon
      push Not at hcon
      have hkθ1 : k * θ < 1 := by linarith only [hk1, hmd, hm, hd0]
      nlinarith only [mul_pos hk0 hθ0, hmd, hkθc, hk0, hd0, hk1, hm0, hm, hc0, hcon]
    have hc1' : 0 ≤ c - 1 := by linarith
    have X1 : n * S ≤ (k + l) * max θ A0 * (c - 1) * (1 - d) := by
      have a1 : (k + l) * θ * (c - 1) ≤ (k + l) * max θ A0 * (c - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEθ hkl.le) hc1'
      have a2 : (1 + θ * z) * (1 - m) ≤ (k + l) * θ * (c - 1) := by
        have e : (k + l) * θ * (c - 1) = (1 + θ * z) * (k * θ * c - k * θ) := by rw [hklE]; ring
        have hmm : 1 - m ≤ k * θ * c - k * θ := by rw [hm]; linarith
        rw [e]
        exact mul_le_mul_of_nonneg_left hmm (by positivity)
      have a3 : n ≤ (1 - m) * (1 - d) := by
        have e : (1 - m) * (1 - d) = n + m * d := by rw [hnmd]; ring
        rw [e]; linarith [mul_pos hm0 hd0]
      have a4 : S ≤ 1 + θ * z := by
        have e : S = 1 + k * θ * z := by rw [hS, hl, hm]
        rw [e]; linarith only [mul_pos (mul_pos hθ0 hz0) (sub_pos.2 hk1), hθ0, hz0, hk1]
      have a5 : n * S ≤ n * (1 + θ * z) := mul_le_mul_of_nonneg_left a4 hn0.le
      have a6 : n * (1 + θ * z) ≤ (1 + θ * z) * (1 - m) * (1 - d) := by
        have := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 1 + θ * z by positivity)
        linarith
      have a7 := mul_le_mul_of_nonneg_right (a2.trans a1) h1d.le
      linarith [a5, a6, a7]
    have X2 : n * H ≤ (k + l) * max θ A0 * m * (c - 1) := by
      have : n * H * (1 - d) ≤ (k + l) * max θ A0 * m * (c - 1) * (1 - d) := by
        have b1 : n * ((1 - d) * H) ≤ n * (m * S) := mul_le_mul_of_nonneg_left hHd.le hn0.le
        have b2 : m * (n * S) ≤ m * ((k + l) * max θ A0 * (c - 1) * (1 - d)) :=
          mul_le_mul_of_nonneg_left X1 hm0.le
        linarith [b1, b2]
      exact le_of_mul_le_mul_right this h1d
    have hK : G * (K / v - ζ) ≤ G * (c - ζ) :=
      mul_le_mul_of_nonneg_left (by linarith [c2a]) c0.le
    have p2 := mul_le_mul_of_nonneg_right s1.le hc1'
    have p3 := mul_nonneg hη (sub_nonneg.2 X2)
    have p4 := mul_nonneg hη c0.le
    have e : n * (1 / T - S) = n / T - n * S := by ring
    rw [e]
    linarith [hK, p2, p3, p4, c2]
  · -- (k+l)(mζ+n) < kS
    have h2 : (k + l) * θ * (m * ζ + n) < m * S := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEθ hkl.le) hmz.le
      linarith [this, R1, hHd]
    have e3 : m * S = θ * (k * S) := by rw [hm]; ring
    have h3 : θ * ((k + l) * (m * ζ + n)) < θ * (k * S) := by linarith [h2, e3]
    exact lt_of_mul_lt_mul_left h3 hθ0.le

/-! ### The ζ-monotonicity behind (4) for `z ≥ 1/2`, `k ≥ .62` -/

private lemma corner00 (k z : ℝ) (hk : 62/100 ≤ k) (hk1 : k ≤ 1) (hz : 1/2 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ k^2*(1+z*(1-k)) - 2*k*(2*z-1)*(1-k) := by
  nlinarith only [mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hz),
    mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hz1),
    mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 hz),
    mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 hz1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hz)) (sub_nonneg.2 hz1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hk1)) (sub_nonneg.2 hz1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hk1)) (sub_nonneg.2 hz), hk, hz1, hz,
    hk1]

private lemma corner0k (k z : ℝ) (hk : 62/100 ≤ k) (hk1 : k ≤ 1) (hz : 1/2 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ k^2*(1+z*(1-k)) - 2*k*(2*z-1)*(1-k) + (k^2*z - (2*z-1)^2*(1-k))*k := by
  nlinarith only [mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hz),
    mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hz1),
    mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 hz),
    mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 hz1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hz)) (sub_nonneg.2 hz1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hk1)) (sub_nonneg.2 hz1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hk1)) (sub_nonneg.2 hz),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hz) (sub_nonneg.2 hz1)) (sub_nonneg.2 hk), hk, hz1, hz,
    hk1]

private lemma cornerkk (k z : ℝ) (hk : 62/100 ≤ k) (hk1 : k ≤ 1) (hz : 1/2 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ k^2*(1+z*(1-k)) - 2*k*(2*z-1)*(1-k) + (k^2*z - (2*z-1)^2*(1-k))*(2*k)
      + (2*k*(2*z-1)*z - (2*z-1)^2*(1+z*(1-k)))*k^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hz),
    mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hz1),
    mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 hz),
    mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 hz1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hz)) (sub_nonneg.2 hz1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hk1)) (sub_nonneg.2 hz1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hk1)) (sub_nonneg.2 hz),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hz) (sub_nonneg.2 hz1)) (sub_nonneg.2 hk),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hz) (sub_nonneg.2 hz1)) (sub_nonneg.2 hk1), hk, hz1, hz,
    hk1]

private lemma lam_nonneg (k z u t : ℝ) (hk : 62/100 ≤ k) (hk1 : k ≤ 1) (hz : 1/2 ≤ z) (hz1 : z ≤ 1)
    (hu : 0 ≤ u) (hut : u ≤ k) (ht : 0 ≤ t) (htk : t ≤ k) :
    0 ≤ k^2*(1+z*(1-k)) - 2*k*(2*z-1)*(1-k) + (k^2*z - (2*z-1)^2*(1-k))*(t+u)
      + (2*k*(2*z-1)*z - (2*z-1)^2*(1+z*(1-k)))*(u*t) := by
  have hk0 : 0 < k := by linarith
  have h00 := corner00 k z hk hk1 hz hz1
  have h0k := corner0k k z hk hk1 hz hz1
  have hkk := cornerkk k z hk hk1 hz hz1
  have key : k^2 * (k^2*(1+z*(1-k)) - 2*k*(2*z-1)*(1-k) + (k^2*z - (2*z-1)^2*(1-k))*(t+u)
      + (2*k*(2*z-1)*z - (2*z-1)^2*(1+z*(1-k)))*(u*t)) =
      (k^2*(1+z*(1-k)) - 2*k*(2*z-1)*(1-k))*((k-u)*(k-t))
      + (k^2*(1+z*(1-k)) - 2*k*(2*z-1)*(1-k) + (k^2*z - (2*z-1)^2*(1-k))*k)*(u*(k-t) + (k-u)*t)
      + (k^2*(1+z*(1-k)) - 2*k*(2*z-1)*(1-k) + (k^2*z - (2*z-1)^2*(1-k))*(2*k)
      + (2*k*(2*z-1)*z - (2*z-1)^2*(1+z*(1-k)))*k^2)*(u*t) := by ring
  have hpos : 0 ≤ k^2 * (k^2*(1+z*(1-k)) - 2*k*(2*z-1)*(1-k) + (k^2*z - (2*z-1)^2*(1-k))*(t+u)
      + (2*k*(2*z-1)*z - (2*z-1)^2*(1+z*(1-k)))*(u*t)) := by
    rw [key]
    have a1 : 0 ≤ (k-u)*(k-t) := mul_nonneg (by linarith) (by linarith)
    have a2 : 0 ≤ u*(k-t) + (k-u)*t := add_nonneg (mul_nonneg hu (by linarith)) (mul_nonneg (by linarith) ht)
    have a3 : 0 ≤ u*t := mul_nonneg hu ht
    have := mul_nonneg h00 a1
    have := mul_nonneg h0k a2
    have := mul_nonneg hkk a3
    linarith
  exact nonneg_of_mul_nonneg_right (by simpa [mul_comm] using hpos) (by positivity)

private lemma q_mono (k θ z ζ : ℝ) (hk : 62/100 ≤ k) (hk1 : k ≤ 1) (hθ0 : 0 < θ) (hz : 1/2 ≤ z)
    (hz1 : z ≤ 1) (hζ : 1 ≤ ζ) (hθζ : θ * ζ ≤ 1) :
    (1 + (2*z-1)*θ*ζ)^2 * ((1 - k + k*θ) * (1 + k*θ*z)) ≤
      (1 + (2*z-1)*θ)^2 * ((k*θ*ζ + (1-k)) * (1 + k*θ*z*ζ)) := by
  have hk0 : 0 < k := by linarith
  have hu : 0 ≤ k*θ := by positivity
  have hut : k*θ ≤ k*θ*ζ := by nlinarith only [mul_pos hk0 hθ0, hζ, hu]
  have ht : 0 ≤ k*θ*ζ := by positivity
  have htk : k*θ*ζ ≤ k := by nlinarith only [hθζ, hk]
  have hl := lam_nonneg k z (k*θ) (k*θ*ζ) hk hk1 hz hz1 hu (by linarith) ht htk
  have e : k^2 * ((1 + (2*z-1)*θ)^2 * ((k*θ*ζ + (1-k)) * (1 + k*θ*z*ζ)) -
      (1 + (2*z-1)*θ*ζ)^2 * ((1 - k + k*θ) * (1 + k*θ*z))) =
      (k*θ*ζ - k*θ) * (k^2*(1+z*(1-k)) - 2*k*(2*z-1)*(1-k) + (k^2*z - (2*z-1)^2*(1-k))*((k*θ*ζ)+(k*θ))
      + (2*k*(2*z-1)*z - (2*z-1)^2*(1+z*(1-k)))*((k*θ)*(k*θ*ζ))) := by ring
  have h2 : 0 ≤ k^2 * ((1 + (2*z-1)*θ)^2 * ((k*θ*ζ + (1-k)) * (1 + k*θ*z*ζ)) -
      (1 + (2*z-1)*θ*ζ)^2 * ((1 - k + k*θ) * (1 + k*θ*z))) := by
    rw [e]; exact mul_nonneg (by linarith) hl
  have := (mul_nonneg_iff_of_pos_left (by positivity : (0:ℝ) < k^2)).1 h2
  linarith

/-! ### Consequences of `TailInputs` -/

section FromInputs
open ThetaTails

private theorem v_bound {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r) :
    v*(1+k*θ*z+z) ≤ (1+k*θ*z)^2 := by
  obtain ⟨hh, hhk, hk1, hθ0, hθ1, hz0, hz1, hT, hDv, hdy, hy1, hζ1, hζθ, hr0, hry, hrz, c0, c1,
    c1b, c2a, c2, c3a, c3b, c3c, cv, c4, c5⟩ := I
  have hk0 : 0 < k := hh.trans hhk
  have hU0 : 0 < 1 - θ := by linarith
  have hP0 : 0 < 1-θ+θ*z := by linarith [mul_pos hθ0 hz0]
  have hD0 : 0 < k*(1-θ+θ*z) := mul_pos hk0 hP0
  have hl0 : 0 < k*θ*z := by positivity
  have hS0 : 0 < 1 + k*θ*z := by linarith
  have hv0 : 0 < v := lt_of_lt_of_le hD0 hDv
  have hS2 : 0 < (1+k*θ*z)^2 := by positivity
  have hTS : T * (1+k*θ*z)^2 ≤ z := (le_div_iff₀ hS2).1 c3a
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

/-- `v (1-(1-y)T) ≤ l + y`: A203 section 3, the bound on `v` (monotone in `r ≤ y`). -/
private theorem v_y_bound {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r) :
    v*(1-(1-y)*T) ≤ k*θ*z + y := by
  have hv2 := v_bound I
  obtain ⟨hh, hhk, hk1, hθ0, hθ1, hz0, hz1, hT, hDv, hdy, hy1, hζ1, hζθ, hr0, hry, hrz, c0, c1,
    c1b, c2a, c2, c3a, c3b, c3c, cv, c4, c5⟩ := I
  have hk0 : 0 < k := hh.trans hhk
  have hU0 : 0 < 1 - θ := by linarith
  have hP0 : 0 < 1-θ+θ*z := by linarith [mul_pos hθ0 hz0]
  have hD0 : 0 < k*(1-θ+θ*z) := mul_pos hk0 hP0
  have hl0 : 0 < k*θ*z := by positivity
  have hS0 : 0 < 1 + k*θ*z := by linarith
  have hv0 : 0 < v := lt_of_lt_of_le hD0 hDv
  have hS2 : 0 < (1+k*θ*z)^2 := by positivity
  have hTS : T * (1+k*θ*z)^2 ≤ z := (le_div_iff₀ hS2).1 c3a
  have hTS1 : T * (1+k*θ*z) ≤ 1 := by
    have : T * (1+k*θ*z) ≤ T * (1+k*θ*z)^2 := by
      have : (1:ℝ) ≤ 1+k*θ*z := by linarith
      nlinarith only [mul_pos hT hS0, hh, hhk, hk1, hl0, hT, hS0]
    linarith
  have hy0 : 0 < y := lt_trans (mul_pos hk0 hU0) hdy
  have hT1 : T < 1 := by
    have hS21 : 1 ≤ (1+k*θ*z)^2 := by nlinarith only [hh, hl0, hhk, hk1]
    linarith [mul_le_mul_of_nonneg_left hS21 hT.le]
  have h1 : v ≤ k*θ*z + r + (1-r)*(T*v) := by
    have : (0:ℝ) ≤ r*(ζ-1)*(T*v) :=
      mul_nonneg (mul_nonneg hr0.le (by linarith)) (mul_pos hT hv0).le
    have cv' : v ≤ k*θ*z + r + (1 - r*ζ)*(T*v) := cv
    linarith
  have ha : 0 < 1 - (1-r)*T := by linarith [mul_pos hr0 hT]
  have hb : 0 < 1 - (1-y)*T := by linarith [mul_pos hy0 hT]
  have hva : v*(1-(1-r)*T) ≤ k*θ*z + r := by linarith
  have hab : (k*θ*z+r)*(1-(1-y)*T) ≤ (k*θ*z+y)*(1-(1-r)*T) := by
    have e : (k*θ*z+y)*(1-(1-r)*T) - (k*θ*z+r)*(1-(1-y)*T) = (y-r)*(1-T*(1+k*θ*z)) := by ring
    have : 0 ≤ (y-r)*(1-T*(1+k*θ*z)) := mul_nonneg (by linarith) (by linarith)
    linarith
  have h5 : v*(1-(1-y)*T)*(1-(1-r)*T) ≤ (k*θ*z+y)*(1-(1-r)*T) := by
    have := mul_le_mul_of_nonneg_right hva hb.le
    linarith [this, hab]
  exact le_of_mul_le_mul_right h5 ha

private theorem moving3 {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r) (sg : ℝ)
    (hsg : (1 + (2*z-1)*θ*ζ)^2 ≤ 4*sg) :
    (y - θ*(1-z))*(1+k*θ*z)^2 ≤ sg*(k*(1-θ+θ*z))*v := by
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
  have hsg0 : 0 ≤ sg := by linarith [sq_nonneg (1 + (2*z-1)*θ*ζ)]
  have c5a : (y - θ*(1-z))*(4*θ*z) ≤ T*v*y*(1+(2*z-1)*θ*ζ)^2 :=
    (le_div_iff₀ (by positivity)).1 c5
  have hTvy : 0 ≤ T*v*y := by positivity
  have c5b : θ*z*(y-θ*(1-z)) ≤ T*v*y*sg := by
    linarith [mul_le_mul_of_nonneg_left hsg hTvy]
  have g1 : T*(k*(1+k*θ*z)^2*y) ≤ k*θ*z*(k*(1-θ+θ*z)) :=
    (le_div_iff₀ (by positivity)).1 c3b
  have g2 : T*((1+k*θ*z)^2*y) ≤ θ*z*(k*(1-θ+θ*z)) := by
    have : k*(T*((1+k*θ*z)^2*y)) ≤ k*(θ*z*(k*(1-θ+θ*z))) := by linarith [g1]
    exact le_of_mul_le_mul_left this hk0
  have g3 : θ*z*((y-θ*(1-z))*(1+k*θ*z)^2) ≤ θ*z*(sg*(k*(1-θ+θ*z))*v) := by
    have e1 := mul_le_mul_of_nonneg_right c5b hS2.le
    have e2 := mul_le_mul_of_nonneg_left g2 (mul_nonneg hv0.le hsg0)
    linarith only [e1, e2]
  exact le_of_mul_le_mul_left g3 (mul_pos hθ0 hz0)

private theorem moving_refined {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r)
    (hk62 : 62/100 ≤ k) (hz5 : 1/2 ≤ z) :
    θ*(1+k*θ*z+z)*(y - θ*(1-z)) ≤ ((1-θ+2*θ*z)^2/4)*y := by
  have hv2 := v_bound I
  obtain ⟨hh, hhk, hk1, hθ0, hθ1, hz0, hz1, hT, hDv, hdy, hy1, hζ1, hζθ, hr0, hry, hrz, c0, c1,
    c1b, c2a, c2, c3a, c3b, c3c, cv, c4, c5⟩ := I
  have hk0 : 0 < k := hh.trans hhk
  have hn0 : 0 < 1 - k := by linarith
  have hU0 : 0 < 1 - θ := by linarith
  have hS0 : 0 < 1 + k*θ*z := by positivity
  have hy0 : 0 < y := lt_trans (mul_pos hk0 hU0) hdy
  have hζ0 : 0 < ζ := by linarith
  have hθζ : θ*ζ ≤ 1 := by
    have := (lt_div_iff₀ hθ0).1 hζθ
    linarith
  have hq := q_mono k θ z ζ hk62 hk1.le hθ0 hz5 hz1.le hζ1 hθζ
  have hM : 0 < k*θ*ζ + (1-k) := by positivity
  have hL : 0 < 1 + k*θ*z*ζ := by positivity
  have c3c' : T*((1+k*θ*z)*(1+k*θ*z*ζ)*(k*θ*ζ+(1-k))) ≤ z*(1-k*(1-θ)) :=
    (le_div_iff₀ (by positivity)).1 c3c
  have hd1 : 0 < 1 - k*(1-θ) := by linarith only [mul_pos hk0 hθ0, hk1, hk0, hθ0]
  have hTQ : T*(1+(2*z-1)*θ*ζ)^2*(1+k*θ*z)^2 ≤ z*(1+(2*z-1)*θ)^2 := by
    have : T*(1+(2*z-1)*θ*ζ)^2*(1+k*θ*z)^2*(1-k*(1-θ)) ≤ z*(1+(2*z-1)*θ)^2*(1-k*(1-θ)) := by
      calc T*(1+(2*z-1)*θ*ζ)^2*(1+k*θ*z)^2*(1-k*(1-θ))
          = T*(1+k*θ*z)*((1+(2*z-1)*θ*ζ)^2*((1-k+k*θ)*(1+k*θ*z))) := by ring
        _ ≤ T*(1+k*θ*z)*((1+(2*z-1)*θ)^2*((k*θ*ζ+(1-k))*(1+k*θ*z*ζ))) :=
            mul_le_mul_of_nonneg_left hq (by positivity)
        _ = (1+(2*z-1)*θ)^2*(T*((1+k*θ*z)*(1+k*θ*z*ζ)*(k*θ*ζ+(1-k)))) := by ring
        _ ≤ (1+(2*z-1)*θ)^2*(z*(1-k*(1-θ))) := mul_le_mul_of_nonneg_left c3c' (sq_nonneg _)
        _ = z*(1+(2*z-1)*θ)^2*(1-k*(1-θ)) := by ring
    exact le_of_mul_le_mul_right this hd1
  have hTQv : T*(1+(2*z-1)*θ*ζ)^2*(v*(1+k*θ*z+z)) ≤ z*(1+(2*z-1)*θ)^2 :=
    (mul_le_mul_of_nonneg_left hv2 (by positivity)).trans (by linarith [hTQ])
  have c5a : (y - θ*(1-z))*(4*θ*z) ≤ T*v*y*(1+(2*z-1)*θ*ζ)^2 :=
    (le_div_iff₀ (by positivity)).1 c5
  have e1 := mul_le_mul_of_nonneg_right c5a (show (0:ℝ) ≤ 1+k*θ*z+z by linarith)
  have e2 := mul_le_mul_of_nonneg_left hTQv hy0.le
  have e3 : (4*z)*(θ*(1+k*θ*z+z)*(y - θ*(1-z))) ≤ (4*z)*(((1-θ+2*θ*z)^2/4)*y) := by
    linarith [e1, e2]
  exact le_of_mul_le_mul_left e3 (by positivity)

/-! ### The squares `Σ` -/

private theorem zeta_B2 (k θ z ζ : ℝ) (hk0 : 0 < k) (hθ0 : 0 < θ) (hz0 : 0 < z)
    (h : (k + k*θ*z)*(k*θ*ζ+(1-k)) < k*(1+k*θ*z)) :
    θ*ζ ≤ 1 - (1-k)*θ*z/(k*(1+θ*z)) := by
  have h' : k*((1+θ*z)*(k*θ*ζ+(1-k))) < k*(1+k*θ*z) := by linarith [h]
  have h'' := lt_of_mul_lt_mul_left h' hk0.le
  have : (1-k)*θ*z/(k*(1+θ*z)) ≤ 1 - θ*ζ := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h'', mul_pos hk0 hθ0]
  linarith

private theorem sig_low {θ z ζ : ℝ} (hθ0 : 0 < θ) (hz : z ≤ 1/2) (hz0 : 0 < z) (hζ1 : 1 ≤ ζ)
    (hθζ : θ*ζ ≤ 1) : (1 + (2*z-1)*θ*ζ)^2 ≤ (1-θ+2*θ*z)^2 := by
  have a0 : 0 ≤ 1 + (2*z-1)*θ*ζ := by nlinarith only [hz0, hz, hθζ]
  have a1 : 1 + (2*z-1)*θ*ζ ≤ 1-θ+2*θ*z := by nlinarith only [mul_nonneg hθ0.le (sub_nonneg.2 hζ1), hz, hθ0, hζ1]
  exact pow_le_pow_left₀ a0 a1 2

private theorem sig1_ok {k θ z ζ : ℝ} (hk0 : 0 < k) (hθ0 : 0 < θ) (hz0 : 0 < z) (hζ1 : 1 ≤ ζ)
    (hθζ : θ*ζ ≤ 1) (hB : (k + k*θ*z)*(k*θ*ζ+(1-k)) < k*(1+k*θ*z)) :
    (1 + (2*z-1)*θ*ζ)^2 ≤ 4*WindowScalar.sig1 k θ z := by
  unfold WindowScalar.sig1
  split_ifs with hz
  · have := sig_low hθ0 hz hz0 hζ1 hθζ
    simp only [WindowScalar.U]
    linarith
  · push Not at hz
    have hB2 := zeta_B2 k θ z ζ hk0 hθ0 hz0 hB
    have a0 : 0 ≤ 1 + (2*z-1)*θ*ζ := by
      nlinarith only [mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2*z-1 by linarith) hθ0.le) (show (0:ℝ) ≤ ζ by linarith),
        hz, hθ0, hζ1]
    have a1 : 1 + (2*z-1)*θ*ζ ≤ 1 + (2*z-1)*(1 - (WindowScalar.n k)*θ*z/(k*(1+θ*z))) := by
      simp only [WindowScalar.n]
      nlinarith only [hz, hB2]
    have := pow_le_pow_left₀ a0 a1 2
    linarith

end FromInputs

/-! ### Transport to the window scalars -/

private theorem A_mono (k θ Y y : ℝ) (hk0 : 0 < k) (hk1 : k < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hY : 0 < Y) (hYy : Y ≤ y) :
    Y*(1-k*(1-θ))/(k*θ+(1-k)*Y) ≤ y*(1-k*(1-θ))/(k*θ+(1-k)*y) := by
  have h1d : 0 < 1 - k*(1-θ) := by linarith only [mul_pos hk0 hθ0, hk1, hk0, hθ0]
  have hm : 0 < k*θ := mul_pos hk0 hθ0
  have hn : 0 < 1 - k := by linarith
  have hy : 0 < y := lt_of_lt_of_le hY hYy
  rw [div_le_div_iff₀ (by linarith only [mul_pos hn hY, hm, hn, hY, hy]) (by linarith only [mul_pos hn hy, hm, hn, hY, hy])]
  have := mul_nonneg (mul_nonneg h1d.le hm.le) (sub_nonneg.2 hYy)
  linarith only [this]

private theorem h3_abs (b0 Yw y l S T Tw a v : ℝ) (hYb : b0 ≤ Yw) (hYy : Yw ≤ y) (hTT : T ≤ Tw)
    (hT0 : 0 ≤ T) (hTw1 : Tw < 1) (hy1 : y ≤ 1) (hy0 : 0 < y) (hb0 : 0 ≤ b0) (hl0 : 0 ≤ l)
    (hS2 : 0 < S^2) (ha : 0 ≤ a) (hv0 : 0 ≤ v)
    (hmain : (y-b0)*S^2 ≤ a*v) (hvb : v*(1-(1-y)*T) ≤ l + y) :
    (Yw-b0)*(1-(1-Yw)*Tw) ≤ a*(l+Yw)/S^2 := by
  have hTw0 : 0 ≤ Tw := hT0.trans hTT
  have hYw0 : 0 ≤ Yw := hb0.trans hYb
  have hbw : 0 < 1 - (1-y)*Tw := by linarith only [mul_nonneg hy0.le hTw0, hTw1, hy0, hTw0]
  have hbwb : 1 - (1-y)*Tw ≤ 1 - (1-y)*T := by
    linarith only [mul_nonneg (sub_nonneg.2 hy1) (sub_nonneg.2 hTT), hy1, hTT]
  have hbY : 1 - (1-Yw)*Tw ≤ 1 - (1-y)*Tw := by linarith only [mul_nonneg (sub_nonneg.2 hYy) hTw0, hYy, hTw0]
  have hbY0 : 0 ≤ 1 - (1-Yw)*Tw := by linarith only [mul_nonneg hYw0 hTw0, hTw1, hYw0, hTw0]
  have hlY : 0 < l + y := by linarith
  have hlYw : 0 < l + Yw + 0 ∨ True := Or.inr trivial
  have stepA : (y-b0)*(1-(1-y)*Tw)*S^2 ≤ a*(l+y) := by
    have e1 := mul_le_mul_of_nonneg_right hmain hbw.le
    have e2 : a*v*(1-(1-y)*Tw) ≤ a*(v*(1-(1-y)*T)) := by
      have := mul_le_mul_of_nonneg_left hbwb hv0
      linarith only [mul_le_mul_of_nonneg_left this ha, this, ha]
    have e3 := mul_le_mul_of_nonneg_left hvb ha
    linarith only [e1, e2, e3]
  have stepB : (Yw-b0)*(l+y) ≤ (y-b0)*(l+Yw) := by
    linarith only [mul_nonneg (add_nonneg hl0 hb0) (sub_nonneg.2 hYy), hl0, hb0, hYy]
  have hnn : 0 ≤ (y-b0)*(l+Yw) := mul_nonneg (by linarith) (by linarith)
  have stepC : (Yw-b0)*(1-(1-Yw)*Tw)*(l+y) ≤ (y-b0)*(l+Yw)*(1-(1-y)*Tw) := by
    have c1 := mul_le_mul_of_nonneg_right stepB hbY0
    have c2 := mul_le_mul_of_nonneg_left hbY hnn
    linarith only [c1, c2]
  have stepD : (Yw-b0)*(1-(1-Yw)*Tw)*S^2*(l+y) ≤ a*(l+Yw)*(l+y) := by
    have d1 := mul_le_mul_of_nonneg_right stepC hS2.le
    have d2 := mul_le_mul_of_nonneg_left stepA (show 0 ≤ l + Yw by linarith)
    linarith only [d1, d2]
  have stepE : (Yw-b0)*(1-(1-Yw)*Tw)*S^2 ≤ a*(l+Yw) := le_of_mul_le_mul_right stepD hlY
  rw [le_div_iff₀ hS2]
  exact stepE

section Assemble
open ThetaTails

private theorem Y_le_y {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r)
    (hθ0 : 2/5 < θ) (hθ1 : θ < 13/20) (hz : 1/10 ≤ z) : WindowScalar.Y k θ z ≤ y := by
  have hk0 : 0 < k := I.hh.trans I.hhk
  have hden := WindowScalar.den_pos hk0 I.hk1 hθ0 hθ1 I.hz1 hz
  have hθ : 0 < θ := by linarith
  unfold WindowScalar.Y
  refine max_le I.hdy.le ?_
  rw [div_le_iff₀ hden]
  have c4 := I.c4
  simp only [ThetaTails.t1, ThetaTails.n, ThetaTails.U] at c4
  simp only [WindowScalar.n, WindowScalar.U]
  have e1 : (1-k)/k*((1-θ)/θ)*y = (1-k)*(1-θ)/(k*θ)*y := by field_simp
  have e2 : y*(1 + (1-k)*(1-θ)/(k*θ) - (1-k)*z) =
      y + (1-k)*(1-θ)/(k*θ)*y - (1-k)*z*y := by ring
  rw [e2]
  linarith [c4, e1]

private theorem T_le {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r)
    (hθ0 : 2/5 < θ) (hθ1 : θ < 13/20) (hz : 1/10 ≤ z) : T ≤ WindowScalar.T k θ z := by
  have hk0 : 0 < k := I.hh.trans I.hhk
  have hYy := Y_le_y I hθ0 hθ1 hz
  have hYp : 0 < WindowScalar.Y k θ z := WindowScalar.Y_pos hk0 hθ1
  have hy0 : 0 < y := lt_of_lt_of_le hYp hYy
  have hθ : 0 < θ := by linarith
  have hS0 : 0 < 1 + k*θ*z := by have := I.hz0; positivity
  unfold WindowScalar.T
  refine le_min I.c3a ?_
  have g1 : T*(k*(1+k*θ*z)^2*y) ≤ k*θ*z*(k*(1-θ+θ*z)) :=
    (le_div_iff₀ (by positivity)).1 I.c3b
  have g2 : T*((1+k*θ*z)^2*y) ≤ θ*z*(k*(1-θ+θ*z)) := by
    have : k*(T*((1+k*θ*z)^2*y)) ≤ k*(θ*z*(k*(1-θ+θ*z))) := by linarith [g1]
    exact le_of_mul_le_mul_left this hk0
  have hTpos := I.hT
  have key : T*((1+k*θ*z)^2*WindowScalar.Y k θ z) ≤ k*θ*z*(1-θ+θ*z) := by
    have := mul_le_mul_of_nonneg_left hYy (mul_nonneg hTpos.le (sq_nonneg (1+k*θ*z)))
    linarith only [this, g2]
  exact (le_div_iff₀ (mul_pos (pow_pos hS0 2) hYp)).2 key

private theorem h3_of {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r)
    (hθ0 : 2/5 < θ) (hθ1 : θ < 13/20) (hz : 1/10 ≤ z)
    (hsg : (1 + (2*z-1)*θ*ζ)^2 ≤ 4*WindowScalar.sig1 k θ z) :
    θ * (1 - z) ≤ WindowScalar.Y k θ z →
      (WindowScalar.Y k θ z - θ * (1 - z)) * (1 - (1 - WindowScalar.Y k θ z) * WindowScalar.T k θ z)
        ≤ k * WindowScalar.P θ z * WindowScalar.sig1 k θ z * (WindowScalar.l k θ z + WindowScalar.Y k θ z)
          / (WindowScalar.S k θ z) ^ 2 := by
  have hk0 : 0 < k := I.hh.trans I.hhk
  have hθ : 0 < θ := by linarith
  have hY1 := Y_le_y I hθ0 hθ1 hz
  have hYpos : 0 < WindowScalar.Y k θ z := WindowScalar.Y_pos hk0 hθ1
  have hy0 : 0 < y := lt_of_lt_of_le hYpos hY1
  have hTW := T_le I hθ0 hθ1 hz
  intro hb
  have hm3 := moving3 I _ hsg
  have hσ := WindowScalar.sig1_nonneg k θ z
  have hP0 : 0 < 1 - θ + θ*z := by nlinarith only [mul_pos hθ I.hz0, hθ1, hθ]
  have hTw1 : WindowScalar.T k θ z < 1 := by
    have : WindowScalar.T k θ z ≤ z / (WindowScalar.S k θ z)^2 := min_le_left _ _
    have hS1 : (1:ℝ) ≤ WindowScalar.S k θ z := by
      show (1:ℝ) ≤ 1 + k*θ*z
      have := I.hz0; linarith only [mul_pos (mul_pos hk0 hθ) I.hz0, hk0, hθ]
    have : z / (WindowScalar.S k θ z)^2 ≤ z := div_le_self I.hz0.le (by nlinarith only [hS1])
    linarith [I.hz1]
  exact h3_abs (θ*(1-z)) (WindowScalar.Y k θ z) y (k*θ*z) (1+k*θ*z) T (WindowScalar.T k θ z)
    (k*(1-θ+θ*z)*WindowScalar.sig1 k θ z) v hb hY1 hTW I.hT.le hTw1 I.hy1.le hy0
    (mul_pos hθ (sub_pos.2 I.hz1)).le (by have := I.hz0; positivity)
    (pow_pos (by have := I.hz0; positivity) 2)
    (mul_nonneg (mul_pos hk0 hP0).le hσ) (lt_of_lt_of_le (mul_pos hk0 hP0) I.hDv).le
    (by linarith [hm3]) (v_y_bound I)

private theorem h4_of {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r)
    (hθ0 : 2/5 < θ) (hθ1 : θ < 13/20) (hz : 1/10 ≤ z) : 62/100 ≤ k → WindowScalar.Y k θ z *
      (1 - WindowScalar.sig2 θ z / (θ * (WindowScalar.S k θ z + z))) ≤ θ * (1 - z) := by
  have hk0 : 0 < k := I.hh.trans I.hhk
  have hθ : 0 < θ := by linarith
  have hY1 := Y_le_y I hθ0 hθ1 hz
  have hYpos : 0 < WindowScalar.Y k θ z := WindowScalar.Y_pos hk0 hθ1
  have hy0 : 0 < y := lt_of_lt_of_le hYpos hY1
  have hTW := T_le I hθ0 hθ1 hz
  have hθζ : θ*ζ ≤ 1 := by
    have := (lt_div_iff₀ hθ).1 I.hζθ
    linarith
  intro hk62
  have hy : θ*(1+k*θ*z+z)*(y - θ*(1-z)) ≤ ((1-θ+2*θ*z)^2/4)*y := by
    by_cases hz2 : z ≤ 1/2
    · have := (moving I ((1-θ+2*θ*z)^2/4)
        (by have := sig_low hθ hz2 I.hz0 I.hζ1 hθζ; linarith)).2
      exact this
    · exact moving_refined I hk62 (by linarith [not_le.1 hz2])
  have hb0 : 0 < θ*(1-z) := mul_pos hθ (sub_pos.2 I.hz1)
  have hQ : 0 < θ*(1+k*θ*z+z) := by positivity
  have e : WindowScalar.sig2 θ z = (1-θ+2*θ*z)^2/4 := rfl
  have hc : y*(1 - WindowScalar.sig2 θ z/(θ*(1+k*θ*z+z))) ≤ θ*(1-z) := by
    rw [e]
    have : y - θ*(1-z) ≤ ((1-θ+2*θ*z)^2/4)*y/(θ*(1+k*θ*z+z)) := by
      rw [le_div_iff₀ hQ]; nlinarith only [hy]
    have e2 : y*(1 - (1-θ+2*θ*z)^2/4/(θ*(1+k*θ*z+z))) =
        y - ((1-θ+2*θ*z)^2/4)*y/(θ*(1+k*θ*z+z)) := by field_simp
    rw [e2]; linarith
  show WindowScalar.Y k θ z * (1 - WindowScalar.sig2 θ z / (θ * (1+k*θ*z+z))) ≤ θ*(1-z)
  by_cases hcs : 0 ≤ 1 - WindowScalar.sig2 θ z / (θ*(1+k*θ*z+z))
  · exact (mul_le_mul_of_nonneg_right hY1 hcs).trans hc
  · push Not at hcs
    linarith only [mul_pos hYpos (neg_pos.2 hcs), hb0, hYpos, hcs]

theorem window_false_of_tail {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r)
    (hθ0 : 2/5 < θ) (hθ1 : θ < 13/20) (hz : 1/10 ≤ z) : False := by
  have hk0 : 0 < k := I.hh.trans I.hhk
  have hθ : 0 < θ := by linarith
  have hY1 := Y_le_y I hθ0 hθ1 hz
  have hYpos : 0 < WindowScalar.Y k θ z := WindowScalar.Y_pos hk0 hθ1
  have hy0 : 0 < y := lt_of_lt_of_le hYpos hY1
  have hθζ : θ*ζ ≤ 1 := by
    have := (lt_div_iff₀ hθ).1 I.hζθ
    linarith
  have hn0 : 0 < 1 - k := by linarith [I.hk1]
  have hA0 : 0 < ThetaTails.A0 k θ y := by
    unfold ThetaTails.A0 ThetaTails.d ThetaTails.m ThetaTails.n ThetaTails.U
    exact div_pos (mul_pos hy0 (by linarith only [mul_pos hk0 hθ, hn0, hk0, hθ]))
      (by linarith only [mul_pos hk0 hθ, mul_pos hn0 hy0, hk0, hθ, hn0, hy0])
  obtain ⟨hGlt, hw18, hkm⟩ := wall18_abs k θ z T v y ζ (ThetaTails.n k) (ThetaTails.m k θ)
    (ThetaTails.l k θ z) (ThetaTails.d k θ) (ThetaTails.P θ z) (ThetaTails.D k θ z)
    (ThetaTails.S k θ z) (ThetaTails.H k θ z h) (ThetaTails.G k θ z h) (ThetaTails.K k θ z h y)
    (ThetaTails.A0 k θ y) hk0 I.hk1 hθ I.hθ1 I.hz0 I.hz1 I.hT I.hDv I.hζ1 hA0 rfl
    (by simp only [ThetaTails.m, ThetaTails.d, ThetaTails.U]; ring) rfl rfl rfl rfl rfl rfl rfl
    I.c0 I.c1 I.c1b I.c2a I.c2
  -- Y < 1
  have hY : WindowScalar.Y k θ z < 1 := lt_of_le_of_lt hY1 I.hy1
  -- E, G
  have hEle : WindowScalar.E k θ z ≤ max θ (ThetaTails.A0 k θ y) := by
    unfold WindowScalar.E
    exact max_le_max le_rfl (A_mono k θ _ y hk0 I.hk1 hθ I.hθ1 hYpos hY1)
  have hco : 0 ≤ (k + ThetaTails.l k θ z) * (1 - ThetaTails.d k θ) := by
    have : 0 < 1 - ThetaTails.d k θ := by
      simp only [ThetaTails.d, ThetaTails.U]; linarith only [mul_pos hk0 hθ, hn0, hk0, hθ]
    have : 0 < k + ThetaTails.l k θ z := by
      simp only [ThetaTails.l]; have := I.hz0; positivity
    positivity
  have hGW : ThetaTails.m k θ * ThetaTails.S k θ z - (k + ThetaTails.l k θ z) * (1 - ThetaTails.d k θ)
      * max θ (ThetaTails.A0 k θ y) ≤ WindowScalar.G k θ z := by
    have e : WindowScalar.G k θ z = ThetaTails.m k θ * ThetaTails.S k θ z
        - (k + ThetaTails.l k θ z) * (1 - ThetaTails.d k θ) * WindowScalar.E k θ z := rfl
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left hEle hco, hEle, hco]
  have hG : 0 < WindowScalar.G k θ z := by
    have := I.c0
    linarith
  -- (1)
  have hθD : θ * ThetaTails.D k θ z ≤ ThetaTails.S k θ z := by
    simp only [ThetaTails.D, ThetaTails.P, ThetaTails.U, ThetaTails.S, ThetaTails.l]
    nlinarith only [mul_pos hk0 hθ, mul_pos (mul_pos hk0 hθ) I.hz0,
      mul_pos (mul_pos (mul_pos hk0 hθ) I.hz0) (sub_pos.2 I.hθ1),
      mul_pos (mul_pos hk0 hθ) (sub_pos.2 I.hθ1), I.hk1, hθ1, hn0, hk0, hθ, hθ0]
  have hθD0 : 0 < θ * ThetaTails.D k θ z := by
    simp only [ThetaTails.D, ThetaTails.P, ThetaTails.U]
    have := I.hz0
    have : 0 < 1 - θ + θ*z := by nlinarith only [mul_pos hθ I.hz0, hθ1, hθ]
    positivity
  have hc1 : 0 ≤ ThetaTails.S k θ z / (θ * ThetaTails.D k θ z) - 1 := by
    have : 1 ≤ ThetaTails.S k θ z / (θ * ThetaTails.D k θ z) := (one_le_div hθD0).2 hθD
    linarith
  have hTW := T_le I hθ0 hθ1 hz
  have h1 : WindowScalar.n k * (1 / WindowScalar.T k θ z - WindowScalar.S k θ z)
      ≤ WindowScalar.G k θ z * (WindowScalar.S k θ z / (θ * WindowScalar.D k θ z) - 1) := by
    have st1 : ThetaTails.n k * (1 / WindowScalar.T k θ z - ThetaTails.S k θ z)
        ≤ ThetaTails.n k * (1 / T - ThetaTails.S k θ z) :=
      mul_le_mul_of_nonneg_left (by linarith [one_div_le_one_div_of_le I.hT hTW]) hn0.le
    have st3 := mul_le_mul_of_nonneg_right hGW hc1
    exact st1.trans (hw18.trans st3)
  -- (2), (3) need the square
  have hsg : (1 + (2*z-1)*θ*ζ)^2 ≤ 4*WindowScalar.sig1 k θ z :=
    sig1_ok hk0 hθ I.hz0 I.hζ1 hθζ hkm
  have hS0 : 0 < 1 + k*θ*z := by have := I.hz0; positivity
  have hSz : 0 < 1 + k*θ*z + z := by linarith [I.hz0]
  have h2 : WindowScalar.Y k θ z ≤ θ * (1 - z) +
      k * WindowScalar.P θ z * WindowScalar.sig1 k θ z / (WindowScalar.S k θ z + z) := by
    have mv := (moving I _ hsg).1
    have : WindowScalar.Y k θ z - θ*(1-z) ≤ k*(1-θ+θ*z)*WindowScalar.sig1 k θ z/(1+k*θ*z+z) := by
      rw [le_div_iff₀ hSz]
      linarith only [mul_le_mul_of_nonneg_right hY1 hSz.le, mv, hY1, hSz]
    have e : k * WindowScalar.P θ z * WindowScalar.sig1 k θ z / (WindowScalar.S k θ z + z)
        = k*(1-θ+θ*z)*WindowScalar.sig1 k θ z/(1+k*θ*z+z) := rfl
    rw [e]; linarith
  have h3 := h3_of I hθ0 hθ1 hz hsg
  have h4 := h4_of I hθ0 hθ1 hz
  exact WindowScalar.window_scalar_false k θ z hk0 I.hk1 hθ0 hθ1 hz I.hz1 hY hG h1 h2 h3 h4

end Assemble

end Minimality.H29.WindowOfTail
