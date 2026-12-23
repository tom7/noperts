module

public import Minimality.Type29.WindowScalar

/-!
# Type 29 window scalar exclusion (A204, section 2)
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.H29.WindowScalar

noncomputable section

/-- A204 `F = 1 - kθP/S + nkθP/(US²)`. -/
def Fx (k θ z : ℝ) : ℝ :=
  1 - k * θ * P θ z / S k θ z + n k * k * θ * P θ z / (U θ * S k θ z ^ 2)

/-- `U F / P` of A204 (9). -/
def Wr (k θ z : ℝ) : ℝ :=
  (1 - θ) / (1 - θ + θ * z) - k * θ * (1 - θ) / (1 + k * θ * z)
    + (1 - k) * k * θ / (1 + k * θ * z) ^ 2

/-- numerator of (12) after clearing denominators; positive means contradiction. -/
def Pn (n z : ℝ) : ℝ :=
  (n * (2 - n*z) - z) * (2 - n*z) * (1 - n*z) * (2 + z - 2*n*z)^2
  + z * (1-n) * ((1 - n*z) + z) * ((1 - n*z) * (2 + z - 2*n*z) - n * (2 - n*z)^2)

/-- numerator of (15) after clearing denominators. -/
def Pn4 (n t : ℝ) : ℝ :=
  n * (1 + t) * (1 + t + (1 - n) * t * t) ^ 2
    - t * t * ((1 + t + (1 - n) * t * t) ^ 2 - (1 - n) * t * (1 + t + (1 - n) * t * t)
      + n * (1 - n) * (1 + t) ^ 2)

end

section Lemmas
open Minimality.H29.WindowScalar

private lemma P_eq (θ z : ℝ) : P θ z = 1 - θ + θ * z := by unfold P U; ring
private lemma S_eq (k θ z : ℝ) : S k θ z = 1 + k * θ * z := by unfold S l; ring
lemma n_eq (k : ℝ) : n k = 1 - k := rfl
private lemma U_eq (θ : ℝ) : U θ = 1 - θ := rfl

set_option maxHeartbeats 800000 in
/-- Variant of `core_alg` giving the `Y`-entry and the `P`-entry of (6). -/
private lemma core2 (n k θ z U P S Y G T : ℝ) (hk : 0 < k) (hθ : 0 < θ) (hz : 0 < z)
    (hn : 0 < n) (hU : 0 < U) (hP : 0 < P) (hS : 1 ≤ S) (hz1 : z < 1)
    (hY : 0 < Y) (hT : 0 < T) (hG : 0 < G)
    (hGb : G ≤ k * θ * (U * S - n * P))
    (hT1 : T ≤ z / S ^ 2) (hT2 : T ≤ k * θ * z * P / (S ^ 2 * Y))
    (h1 : n * (1 / T - S) ≤ G * (S / (θ * (k * P)) - 1)) :
    n * S ^ 2 * Y ≤ z * (k * θ) * (U * S ^ 2 - k * θ * P * (U * S - n * P)) ∧
    n * P * S ^ 2 ≤ z * (U * S ^ 2 - k * θ * P * (U * S - n * P)) := by
  have hS0 : 0 < S := by linarith
  have hQ : 0 < k * θ * P := by positivity
  have hUS : 0 < U * S - n * P := by
    have : 0 < k * θ * (U * S - n * P) := lt_of_lt_of_le hG hGb
    exact pos_of_mul_pos_right this (by positivity) |> fun h => by
      linarith only [this, mul_pos hk hθ, h]
  have hX : 0 < S / (θ * (k * P)) - 1 := by
    by_contra hc
    push Not at hc
    have h2 : G * (S / (θ * (k * P)) - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hG.le hc
    have h3 : S ^ 2 / z ≤ 1 / T := by
      rw [div_le_div_iff₀ hz hT]; rw [le_div_iff₀ (by positivity)] at hT1; linarith only [hT1]
    have h4 : 0 < n * (S ^ 2 / z - S) := by
      apply mul_pos hn
      rw [sub_pos, lt_div_iff₀ hz]; nlinarith only [hS, hz1]
    nlinarith only [h1, h2, h4, hn, h3]
  have hGX : G * (S / (θ * (k * P)) - 1)
      ≤ (U * S - n * P) * (S - k * θ * P) / P := by
    calc G * (S / (θ * (k * P)) - 1)
        ≤ (k * θ * (U * S - n * P)) * (S / (θ * (k * P)) - 1) :=
          mul_le_mul_of_nonneg_right hGb hX.le
      _ = _ := by field_simp
  have hmain : n * (1 / T - S) ≤ (U * S - n * P) * (S - k * θ * P) / P :=
    le_trans h1 hGX
  have hTT : 1 / (z / S ^ 2) ≤ 1 / T :=
    one_div_le_one_div_of_le hT hT1
  have ha : n * P * (S ^ 2 - z * (k * θ * P)) ≤ z * U * S * (S - k * θ * P) := by
    have h3 : n * (S ^ 2 / z - S) ≤ (U * S - n * P) * (S - k * θ * P) / P := by
      refine le_trans ?_ hmain
      have : S ^ 2 / z ≤ 1 / T := by simpa [one_div_div] using hTT
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right this S) hn.le
      linarith
    have h5 := mul_le_mul_of_nonneg_right h3 (mul_pos hz hP).le
    have e1 : n * (S ^ 2 / z - S) * (z * P) = n * P * S * (S - z) := by
      field_simp
    have e2 : (U * S - n * P) * (S - k * θ * P) / P * (z * P)
        = z * (U * S - n * P) * (S - k * θ * P) := by field_simp
    rw [e1, e2] at h5
    linarith only [h5]
  have hTT2 : 1 / (k * θ * z * P / (S ^ 2 * Y)) ≤ 1 / T :=
    one_div_le_one_div_of_le hT hT2
  have h3 : n * (S ^ 2 * Y / (k * θ * z * P) - S)
      ≤ (U * S - n * P) * (S - k * θ * P) / P := by
    refine le_trans ?_ hmain
    have : S ^ 2 * Y / (k * θ * z * P) ≤ 1 / T := by simpa [one_div_div] using hTT2
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right this S) hn.le
    linarith
  have h5 := mul_le_mul_of_nonneg_right h3 (mul_pos hz hQ).le
  have e1 : n * (S ^ 2 * Y / (k * θ * z * P) - S) * (z * (k * θ * P))
      = n * (S ^ 2 * Y - S * (k * θ * z * P)) := by
    field_simp
  have e2 : (U * S - n * P) * (S - k * θ * P) / P * (z * (k * θ * P))
      = z * k * θ * (U * S - n * P) * (S - k * θ * P) := by field_simp
  have h5' : n * (S ^ 2 * Y - S * (k * θ * z * P))
      ≤ z * k * θ * (U * S - n * P) * (S - k * θ * P) := by
    have e3 : z * (k * θ * P) = k * θ * z * P := by ring
    rw [e3] at e1 e2 h5
    rw [e1, e2] at h5; linarith
  refine ⟨by linarith only [h5', h5, e1, e2], ?_⟩
  linarith only [ha]

private lemma Fx_mul {k θ z : ℝ} (hθ1 : θ < 13 / 20) (hk0 : 0 < k) (hθ0 : 2 / 5 < θ)
    (hz0 : 0 ≤ z) :
    Fx k θ z * (U θ * S k θ z ^ 2) = U θ * S k θ z ^ 2
      - k * θ * P θ z * (U θ * S k θ z) + n k * k * θ * P θ z := by
  have hU := U_pos hθ1
  have hS : 0 < S k θ z := by rw [S_eq]; positivity
  unfold Fx; field_simp

private lemma P_le_one {θ z : ℝ} (hθ0 : 0 ≤ θ) (hz1 : z ≤ 1) : P θ z ≤ 1 := by
  rw [P_eq]; nlinarith [mul_nonneg hθ0 (sub_nonneg.2 hz1)]

private lemma P_pos {θ z : ℝ} (hθ1 : θ < 13 / 20) (hz0 : 0 ≤ z) (hθ0 : 0 ≤ θ) : 0 < P θ z := by
  rw [P_eq]; nlinarith [mul_nonneg hθ0 hz0]

/-- (6) in division-free form: the three entries. -/
private lemma wall_ext {k θ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ0 : 2 / 5 < θ)
    (hθ1 : θ < 13 / 20) (hz0 : 1 / 10 ≤ z) (hz1 : z < 1)
    (hG : 0 < G k θ z)
    (h1 : n k * (1 / T k θ z - S k θ z)
      ≤ G k θ z * (S k θ z / (θ * D k θ z) - 1)) :
    n k ≤ z * θ * Fx k θ z ∧ n k * (1 - n k * z) ≤ z * U θ * Fx k θ z ∧
      n k * P θ z ≤ z * U θ * Fx k θ z := by
  have hP : 0 < P θ z := P_pos hθ1 (by linarith) (by linarith)
  have hU := U_pos hθ1
  have hn := n_pos hk1
  have hS1 := S_pos hk0 hθ0 hz0
  have h1' : n k * (1 / T k θ z - S k θ z)
      ≤ G k θ z * (S k θ z / (θ * (k * P θ z)) - 1) := h1
  obtain ⟨hc1, hc3⟩ := core2 (n k) k θ z (U θ) (P θ z) (S k θ z) (Y k θ z) (G k θ z)
    (T k θ z) hk0 (by linarith) (by linarith) hn hU hP hS1 hz1 (Y_pos hk0 hθ1)
    (T_pos hk0 hθ0 hθ1 hz0) hG (G_le hk0 hk1 hθ0 hz0) (min_le_left _ _)
    (min_le_right _ _) h1'
  have hS0 : 0 < S k θ z := by linarith
  have hS2 : 0 < S k θ z ^ 2 := by positivity
  have hUS2 : 0 < U θ * S k θ z ^ 2 := by positivity
  have hFx := Fx_mul hθ1 hk0 hθ0 (show 0 ≤ z by linarith)
  have hP1 := P_le_one (show 0 ≤ θ by linarith) hz1.le
  have hQ : 0 ≤ n k * (k * θ * P θ z) := by positivity
  have hFn : U θ * S k θ z ^ 2 - k * θ * P θ z * (U θ * S k θ z - n k * P θ z)
      ≤ Fx k θ z * (U θ * S k θ z ^ 2) := by
    rw [hFx]; linarith only [mul_le_mul_of_nonneg_left hP1 hQ, hP1, hQ]
  have hkθ : 0 < k * θ := by positivity
  have a2 : z * (k * θ) * (U θ * S k θ z ^ 2 - k * θ * P θ z * (U θ * S k θ z - n k * P θ z))
      ≤ z * (k * θ) * (Fx k θ z * (U θ * S k θ z ^ 2)) :=
    mul_le_mul_of_nonneg_left hFn (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · have a1 : n k * S k θ z ^ 2 * (k * U θ) ≤ n k * S k θ z ^ 2 * Y k θ z :=
      mul_le_mul_of_nonneg_left (Y_ge_d k θ z) (by positivity)
    have a3 : k * (n k * (U θ * S k θ z ^ 2)) ≤ k * ((z * θ * Fx k θ z) * (U θ * S k θ z ^ 2)) := by
      linarith only [a1, a2, hc1]
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_left a3 hk0) hUS2
  · have hYB := Y_ge_B hk0 hk1 hθ0 hθ1 hz1 (show 1 / 10 ≤ z from hz0)
    have a1 : n k * S k θ z ^ 2 * (k * (θ * (1 - n k * z))) ≤ n k * S k θ z ^ 2 * Y k θ z :=
      mul_le_mul_of_nonneg_left hYB (by positivity)
    have a3 : (k * θ) * (n k * (1 - n k * z) * S k θ z ^ 2)
        ≤ (k * θ) * ((z * U θ * Fx k θ z) * S k θ z ^ 2) := by
      linarith only [a1, a2, hc1]
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_left a3 hkθ) hS2
  · have a3 : (n k * P θ z) * S k θ z ^ 2 ≤ (z * U θ * Fx k θ z) * S k θ z ^ 2 := by
      nlinarith only [hc3, hFn, mul_le_mul_of_nonneg_left hFn (show 0 ≤ z by linarith), hk0, hk1,
        hz0]
    exact le_of_mul_le_mul_right a3 hS2

private lemma Fx_ge {k θ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ0 : 2 / 5 < θ) (hθ1 : θ < 13 / 20)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : 3 / 5 ≤ Fx k θ z := by
  have hU := U_pos hθ1
  have hn := n_pos hk1
  have hS : 0 < S k θ z := by rw [S_eq]; positivity
  have hP : 0 < P θ z := P_pos hθ1 hz0 (by linarith)
  have h3 : 0 ≤ n k * k * θ * P θ z / (U θ * S k θ z ^ 2) := by positivity
  have h2 : k * θ * P θ z / S k θ z ≤ 2 / 5 := by
    rw [div_le_iff₀ hS, P_eq, S_eq]
    have e1 : 5 - 5 * θ + (5 * θ - 2) * z ≤ 3 := by
      nlinarith only [mul_nonneg (show 0 ≤ 5 * θ - 2 by linarith) (sub_nonneg.2 hz1), hθ0, hz1]
    have e2 : k * θ ≤ 13 / 20 := by nlinarith only [hk1, hk0, hθ1]
    have e3 : 0 ≤ k * θ := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left e1 e3, hk0, hk1, e2, e1, e3]
  unfold Fx; linarith

private lemma Fx_eq {k θ z : ℝ} (hk0 : 0 < k) (hθ0 : 2 / 5 < θ) (hθ1 : θ < 13 / 20) (hz0 : 0 ≤ z) :
    θ * Fx k θ z = θ - k * (θ ^ 2 * (1 - θ + θ * z) / (1 + k * θ * z))
      + (1 - k) * k * ((θ / (1 + k * θ * z)) ^ 2 * ((1 - θ + θ * z) / (1 - θ))) := by
  have hU : 1 - θ ≠ 0 := by linarith
  have hS : 1 + k * θ * z ≠ 0 := by
    have : 0 < 1 + k * θ * z := by positivity
    exact this.ne'
  unfold Fx; rw [P_eq, S_eq, n_eq, U_eq]; field_simp

private lemma ineqQ {k θ₁ θ₂ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ₁ : 2 / 5 < θ₁) (h12 : θ₁ ≤ θ₂)
    (hθ₂ : θ₂ < 13 / 20) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    k * ((1 - θ₁ + θ₁ * z) * (θ₁ + θ₂ + k * z * θ₁ * θ₂))
      ≤ (1 + k * θ₁ * z) * (1 + k * θ₂ * z) := by
  have e : (1 + k * θ₁ * z) * (1 + k * θ₂ * z)
      - k * ((1 - θ₁ + θ₁ * z) * (θ₁ + θ₂ + k * z * θ₁ * θ₂))
      = 1 - k * (1 - z) * (1 - θ₁) * (θ₁ + θ₂)
        - k ^ 2 * (z * (1 - z)) * (1 - θ₁) * (θ₁ * θ₂) := by ring
  have h1 : k * (1 - z) ≤ 1 := by nlinarith only [hk1, hk0, hz0]
  have h1' : 0 ≤ k * (1 - z) := mul_nonneg hk0.le (sub_nonneg.2 hz1)
  have u : k * (1 - z) * (1 - θ₁) ≤ 3 / 5 := by nlinarith only [hk0, hk1, hz0, hθ₁, h1']
  have u0 : 0 ≤ k * (1 - z) * (1 - θ₁) := mul_nonneg h1' (by linarith)
  have hA : k * (1 - z) * (1 - θ₁) * (θ₁ + θ₂) ≤ 3 / 5 * (13 / 10) := by
    apply mul_le_mul u (by linarith) (by linarith) (by norm_num)
  have hz : z * (1 - z) ≤ 1 / 4 := by nlinarith only [sq_nonneg (z - 1 / 2)]
  have hz' : 0 ≤ z * (1 - z) := mul_nonneg hz0 (sub_nonneg.2 hz1)
  have hk2 : k ^ 2 ≤ 1 := by nlinarith only [hk1, hk0]
  have hθθ : θ₁ * θ₂ ≤ 1 / 2 := by nlinarith only [h12, hθ₂, hk0, hk1, hθ₁]
  have hB : k ^ 2 * (z * (1 - z)) * (1 - θ₁) * (θ₁ * θ₂) ≤ 1 * (1 / 4) * (3 / 5) * (1 / 2) := by
    have u1 : 1 - θ₁ ≤ 3 / 5 := by linarith
    have := hk2; have := hz; have := hθθ
    have : 0 ≤ θ₁ * θ₂ := by nlinarith only [h12, hk0, hk1, hθ₁]
    have : 0 ≤ k ^ 2 := by positivity
    have : 0 ≤ 1 - θ₁ := by linarith
    gcongr
  nlinarith only [hk0, hk1, hA, hB]

private lemma H_mono {k θ₁ θ₂ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ₁ : 2 / 5 < θ₁) (h12 : θ₁ ≤ θ₂)
    (hθ₂ : θ₂ < 13 / 20) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    θ₁ * Fx k θ₁ z ≤ θ₂ * Fx k θ₂ z := by
  have hθ₂0 : 2 / 5 < θ₂ := by linarith
  have hθ₁1 : θ₁ < 13 / 20 := by linarith
  rw [Fx_eq hk0 hθ₁ hθ₁1 hz0, Fx_eq hk0 hθ₂0 hθ₂ hz0]
  have hS₁ : 0 < 1 + k * θ₁ * z := by have : 0 < θ₁ := by linarith
                                      positivity
  have hS₂ : 0 < 1 + k * θ₂ * z := by have : 0 < θ₂ := by linarith
                                      positivity
  have hU₁ : 0 < 1 - θ₁ := by linarith
  have hU₂ : 0 < 1 - θ₂ := by linarith
  have hP : 1 - θ₂ + θ₂ * z ≤ 1 - θ₁ + θ₁ * z := by
    linarith only [mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 hz1), h12, hz1]
  have hP₂ : 0 ≤ 1 - θ₂ + θ₂ * z := by nlinarith only [mul_nonneg (show 0 ≤ θ₂ by linarith) hz0, hk0, hk1, hθ₂, hθ₁, h12, hz0]
  have hP₁ : 0 ≤ 1 - θ₁ + θ₁ * z := le_trans hP₂ hP
  have t1 : k * (θ₂ ^ 2 * (1 - θ₂ + θ₂ * z) / (1 + k * θ₂ * z))
      - k * (θ₁ ^ 2 * (1 - θ₁ + θ₁ * z) / (1 + k * θ₁ * z)) ≤ θ₂ - θ₁ := by
    have key : k * (θ₂ ^ 2 * (1 - θ₂ + θ₂ * z) / (1 + k * θ₂ * z))
        - k * (θ₁ ^ 2 * (1 - θ₁ + θ₁ * z) / (1 + k * θ₁ * z))
        = k * (θ₂ ^ 2 * (1 - θ₂ + θ₂ * z) * (1 + k * θ₁ * z)
          - θ₁ ^ 2 * (1 - θ₁ + θ₁ * z) * (1 + k * θ₂ * z))
          / ((1 + k * θ₂ * z) * (1 + k * θ₁ * z)) := by
      field_simp
    rw [key, div_le_iff₀ (by positivity)]
    have hQ := ineqQ hk0 hk1 hθ₁ h12 hθ₂ hz0 hz1
    have hA := mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 hQ)
    have hB : 0 ≤ k * θ₂ ^ 2 * (1 + k * θ₁ * z) * ((1 - θ₁ + θ₁ * z) - (1 - θ₂ + θ₂ * z)) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hP)
    linarith only [hA, hB]
  have a : θ₁ / (1 + k * θ₁ * z) ≤ θ₂ / (1 + k * θ₂ * z) := by
    rw [div_le_div_iff₀ hS₁ hS₂]; linarith only [h12]
  have b : (1 - θ₁ + θ₁ * z) / (1 - θ₁) ≤ (1 - θ₂ + θ₂ * z) / (1 - θ₂) := by
    rw [div_le_div_iff₀ hU₁ hU₂]
    linarith only [mul_nonneg hz0 (sub_nonneg.2 h12), hz0, h12]
  have t2 : (θ₁ / (1 + k * θ₁ * z)) ^ 2 * ((1 - θ₁ + θ₁ * z) / (1 - θ₁))
      ≤ (θ₂ / (1 + k * θ₂ * z)) ^ 2 * ((1 - θ₂ + θ₂ * z) / (1 - θ₂)) :=
    mul_le_mul (pow_le_pow_left₀ (by have : 0 < θ₁ := by linarith
                                     positivity) a 2) b
      (by positivity) (by have : 0 < θ₂ := by linarith
                          positivity)
  have hnk : 0 ≤ (1 - k) * k := mul_nonneg (by linarith) hk0.le
  linarith only [mul_le_mul_of_nonneg_left t2 hnk, t1, t2, hnk]

private lemma UF_eq {k θ z : ℝ} (hk0 : 0 < k) (hθ0 : 2 / 5 < θ) (hθ1 : θ < 13 / 20) (hz0 : 0 ≤ z) :
    (1 - θ) * Fx k θ z = (1 - θ + θ * z) * Wr k θ z := by
  have hU : 1 - θ ≠ 0 := by linarith
  have hP : 1 - θ + θ * z ≠ 0 := by
    have := P_pos hθ1 hz0 (by linarith : 0 ≤ θ); rw [P_eq] at this; exact this.ne'
  have hS : 1 + k * θ * z ≠ 0 := by
    have : 0 < 1 + k * θ * z := by positivity
    exact this.ne'
  unfold Fx Wr; rw [P_eq, S_eq, n_eq, U_eq]; field_simp; try ring

private lemma W_step {k θ₁ θ₂ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ₁ : 2 / 5 < θ₁) (h12 : θ₁ ≤ θ₂)
    (hθ₂ : θ₂ < 13 / 20) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Wr k θ₂ z ≤ Wr k θ₁ z
      + (θ₂ - θ₁) * (7 / 10 - z / ((1 - θ₁ + θ₁ * z) * (1 - θ₂ + θ₂ * z))) := by
  have hθ₂0 : 2 / 5 < θ₂ := by linarith
  have hS₁ : 0 < 1 + k * θ₁ * z := by have : 0 < θ₁ := by linarith
                                      positivity
  have hS₂ : 0 < 1 + k * θ₂ * z := by have : 0 < θ₂ := by linarith
                                      positivity
  have hP₁ : 0 < 1 - θ₁ + θ₁ * z := by
    have := P_pos (show θ₁ < 13 / 20 by linarith) hz0 (by linarith : 0 ≤ θ₁)
    rwa [P_eq] at this
  have hP₂ : 0 < 1 - θ₂ + θ₂ * z := by
    have := P_pos hθ₂ hz0 (by linarith : 0 ≤ θ₂)
    rwa [P_eq] at this
  have hΔ : 0 ≤ θ₂ - θ₁ := sub_nonneg.2 h12
  have hd1 : (1 - θ₂) / (1 - θ₂ + θ₂ * z) - (1 - θ₁) / (1 - θ₁ + θ₁ * z)
      = -((θ₂ - θ₁) * (z / ((1 - θ₁ + θ₁ * z) * (1 - θ₂ + θ₂ * z)))) := by
    rw [div_sub_div _ _ hP₂.ne' hP₁.ne']
    ring
  have hd2 : θ₁ * (1 - θ₁) / (1 + k * θ₁ * z) - θ₂ * (1 - θ₂) / (1 + k * θ₂ * z)
      = (θ₂ - θ₁) * ((θ₁ + θ₂ - 1 + k * z * θ₁ * θ₂)
          / ((1 + k * θ₁ * z) * (1 + k * θ₂ * z))) := by
    have := hS₁.ne'; have := hS₂.ne'
    field_simp; ring
  have hq : (θ₁ + θ₂ - 1 + k * z * θ₁ * θ₂) / ((1 + k * θ₁ * z) * (1 + k * θ₂ * z)) ≤ 11 / 20 := by
    rw [div_le_iff₀ (by positivity)]
    have hX : 0 ≤ k * z := mul_nonneg hk0.le hz0
    have c1 : 0 ≤ 11 / 20 * (θ₁ + θ₂) - θ₁ * θ₂ := by nlinarith only [h12, hk0, hk1, hθ₁, hθ₂]
    nlinarith only [mul_nonneg hX c1,
      mul_nonneg (mul_nonneg hX hX) (mul_nonneg (show 0 ≤ θ₁ by linarith) (show 0 ≤ θ₂ by linarith)),
      hk0, hk1, h12, hθ₂, hX, c1, hθ₁]
  have hd3 : θ₂ / (1 + k * θ₂ * z) ^ 2 ≤ θ₂ / (1 + k * θ₁ * z) ^ 2 := by
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    have : k * θ₁ * z ≤ k * θ₂ * z := by
      have := mul_le_mul_of_nonneg_left h12 hk0.le
      exact mul_le_mul_of_nonneg_right this hz0
    nlinarith only [mul_nonneg (mul_nonneg hk0.le (show 0 ≤ θ₁ by linarith)) hz0, hk0, hk1, hS₁,
      this, hS₂]
  have hS1 : 1 ≤ (1 + k * θ₁ * z) ^ 2 := by
    have : 0 ≤ k * θ₁ * z := by have : 0 < θ₁ := by linarith
                                positivity
    nlinarith only [this, hS₁]
  have hd4 : (θ₂ - θ₁) / (1 + k * θ₁ * z) ^ 2 ≤ θ₂ - θ₁ := div_le_self hΔ hS1
  have hd5 : θ₂ / (1 + k * θ₁ * z) ^ 2 - θ₁ / (1 + k * θ₁ * z) ^ 2
      = (θ₂ - θ₁) / (1 + k * θ₁ * z) ^ 2 := by ring
  have hnk : 0 ≤ (1 - k) * k := mul_nonneg (by linarith) hk0.le
  have e : Wr k θ₂ z - Wr k θ₁ z
      = ((1 - θ₂) / (1 - θ₂ + θ₂ * z) - (1 - θ₁) / (1 - θ₁ + θ₁ * z))
        + k * (θ₁ * (1 - θ₁) / (1 + k * θ₁ * z) - θ₂ * (1 - θ₂) / (1 + k * θ₂ * z))
        + (1 - k) * k * (θ₂ / (1 + k * θ₂ * z) ^ 2 - θ₁ / (1 + k * θ₁ * z) ^ 2) := by
    unfold Wr; ring
  have f1 : k * ((θ₂ - θ₁) * ((θ₁ + θ₂ - 1 + k * z * θ₁ * θ₂)
          / ((1 + k * θ₁ * z) * (1 + k * θ₂ * z)))) ≤ k * ((θ₂ - θ₁) * (11 / 20)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hΔ) hk0.le
  have f2 : (1 - k) * k * (θ₂ / (1 + k * θ₂ * z) ^ 2 - θ₁ / (1 + k * θ₁ * z) ^ 2)
      ≤ (1 - k) * k * (θ₂ - θ₁) := by
    apply mul_le_mul_of_nonneg_left _ hnk
    linarith
  have f3 : k * (11 / 20) + (1 - k) * k ≤ 7 / 10 := by nlinarith only [sq_nonneg (k - 31 / 40), hk0, hk1]
  rw [hd1] at e
  rw [hd2] at e
  nlinarith only [mul_le_mul_of_nonneg_left f3 hΔ, e, f1, f2, f3, hΔ]

private lemma W_anti {k θ₁ θ₂ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ₁ : 2 / 5 < θ₁) (h12 : θ₁ ≤ θ₂)
    (hθ₂ : θ₂ < 13 / 20) (hz0 : 16 / 25 ≤ z) (hz1 : z ≤ 1) :
    Wr k θ₂ z ≤ Wr k θ₁ z := by
  have hw := W_step hk0 hk1 hθ₁ h12 hθ₂ (by linarith) hz1
  have hP₁ : 0 < 1 - θ₁ + θ₁ * z := by
    have := P_pos (z := z) (show θ₁ < 13 / 20 by linarith) (by linarith) (by linarith : 0 ≤ θ₁)
    rwa [P_eq] at this
  have hP₂ : 0 < 1 - θ₂ + θ₂ * z := by
    have := P_pos (z := z) hθ₂ (by linarith) (by linarith : 0 ≤ θ₂)
    rwa [P_eq] at this
  have h7 : 7 / 10 ≤ z / ((1 - θ₁ + θ₁ * z) * (1 - θ₂ + θ₂ * z)) := by
    rw [le_div_iff₀ (by positivity)]
    have a1 : 1 - θ₁ + θ₁ * z ≤ 3 / 5 + 2 / 5 * z := by nlinarith only [hk0, hk1, hθ₁, hz1]
    have a2 : 1 - θ₂ + θ₂ * z ≤ 3 / 5 + 2 / 5 * z := by nlinarith only [a1, hk0, hk1, h12, hz1]
    have := mul_le_mul a1 a2 hP₂.le (by linarith)
    nlinarith only [hk0, hz0, this, hk1, hz1]
  nlinarith only [mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 h7), hw, h12, h7]

private lemma V_mono {k θ₁ θ₂ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ₁ : 2 / 5 < θ₁) (h12 : θ₁ ≤ θ₂)
    (hθ₂ : θ₂ < 13 / 20) (hz0 : 1 / 10 ≤ z) (hz1 : z ≤ 1) :
    (1 - θ₂) * Fx k θ₂ z ≤ (1 - θ₁) * Fx k θ₁ z := by
  have hθ₂0 : 2 / 5 < θ₂ := by linarith
  have hθ₁1 : θ₁ < 13 / 20 := by linarith
  have hz : 0 ≤ z := by linarith
  rw [UF_eq hk0 hθ₁ hθ₁1 hz, UF_eq hk0 hθ₂0 hθ₂ hz]
  have hw := W_step hk0 hk1 hθ₁ h12 hθ₂ hz hz1
  have hF := Fx_ge hk0 hk1 hθ₁ hθ₁1 hz hz1
  have hP₁ : 0 < 1 - θ₁ + θ₁ * z := by
    have := P_pos hθ₁1 hz (by linarith : 0 ≤ θ₁); rwa [P_eq] at this
  have hP₂ : 0 < 1 - θ₂ + θ₂ * z := by
    have := P_pos hθ₂ hz (by linarith : 0 ≤ θ₂); rwa [P_eq] at this
  have hΔ : 0 ≤ θ₂ - θ₁ := sub_nonneg.2 h12
  have hW1 : Wr k θ₁ z = (1 - θ₁) * Fx k θ₁ z / (1 - θ₁ + θ₁ * z) := by
    rw [eq_div_iff hP₁.ne']
    have := UF_eq hk0 hθ₁ hθ₁1 hz
    linarith
  have hW1' : 3 / 5 * ((1 - θ₁) / (1 - θ₁ + θ₁ * z)) ≤ Wr k θ₁ z := by
    rw [hW1, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hP₁.le
    nlinarith only [hF, hk0, hk1, h12, hθ₂]
  have h1 := mul_le_mul_of_nonneg_left hw hP₂.le
  have h2 : (1 - θ₂ + θ₂ * z) * (Wr k θ₁ z + (θ₂ - θ₁) *
      (7 / 10 - z / ((1 - θ₁ + θ₁ * z) * (1 - θ₂ + θ₂ * z))))
      = (1 - θ₂ + θ₂ * z) * Wr k θ₁ z
        + (θ₂ - θ₁) * (7 / 10 * (1 - θ₂ + θ₂ * z) - z / (1 - θ₁ + θ₁ * z)) := by
    field_simp
  have h3 : 7 / 10 * (1 - θ₂ + θ₂ * z) ≤ z / (1 - θ₁ + θ₁ * z)
      + (1 - z) * (3 / 5 * ((1 - θ₁) / (1 - θ₁ + θ₁ * z))) := by
    have : z / (1 - θ₁ + θ₁ * z) + (1 - z) * (3 / 5 * ((1 - θ₁) / (1 - θ₁ + θ₁ * z)))
        = (z + 3 / 5 * (1 - z) * (1 - θ₁)) / (1 - θ₁ + θ₁ * z) := by
      field_simp
    rw [this, le_div_iff₀ hP₁]
    have hPP : 1 - θ₂ + θ₂ * z ≤ 1 - θ₁ + θ₁ * z := by
      linarith only [mul_nonneg hΔ (sub_nonneg.2 hz1), hΔ, hz1]
    have hP2 : 0 ≤ 1 - θ₂ + θ₂ * z := hP₂.le
    have := mul_le_mul_of_nonneg_right hPP hP₁.le
    nlinarith only [mul_nonneg hz (sub_nonneg.2 hz1),
      mul_nonneg (sub_nonneg.2 hz1) (sub_nonneg.2 hθ₁.le),
      mul_nonneg hz (show 0 ≤ θ₁ - 2 / 5 by linarith),
      mul_nonneg (show 0 ≤ z - 1/10 by linarith) (show 0 ≤ θ₁ - 2/5 by linarith), hz1, hPP, hθ₁,
      hz0, this, hP₁]
  have h4 : (1 - z) * (3 / 5 * ((1 - θ₁) / (1 - θ₁ + θ₁ * z))) ≤ (1 - z) * Wr k θ₁ z :=
    mul_le_mul_of_nonneg_left hW1' (sub_nonneg.2 hz1)
  have h5 : (θ₂ - θ₁) * (7 / 10 * (1 - θ₂ + θ₂ * z) - z / (1 - θ₁ + θ₁ * z))
      ≤ (θ₂ - θ₁) * ((1 - z) * Wr k θ₁ z) :=
    mul_le_mul_of_nonneg_left (by linarith) hΔ
  nlinarith only [h1, h2, h5]

private lemma mon_nn (s d : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d) (a b : ℕ) : 0 ≤ s ^ a * d ^ b := by positivity

private lemma mon_up (s d S h : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d) (hsS : s ≤ S) (hdh : d ≤ h) (a b : ℕ) :
    s ^ (a + 1) * d ^ b ≤ S ^ a * h ^ b * s := by
  have h1 : s ^ a ≤ S ^ a := pow_le_pow_left₀ hs hsS a
  have h2 : d ^ b ≤ h ^ b := pow_le_pow_left₀ hd hdh b
  have hS : 0 ≤ S := hs.trans hsS
  calc s ^ (a + 1) * d ^ b = s * (s ^ a * d ^ b) := by ring
    _ ≤ s * (S ^ a * h ^ b) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) hs
    _ = S ^ a * h ^ b * s := by ring

private lemma mon_up0 (d h : ℝ) (hd : 0 ≤ d) (hdh : d ≤ h) (b : ℕ) : d ^ (b + 1) ≤ h ^ b * d := by
  have h2 : d ^ b ≤ h ^ b := pow_le_pow_left₀ hd hdh b
  calc d ^ (b + 1) = d * d ^ b := by ring
    _ ≤ d * h ^ b := mul_le_mul_of_nonneg_left h2 hd
    _ = h ^ b * d := by ring

private lemma piece1_0 (n z : ℝ) (hz : (1/10) ≤ z) (hzh : z ≤ (1/5))
    (hn : 44/100*z ≤ n) (hn1 : n ≤ 38 / 100) : 0 < Pn n z := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 ≤ d ∧ z = (1/10) + d := ⟨z - (1/10), by linarith, by ring⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ n = 44/100*((1/10) + d) + s :=
    ⟨n - (44/100*((1/10) + d)), by linarith, by ring⟩
  have hdh : d ≤ (1/10) := by linarith
  have hsS : s ≤ (42/125) := by nlinarith only [hd, hn1]
  unfold Pn
  linarith [mon_up0 d (1/10) hd hdh 1, mon_nn s d hs hd 1 1, mon_up0 d (1/10) hd hdh 2, mon_up s d (42/125) (1/10) hs hd hsS hdh 0 2, mon_nn s d hs hd 0 4, mon_up s d (42/125) (1/10) hs hd hsS hdh 0 3, mon_up s d (42/125) (1/10) hs hd hsS hdh 1 0, mon_up s d (42/125) (1/10) hs hd hsS hdh 1 1, mon_up s d (42/125) (1/10) hs hd hsS hdh 1 2, mon_nn s d hs hd 0 5, mon_nn s d hs hd 1 4, mon_nn s d hs hd 2 3, mon_up0 d (1/10) hd hdh 5, mon_nn s d hs hd 1 5, mon_nn s d hs hd 2 4, mon_nn s d hs hd 3 0, mon_nn s d hs hd 3 1, mon_nn s d hs hd 3 2, mon_up s d (42/125) (1/10) hs hd hsS hdh 2 3, mon_up0 d (1/10) hd hdh 6, mon_up s d (42/125) (1/10) hs hd hsS hdh 0 6, mon_up s d (42/125) (1/10) hs hd hsS hdh 1 5, mon_up s d (42/125) (1/10) hs hd hsS hdh 2 4, mon_up0 d (1/10) hd hdh 7, mon_up s d (42/125) (1/10) hs hd hsS hdh 0 7, mon_up s d (42/125) (1/10) hs hd hsS hdh 1 6, mon_up s d (42/125) (1/10) hs hd hsS hdh 2 5, mon_up s d (42/125) (1/10) hs hd hsS hdh 3 0, mon_up s d (42/125) (1/10) hs hd hsS hdh 3 1, mon_up s d (42/125) (1/10) hs hd hsS hdh 3 2, mon_up s d (42/125) (1/10) hs hd hsS hdh 3 3, mon_nn s d hs hd 4 4, mon_nn s d hs hd 0 9, mon_nn s d hs hd 1 8, mon_nn s d hs hd 2 7, mon_nn s d hs hd 3 6, mon_nn s d hs hd 4 5, mon_nn s d hs hd 0 10, mon_nn s d hs hd 1 9, mon_nn s d hs hd 2 8, mon_nn s d hs hd 3 7, mon_nn s d hs hd 4 6, mon_nn s d hs hd 5 0, mon_nn s d hs hd 5 1, mon_nn s d hs hd 5 2, mon_nn s d hs hd 5 3, mon_nn s d hs hd 5 4, mon_up s d (42/125) (1/10) hs hd hsS hdh 4 5, mon_up0 d (1/10) hd hdh 10, mon_up s d (42/125) (1/10) hs hd hsS hdh 0 10, mon_up s d (42/125) (1/10) hs hd hsS hdh 1 9, mon_up s d (42/125) (1/10) hs hd hsS hdh 2 8, mon_up s d (42/125) (1/10) hs hd hsS hdh 3 7, mon_up s d (42/125) (1/10) hs hd hsS hdh 4 6, mon_up s d (42/125) (1/10) hs hd hsS hdh 5 0, mon_up s d (42/125) (1/10) hs hd hsS hdh 5 1, mon_up s d (42/125) (1/10) hs hd hsS hdh 5 2, mon_up s d (42/125) (1/10) hs hd hsS hdh 5 3, mon_up s d (42/125) (1/10) hs hd hsS hdh 5 4, mon_up s d (42/125) (1/10) hs hd hsS hdh 5 5]
private lemma num1 (n z : ℝ) (hz0 : (1/10) ≤ z) (hz1 : z ≤ (1/5))
    (hn : 44/100*z ≤ n) (hn1 : n ≤ 38 / 100) : 0 < Pn n z := by
  exact piece1_0 n z (by linarith) hz1 hn hn1

private lemma piece2_0 (n z : ℝ) (hz : (1/5) ≤ z) (hzh : z ≤ (1/2))
    (hn : 46/100*z ≤ n) (hn1 : n ≤ 38 / 100) : 0 < Pn n z := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 ≤ d ∧ z = (1/5) + d := ⟨z - (1/5), by linarith, by ring⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ n = 46/100*((1/5) + d) + s :=
    ⟨n - (46/100*((1/5) + d)), by linarith, by ring⟩
  have hdh : d ≤ (3/10) := by linarith
  have hsS : s ≤ (36/125) := by nlinarith only [hd, hn1]
  unfold Pn
  linarith [mon_up0 d (3/10) hd hdh 1, mon_up s d (36/125) (3/10) hs hd hsS hdh 0 1, mon_up0 d (3/10) hd hdh 2, mon_up s d (36/125) (3/10) hs hd hsS hdh 0 2, mon_nn s d hs hd 0 4, mon_nn s d hs hd 1 3, mon_up s d (36/125) (3/10) hs hd hsS hdh 1 0, mon_up s d (36/125) (3/10) hs hd hsS hdh 1 1, mon_nn s d hs hd 2 2, mon_nn s d hs hd 0 5, mon_nn s d hs hd 1 4, mon_nn s d hs hd 2 3, mon_up0 d (3/10) hd hdh 5, mon_up s d (36/125) (3/10) hs hd hsS hdh 0 5, mon_up s d (36/125) (3/10) hs hd hsS hdh 1 4, mon_nn s d hs hd 3 0, mon_nn s d hs hd 3 1, mon_nn s d hs hd 3 2, mon_up s d (36/125) (3/10) hs hd hsS hdh 2 3, mon_up0 d (3/10) hd hdh 6, mon_up s d (36/125) (3/10) hs hd hsS hdh 0 6, mon_up s d (36/125) (3/10) hs hd hsS hdh 1 5, mon_up s d (36/125) (3/10) hs hd hsS hdh 2 4, mon_nn s d hs hd 0 8, mon_nn s d hs hd 1 7, mon_nn s d hs hd 2 6, mon_nn s d hs hd 3 5, mon_up s d (36/125) (3/10) hs hd hsS hdh 3 0, mon_up s d (36/125) (3/10) hs hd hsS hdh 3 1, mon_up s d (36/125) (3/10) hs hd hsS hdh 3 2, mon_up s d (36/125) (3/10) hs hd hsS hdh 3 3, mon_nn s d hs hd 4 4, mon_nn s d hs hd 0 9, mon_nn s d hs hd 1 8, mon_nn s d hs hd 2 7, mon_nn s d hs hd 3 6, mon_nn s d hs hd 4 5, mon_up0 d (3/10) hd hdh 9, mon_up s d (36/125) (3/10) hs hd hsS hdh 0 9, mon_up s d (36/125) (3/10) hs hd hsS hdh 1 8, mon_up s d (36/125) (3/10) hs hd hsS hdh 2 7, mon_up s d (36/125) (3/10) hs hd hsS hdh 3 6, mon_nn s d hs hd 5 0, mon_nn s d hs hd 5 1, mon_nn s d hs hd 5 2, mon_nn s d hs hd 5 3, mon_nn s d hs hd 5 4, mon_up s d (36/125) (3/10) hs hd hsS hdh 4 5, mon_up0 d (3/10) hd hdh 10, mon_up s d (36/125) (3/10) hs hd hsS hdh 0 10, mon_up s d (36/125) (3/10) hs hd hsS hdh 1 9, mon_up s d (36/125) (3/10) hs hd hsS hdh 2 8, mon_up s d (36/125) (3/10) hs hd hsS hdh 3 7, mon_up s d (36/125) (3/10) hs hd hsS hdh 4 6, mon_up s d (36/125) (3/10) hs hd hsS hdh 5 0, mon_up s d (36/125) (3/10) hs hd hsS hdh 5 1, mon_up s d (36/125) (3/10) hs hd hsS hdh 5 2, mon_up s d (36/125) (3/10) hs hd hsS hdh 5 3, mon_up s d (36/125) (3/10) hs hd hsS hdh 5 4, mon_up s d (36/125) (3/10) hs hd hsS hdh 5 5]
private lemma num2 (n z : ℝ) (hz0 : (1/5) ≤ z) (hz1 : z ≤ (1/2))
    (hn : 46/100*z ≤ n) (hn1 : n ≤ 38 / 100) : 0 < Pn n z := by
  exact piece2_0 n z (by linarith) hz1 hn hn1

private lemma piece3_0 (n z : ℝ) (hz : (1/2) ≤ z) (hzh : z ≤ (16/25))
    (hn : (252/1000+4/10*z)*z ≤ n) (hn1 : n ≤ 38 / 100) : 0 < Pn n z := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 ≤ d ∧ z = (1/2) + d := ⟨z - (1/2), by linarith, by ring⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ n = (252/1000+4/10*((1/2) + d))*((1/2) + d) + s :=
    ⟨n - ((252/1000+4/10*((1/2) + d))*((1/2) + d)), by linarith, by ring⟩
  have hdh : d ≤ (7/50) := by linarith
  have hsS : s ≤ (77/500) := by nlinarith only [hd, hn1]
  unfold Pn
  linarith [mon_up0 d (7/50) hd hdh 1, mon_up0 d (7/50) hd hdh 2, mon_up s d (77/500) (7/50) hs hd hsS hdh 0 1, mon_nn s d hs hd 0 4, mon_up s d (77/500) (7/50) hs hd hsS hdh 0 2, mon_nn s d hs hd 0 5, mon_nn s d hs hd 1 3, mon_nn s d hs hd 0 6, mon_nn s d hs hd 1 4, mon_up s d (77/500) (7/50) hs hd hsS hdh 1 0, mon_up s d (77/500) (7/50) hs hd hsS hdh 1 1, mon_nn s d hs hd 2 2, mon_up0 d (7/50) hd hdh 6, mon_up s d (77/500) (7/50) hs hd hsS hdh 0 5, mon_nn s d hs hd 2 3, mon_up0 d (7/50) hd hdh 7, mon_up s d (77/500) (7/50) hs hd hsS hdh 0 6, mon_up s d (77/500) (7/50) hs hd hsS hdh 1 4, mon_nn s d hs hd 0 9, mon_up s d (77/500) (7/50) hs hd hsS hdh 0 7, mon_up s d (77/500) (7/50) hs hd hsS hdh 1 5, mon_nn s d hs hd 3 0, mon_nn s d hs hd 3 1, mon_up s d (77/500) (7/50) hs hd hsS hdh 2 2, mon_up s d (77/500) (7/50) hs hd hsS hdh 2 3, mon_nn s d hs hd 0 10, mon_nn s d hs hd 1 8, mon_nn s d hs hd 2 6, mon_up s d (77/500) (7/50) hs hd hsS hdh 2 4, mon_nn s d hs hd 0 11, mon_nn s d hs hd 1 9, mon_nn s d hs hd 2 7, mon_nn s d hs hd 3 5, mon_up0 d (7/50) hd hdh 11, mon_nn s d hs hd 1 10, mon_nn s d hs hd 2 8, mon_nn s d hs hd 3 6, mon_up s d (77/500) (7/50) hs hd hsS hdh 3 0, mon_up s d (77/500) (7/50) hs hd hsS hdh 3 1, mon_up s d (77/500) (7/50) hs hd hsS hdh 3 2, mon_nn s d hs hd 4 3, mon_nn s d hs hd 4 4, mon_up0 d (7/50) hd hdh 12, mon_up s d (77/500) (7/50) hs hd hsS hdh 0 11, mon_up s d (77/500) (7/50) hs hd hsS hdh 1 9, mon_nn s d hs hd 3 7, mon_nn s d hs hd 4 5, mon_up0 d (7/50) hd hdh 13, mon_up s d (77/500) (7/50) hs hd hsS hdh 0 12, mon_up s d (77/500) (7/50) hs hd hsS hdh 1 10, mon_up s d (77/500) (7/50) hs hd hsS hdh 2 8, mon_up s d (77/500) (7/50) hs hd hsS hdh 3 6, mon_up0 d (7/50) hd hdh 14, mon_up s d (77/500) (7/50) hs hd hsS hdh 0 13, mon_up s d (77/500) (7/50) hs hd hsS hdh 1 11, mon_up s d (77/500) (7/50) hs hd hsS hdh 2 9, mon_up s d (77/500) (7/50) hs hd hsS hdh 3 7, mon_nn s d hs hd 5 0, mon_nn s d hs hd 5 1, mon_nn s d hs hd 5 2, mon_nn s d hs hd 5 3, mon_up s d (77/500) (7/50) hs hd hsS hdh 4 4, mon_up s d (77/500) (7/50) hs hd hsS hdh 4 5, mon_up0 d (7/50) hd hdh 15, mon_up s d (77/500) (7/50) hs hd hsS hdh 0 14, mon_up s d (77/500) (7/50) hs hd hsS hdh 1 12, mon_up s d (77/500) (7/50) hs hd hsS hdh 2 10, mon_up s d (77/500) (7/50) hs hd hsS hdh 3 8, mon_up s d (77/500) (7/50) hs hd hsS hdh 4 6, mon_up0 d (7/50) hd hdh 16, mon_up s d (77/500) (7/50) hs hd hsS hdh 0 15, mon_up s d (77/500) (7/50) hs hd hsS hdh 1 13, mon_up s d (77/500) (7/50) hs hd hsS hdh 2 11, mon_up s d (77/500) (7/50) hs hd hsS hdh 3 9, mon_up s d (77/500) (7/50) hs hd hsS hdh 4 7, mon_up s d (77/500) (7/50) hs hd hsS hdh 5 0, mon_up s d (77/500) (7/50) hs hd hsS hdh 5 1, mon_up s d (77/500) (7/50) hs hd hsS hdh 5 2, mon_up s d (77/500) (7/50) hs hd hsS hdh 5 3, mon_up s d (77/500) (7/50) hs hd hsS hdh 5 4, mon_up s d (77/500) (7/50) hs hd hsS hdh 5 5]
private lemma num3 (n z : ℝ) (hz0 : (1/2) ≤ z) (hz1 : z ≤ (16/25))
    (hn : (252/1000+4/10*z)*z ≤ n) (hn1 : n ≤ 38 / 100) : 0 < Pn n z := by
  exact piece3_0 n z (by linarith) hz1 hn hn1

private lemma piece4_0 (n z : ℝ) (hz : (4/5) ≤ z) (hzh : z ≤ (87/100))
    (hn : 508/1000*z^2 ≤ n) (hn1 : n ≤ 38 / 100) : 0 < Pn4 n z := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 ≤ d ∧ z = (4/5) + d := ⟨z - (4/5), by linarith, by ring⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ n = 508/1000*((4/5) + d)^2 + s :=
    ⟨n - (508/1000*((4/5) + d)^2), by linarith, by ring⟩
  have hdh : d ≤ (7/100) := by linarith
  have hsS : s ≤ (343/6250) := by nlinarith only [hd, hn1]
  unfold Pn4
  linarith [mon_nn s d hs hd 0 2, mon_nn s d hs hd 0 3, mon_nn s d hs hd 0 4, mon_nn s d hs hd 1 1, mon_nn s d hs hd 1 2, mon_nn s d hs hd 0 5, mon_up s d (343/6250) (7/100) hs hd hsS hdh 0 3, mon_nn s d hs hd 0 6, mon_up s d (343/6250) (7/100) hs hd hsS hdh 0 4, mon_nn s d hs hd 0 7, mon_nn s d hs hd 1 5, mon_nn s d hs hd 0 8, mon_nn s d hs hd 1 6, mon_up s d (343/6250) (7/100) hs hd hsS hdh 1 0, mon_up s d (343/6250) (7/100) hs hd hsS hdh 1 1, mon_up s d (343/6250) (7/100) hs hd hsS hdh 1 2, mon_nn s d hs hd 2 3, mon_nn s d hs hd 2 4, mon_nn s d hs hd 0 9, mon_nn s d hs hd 1 7, mon_nn s d hs hd 2 5, mon_nn s d hs hd 0 10, mon_nn s d hs hd 1 8, mon_nn s d hs hd 2 6, mon_nn s d hs hd 0 11, mon_nn s d hs hd 1 9, mon_nn s d hs hd 2 7, mon_nn s d hs hd 3 0, mon_nn s d hs hd 3 1, mon_nn s d hs hd 3 2, mon_nn s d hs hd 3 3, mon_nn s d hs hd 3 4, mon_nn s d hs hd 3 5]
private lemma num4 (n z : ℝ) (hz0 : (4/5) ≤ z) (hz1 : z ≤ (87/100))
    (hn : 508/1000*z^2 ≤ n) (hn1 : n ≤ 38 / 100) : 0 < Pn4 n z := by
  exact piece4_0 n z (by linarith) hz1 hn hn1


private lemma n_one_sub (N : ℝ) : n (1 - N) = N := by unfold n; ring

private lemma red_theta0 {k θ z : ℝ} (hk62 : 62 / 100 ≤ k) (hk1 : k < 1) (hθ0 : 2 / 5 < θ)
    (hθ1 : θ < 13 / 20) (hz0 : 1 / 10 ≤ z) (hz1 : z < 1)
    (E1 : n k ≤ z * θ * Fx k θ z)
    (E2 : n k * (1 - n k * z) ≤ z * U θ * Fx k θ z) :
    n k ≤ z * (1 / (2 - n k * z) * Fx k (1 / (2 - n k * z)) z) := by
  have hk0 : 0 < k := by linarith
  have hz : 0 ≤ z := by linarith
  have hn0 := n_pos hk1
  have hn1 : n k ≤ 38 / 100 := by rw [n_eq]; linarith
  have hnz : n k * z < 38 / 100 := by nlinarith only [hz1, hn1, hz0]
  have hnz0 : 0 ≤ n k * z := by positivity
  have hC : 0 < 2 - n k * z := by linarith
  have hB : 0 < 1 - n k * z := by linarith
  have hθ₀a : 2 / 5 < 1 / (2 - n k * z) := by
    rw [lt_div_iff₀ hC]; linarith
  have hθ₀b : 1 / (2 - n k * z) < 13 / 20 := by
    rw [div_lt_iff₀ hC]; linarith
  rcases le_total θ (1 / (2 - n k * z)) with h | h
  · calc n k ≤ z * θ * Fx k θ z := E1
      _ = z * (θ * Fx k θ z) := by ring
      _ ≤ z * (1 / (2 - n k * z) * Fx k (1 / (2 - n k * z)) z) :=
          mul_le_mul_of_nonneg_left (H_mono hk0 hk1 hθ0 h hθ₀b hz hz1.le) hz
  · have hV := V_mono hk0 hk1 hθ₀a h hθ1 hz0 hz1.le
    have hU0 : 1 - 1 / (2 - n k * z) = (1 - n k * z) * (1 / (2 - n k * z)) := by
      have := hC.ne'
      first | (field_simp; ring) | field_simp
    have h3 : n k * (1 - n k * z) ≤
        (1 - n k * z) * (z * (1 / (2 - n k * z) * Fx k (1 / (2 - n k * z)) z)) := by
      calc n k * (1 - n k * z) ≤ z * U θ * Fx k θ z := E2
        _ = z * ((1 - θ) * Fx k θ z) := by rw [U_eq]; ring
        _ ≤ z * ((1 - 1 / (2 - n k * z)) * Fx k (1 / (2 - n k * z)) z) :=
            mul_le_mul_of_nonneg_left hV hz
        _ = _ := by rw [hU0]; ring
    have h4 : (1 - n k * z) * n k ≤
        (1 - n k * z) * (z * (1 / (2 - n k * z) * Fx k (1 / (2 - n k * z)) z)) := by
      linarith [h3]
    exact le_of_mul_le_mul_left h4 hB

private lemma F0_eval {N z : ℝ} (hB : 0 < 1 - N * z) (hC : 0 < 2 - N * z)
    (hI : 0 < 2 + z - 2 * N * z) :
    1 / (2 - N * z) * Fx (1 - N) (1 / (2 - N * z)) z
      = ((2 - N * z) * (1 - N * z) * (2 + z - 2 * N * z) ^ 2
          - (1 - N) * ((1 - N * z) + z)
            * ((1 - N * z) * (2 + z - 2 * N * z) - N * (2 - N * z) ^ 2))
        / ((2 - N * z) ^ 2 * (1 - N * z) * (2 + z - 2 * N * z) ^ 2) := by
  have hC' := hC.ne'
  have hB' := hB.ne'
  have hI' := hI.ne'
  have hP : P (1 / (2 - N * z)) z = ((1 - N * z) + z) / (2 - N * z) := by
    rw [P_eq]; first | (field_simp; ring) | field_simp
  have hS : S (1 - N) (1 / (2 - N * z)) z = (2 + z - 2 * N * z) / (2 - N * z) := by
    rw [S_eq]; first | (field_simp; ring) | field_simp
  have hU : U (1 / (2 - N * z)) = (1 - N * z) / (2 - N * z) := by
    rw [U_eq]; first | (field_simp; ring) | field_simp
  unfold Fx
  rw [hP, hS, hU, n_one_sub]
  first | (field_simp; ring) | field_simp

private lemma pn_of_theta0 {N z : ℝ} (hN0 : 0 < N) (hN1 : N ≤ 38 / 100) (hz0 : 1 / 10 ≤ z)
    (hz1 : z < 1)
    (h : N ≤ z * (1 / (2 - N * z) * Fx (1 - N) (1 / (2 - N * z)) z)) : Pn N z ≤ 0 := by
  have hnz : N * z < 38 / 100 := by nlinarith only [hN1, hN0, hz1]
  have hB : 0 < 1 - N * z := by linarith
  have hC : 0 < 2 - N * z := by linarith
  have hI : 0 < 2 + z - 2 * N * z := by nlinarith only [hN0, hN1, hz0, hnz]
  rw [F0_eval hB hC hI, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h
  unfold Pn
  linarith only [h]

private lemma red_theta1 {k θ z θ₁ : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hθ0 : 2 / 5 < θ)
    (hθ1 : θ < 13 / 20) (hz0 : 16 / 25 ≤ z) (hz1 : z < 1) (hθ₁0 : 2 / 5 < θ₁)
    (hθ₁1 : θ₁ < 13 / 20) (hfix : 1 - θ₁ = θ₁ * (1 - θ₁ + θ₁ * z))
    (E1 : n k ≤ z * θ * Fx k θ z) (E3 : n k * P θ z ≤ z * U θ * Fx k θ z) :
    n k ≤ z * (θ₁ * Fx k θ₁ z) := by
  have hz : 0 ≤ z := by linarith
  rcases le_total θ θ₁ with h | h
  · calc n k ≤ z * θ * Fx k θ z := E1
      _ = z * (θ * Fx k θ z) := by ring
      _ ≤ z * (θ₁ * Fx k θ₁ z) :=
          mul_le_mul_of_nonneg_left (H_mono hk0 hk1 hθ0 h hθ₁1 hz hz1.le) hz
  · have hW := W_anti hk0 hk1 hθ₁0 h hθ1 hz0 hz1.le
    have hP : 0 < P θ z := P_pos hθ1 hz (by linarith)
    have hP₁ : 0 < 1 - θ₁ + θ₁ * z := by
      have := P_pos hθ₁1 hz (by linarith : 0 ≤ θ₁); rwa [P_eq] at this
    have e := UF_eq hk0 hθ0 hθ1 hz
    have e1 := UF_eq hk0 hθ₁0 hθ₁1 hz
    have hWθ : n k ≤ z * Wr k θ z := by
      have : n k * P θ z ≤ (z * Wr k θ z) * P θ z := by
        calc n k * P θ z ≤ z * U θ * Fx k θ z := E3
          _ = z * ((1 - θ) * Fx k θ z) := by rw [U_eq]; ring
          _ = z * ((1 - θ + θ * z) * Wr k θ z) := by rw [e]
          _ = (z * Wr k θ z) * P θ z := by rw [P_eq]; ring
      exact le_of_mul_le_mul_right this hP
    have hW1 : Wr k θ₁ z = θ₁ * Fx k θ₁ z := by
      have : (1 - θ₁ + θ₁ * z) * Wr k θ₁ z = (1 - θ₁ + θ₁ * z) * (θ₁ * Fx k θ₁ z) := by
        linear_combination (-1 : ℝ) * e1 + Fx k θ₁ z * hfix
      exact mul_left_cancel₀ hP₁.ne' this
    calc n k ≤ z * Wr k θ z := hWθ
      _ ≤ z * Wr k θ₁ z := mul_le_mul_of_nonneg_left hW hz
      _ = z * (θ₁ * Fx k θ₁ z) := by rw [hW1]

private lemma pn4_of_theta1 {N t : ℝ} (ht0 : 4 / 5 ≤ t) (ht1 : t < 1) (hN0 : 0 < N)
    (hN1 : N ≤ 38 / 100)
    (h : N ≤ t ^ 2 * (1 / (1 + t) * Fx (1 - N) (1 / (1 + t)) (t ^ 2))) : Pn4 N t ≤ 0 := by
  have h1t : 0 < 1 + t := by linarith
  have hJ : 0 < 1 + t + (1 - N) * t * t := by nlinarith
  obtain ⟨J, hJdef⟩ : ∃ J, J = 1 + t + (1 - N) * t * t := ⟨_, rfl⟩
  have hJp : 0 < J := by rw [hJdef]; exact hJ
  have h1' := h1t.ne'
  have hJ' := hJp.ne'
  have ht' : t ≠ 0 := by intro h0; rw [h0] at ht0; norm_num at ht0
  have hP : P (1 / (1 + t)) (t ^ 2) = t := by
    rw [P_eq]; first | (field_simp; ring) | field_simp
  have hS : S (1 - N) (1 / (1 + t)) (t ^ 2) = J / (1 + t) := by
    rw [S_eq, hJdef]; first | (field_simp; ring) | field_simp
  have hU : U (1 / (1 + t)) = t / (1 + t) := by
    rw [U_eq]; first | (field_simp; ring) | field_simp
  have hF : t ^ 2 * (1 / (1 + t) * Fx (1 - N) (1 / (1 + t)) (t ^ 2))
      = t * t * (J ^ 2 - (1 - N) * t * J + N * (1 - N) * (1 + t) ^ 2)
          / ((1 + t) * J ^ 2) := by
    unfold Fx
    rw [hP, hS, hU, n_one_sub]
    first | (field_simp; ring) | field_simp
  rw [hF, le_div_iff₀ (by positivity)] at h
  subst hJdef
  unfold Pn4
  linarith only [h]

theorem bounds8_of {k θ z : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hk62 : 62 / 100 ≤ k)
    (hθ0 : 2 / 5 < θ) (hθ1 : θ < 13 / 20) (hz0 : 1 / 10 ≤ z) (hz1 : z < 1)
    (hY : Y k θ z < 1) (hG : 0 < G k θ z)
    (h1 : n k * (1 / T k θ z - S k θ z)
      ≤ G k θ z * (S k θ z / (θ * D k θ z) - 1)) : Bounds8 k z := by
  obtain ⟨E1, E2, E3⟩ := wall_ext hk0 hk1 hθ0 hθ1 hz0 hz1 hG h1
  have hN0 := n_pos hk1
  have hN1 : n k ≤ 38 / 100 := by rw [n_eq]; linarith
  have hk' : 1 - n k = k := by rw [n_eq]; ring
  have hPn : Pn (n k) z ≤ 0 := by
    apply pn_of_theta0 hN0 hN1 hz0 hz1
    have := red_theta0 hk62 hk1 hθ0 hθ1 hz0 hz1 E1 E2
    rw [hk']; exact this
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a => ?_⟩
  · by_contra hc; push Not at hc
    have := num1 (n k) z a b hc hN1; linarith
  · by_contra hc; push Not at hc
    have := num2 (n k) z a b hc hN1; linarith
  · by_contra hc; push Not at hc
    have := num3 (n k) z a b hc hN1; linarith
  · by_contra hc; push Not at hc
    obtain ⟨t, ht0', rfl⟩ : ∃ t, 0 ≤ t ∧ z = t ^ 2 :=
      ⟨Real.sqrt z, Real.sqrt_nonneg _, (Real.sq_sqrt (by linarith)).symm⟩
    have ht0 : 4 / 5 ≤ t := by nlinarith only [a, ht0']
    have ht1 : t < 1 := by nlinarith only [hk62, hN1, hc, hk0, hk', hk1, hz1, ht0', ht0]
    have ht87 : t ≤ 87 / 100 := by nlinarith only [hk62, hN1, hc, hk1, ht1, ht0']
    have hθ₁0 : 2 / 5 < 1 / (1 + t) := by rw [lt_div_iff₀ (by linarith)]; linarith
    have hθ₁1 : 1 / (1 + t) < 13 / 20 := by rw [div_lt_iff₀ (by linarith)]; linarith
    have hfix : 1 - 1 / (1 + t) = 1 / (1 + t) * (1 - 1 / (1 + t) + 1 / (1 + t) * t ^ 2) := by
      have : (1 + t) ≠ 0 := by linarith
      field_simp; ring
    have hr := red_theta1 hk0 hk1 hθ0 hθ1 a hz1 hθ₁0 hθ₁1 hfix E1 E3
    have hr' : n k ≤ t ^ 2 * (1 / (1 + t) * Fx (1 - n k) (1 / (1 + t)) (t ^ 2)) := by
      rw [hk']; exact hr
    have h4 := pn4_of_theta1 ht0 ht1 hN0 hN1 hr'
    have h5 := num4 (n k) t ht0 ht87 hc hN1
    linarith

end Lemmas

end Minimality.H29.WindowScalar
