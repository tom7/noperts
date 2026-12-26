module

public import Mathlib

/-!
# Inequalities for the sliding passage of two parallel triangles and a tip

The numbers are normalized: `W₁ = 1` for the vertex with the smallest coefficient. The coefficients are `h₀ = 1 - q`, `h₁ = 1 - q - v`, `h₂ = 1 - q + u`, and `z = h₁ - m`. So `z` is the least of the numbers `h i - m`.
The excess in the row (K) is `F ≤ f = z - q`. All bounds are for `z ≤ 24/100`, and for the slope `67/100` of the view.
-/

@[expose] public section

namespace MinimalityExtra.ParallelTriangles.Slide

variable {z q v u l w F T e : ℝ}

/-- The longest coefficient: its vertex is not much shorter. -/
theorem weight {a A : ℝ} (hu : 0 ≤ u) (h1 : 1 ≤ a + A) (ha : 0 ≤ a) (hA : 0 ≤ A) (hl : 0 ≤ l) (h : l * (a + A) ≤ w * (a + A + 2 * u)) :
    l * (a * A + u / 2) ≤ (a + u) * (A + u) * w := by
  have hS : 0 < a + A + 2 * u := by linarith
  refine le_of_mul_le_mul_right ?_ hS
  have k1 := mul_le_mul_of_nonneg_left h (mul_nonneg (add_nonneg ha hu) (add_nonneg hA hu))
  have k2 : 0 ≤ u * (a ^ 2 + A ^ 2 + u * (a + A - 1) - (a + A) / 2) := by
    refine mul_nonneg hu ?_
    linarith only [sq_nonneg (a - A), mul_nonneg hu (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 h1) (by linarith : 0 ≤ a + A)]
  linarith only [k1, mul_nonneg hl k2]

/-- A product of two numbers with sum at most `1 / 2`. -/
theorem small_product {s : ℝ} (hz : 0 ≤ z) (h : s + z ≤ 1 / 2) : s * z ≤ 67 / 1000 * (1 + z - s) := by
  nlinarith [sq_nonneg (z - 183 / 1000), mul_nonneg (by linarith only [hz] : (0 : ℝ) ≤ 67 / 1000 + z) (by linarith : 0 ≤ 1 / 2 - s - z)]

/-- **The main bound.** It follows from the row (E) for the largest coefficient. -/
theorem main_bound (hz : 0 ≤ z) (hq : 0 ≤ q) (hv : 0 ≤ v) (hu : 0 ≤ u) (huq : u ≤ q) (hs : q + v + z ≤ 1 / 2) (hf : q ≤ z) (hl : 0 < l)
    (hO : 1 + (z - q) - v ≤ l * (1 + (z - q) + v)) (hO' : l * (1 + (z - q) + v) ≤ w * (1 + (z - q) + v + 2 * u))
    (hF0 : 0 ≤ F) (hT : T * (1 + l) = (z - q - F) * l) (hT0 : 0 ≤ T)
    (hE : (1 - q + u) * (z + v + u) * w ≤ (q + v) * z + (1 - q) * q * l + T * (1 - 2 * q + u + z)) :
    F * (1 + F) + u / 2 + v * (366 / 1000 + v) ≤ z ^ 2 := by
  have hF : F ≤ z - q := by
    by_contra h
    have := mul_pos (by linarith : 0 < F - (z - q)) hl
    linarith only [hT, this, mul_nonneg hT0 (by linarith only [hl] : 0 ≤ 1 + l)]
  have k1 := weight (a := 1 - q) (A := z + v) (w := w) hu (by linarith) (by linarith) (by linarith) hl.le (by convert hO' using 2 <;> ring)
  have k2 : T ≤ (z - q - F) * l := by linarith only [hT, mul_nonneg hT0 hl.le]
  have k3 : T * (1 - 2 * q + u + z) ≤ (z - q - F) * l * (1 + (z - q)) :=
    mul_le_mul k2 (by linarith only [huq]) (by linarith) (mul_nonneg (by linarith) hl.le)
  obtain ⟨M, hM⟩ : ∃ M, M = (q + v) * z - z ^ 2 + v * (1 - q - z) + u / 2 + F * (1 + (z - q)) := ⟨_, rfl⟩
  have k4 : l * M ≤ (q + v) * z := by rw [hM]; linarith only [hE, k1, k3]
  have hp : 0 < 1 + z - (q + v) := by linarith only [hz, hs]
  have hsz : 0 ≤ (q + v) * z := mul_nonneg (by linarith only [hq, hv]) hz
  have k5 : M - (q + v) * z ≤ 134 / 1000 * v := by
    rcases le_total M 0 with h | h
    · linarith only [hv, hsz, h]
    · refine le_of_mul_le_mul_right ?_ hp
      have i1 := mul_le_mul_of_nonneg_left hO h
      have i2 := mul_le_mul_of_nonneg_right k4 (by linarith only [hz, hv, hs] : 0 ≤ 1 + (z - q) + v)
      have i3 := mul_le_mul_of_nonneg_left (small_product hz (s := q + v) (by linarith only [hs])) hv
      linarith only [i1, i2, i3]
  have k6 : F * (1 + F) ≤ F * (1 + (z - q)) := mul_le_mul_of_nonneg_left (by linarith only [hF]) hF0
  have k7 : v * (1 / 2 + v) ≤ v * (1 - q - z) := mul_le_mul_of_nonneg_left (by linarith only [hs]) hv
  rw [hM] at k5
  linarith only [k5, k6, k7]

theorem v_le (hv : 0 ≤ v) (hz : 0 ≤ z) (hz1 : z ≤ 24 / 100) (h : v * (366 / 1000 + v) ≤ z ^ 2) : v ≤ 119 / 1000 := by
  by_contra h'
  push Not at h'
  nlinarith only [hv, h, h', mul_le_mul hz1 hz1 hz (by norm_num)]

theorem l_ge {f : ℝ} (hf : 0 ≤ f) (hv0 : 0 ≤ v) (hv : v ≤ 119 / 1000) (hO : 1 + f - v ≤ l * (1 + f + v)) : 78 / 100 ≤ l ∧ 1 - 2 * v ≤ l := by
  have h : 0 < 1 + f + v := by linarith
  constructor
  · refine le_of_mul_le_mul_right ?_ h; linarith only [hf, hv, hO]
  · refine le_of_mul_le_mul_right ?_ h; linarith only [hO, mul_nonneg hv0 hf, mul_nonneg hv0 hv0]

/-- The shear is small. -/
theorem shear {c : ℝ} (hc : 76 / 100 ≤ c) (hf : 0 ≤ z - q) (hF0 : 0 ≤ F) (hl : 0 < l) (hl1 : l ≤ 1) (hT0 : 0 ≤ T)
    (hT : T * (1 + l) = (z - q - F) * l) (he : e * (c + F) = T) : 0 ≤ e ∧ 33 / 100 * e ≤ 22 / 100 * (z - q) := by
  have hcF : 0 < c + F := by linarith
  have he0 : 0 ≤ e := by
    by_contra h
    push Not at h
    nlinarith only [hc, hF0, hT0, he, h]
  refine ⟨he0, ?_⟩
  have k1 : 2 * T ≤ z - q := by nlinarith only [hl, hT, mul_nonneg hF0 hl.le, mul_nonneg hf (sub_nonneg.2 hl1)]
  have k2 : e * (76 / 100) ≤ T := by rw [← he]; exact mul_le_mul_of_nonneg_left (by linarith) he0
  linarith

/-- The horizontal reach of the upper left side is at least `258/1000 l`. -/
theorem reach {σ γ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 24 / 100) (hq : 0 ≤ q) (hf : q ≤ z) (hv : 0 ≤ v) (hv1 : v ≤ 119 / 1000) (hs : q + v + z ≤ 1 / 2)
    (hO : 1 + (z - q) - v ≤ l * (1 + (z - q) + v)) (hl : 78 / 100 ≤ l) (hγ0 : 0 ≤ γ) (hγ : γ ≤ q) (hσ : σ ≤ 22 / 100 * (z - q)) :
    258 / 1000 * l ≤ 67 / 100 * l * (1 - q) - z - σ * γ := by
  obtain ⟨f, hf'⟩ : ∃ f, f = z - q := ⟨_, rfl⟩
  have hf0 : 0 ≤ f := by linarith only [hf, hf']
  obtain rfl : q = z - f := by linarith only [hf']
  rw [← hf'] at hO hσ
  have k1 : σ * γ ≤ 68 / 1000 * f * l := by
    have := mul_le_mul_of_nonneg_right hσ hγ0
    linarith only [hf0, this, mul_nonneg hf0 (by linarith only [hz1, hf0, hγ] : 0 ≤ 24 / 100 - γ), mul_nonneg hf0 (sub_nonneg.2 hl)]
  -- `z ≤ l (z + 2.271 z v)`
  have k2 : z ≤ l * (z + 2271 / 1000 * (z * v)) := by
    have h1 : 1 ≤ l * (1 + 2271 / 1000 * v) := by
      have hp : 0 < 1 + f + v := by linarith only [hv, hf0]
      refine le_of_mul_le_mul_right ?_ hp
      have := mul_le_mul_of_nonneg_right hO (by linarith only [hv] : 0 ≤ 1 + 2271 / 1000 * v)
      linarith only [hv, this, mul_nonneg hv (sub_nonneg.2 hv1), mul_nonneg hv hf0]
    linarith only [mul_le_mul_of_nonneg_left h1 hz]
  have k3 : 258 / 1000 ≤ 67 / 100 * (1 - (z - f)) - (z + 2271 / 1000 * (z * v)) - 68 / 1000 * f := by
    have h1 : z * v ≤ z * (1 / 2 - 2 * z + f) := mul_le_mul_of_nonneg_left (by linarith only [hs]) hz
    have h2 : z * f ≤ 24 / 100 * f := mul_le_mul_of_nonneg_right hz1 hf0
    linarith only [hz1, hf0, h1, h2, mul_nonneg (sub_nonneg.2 hz1) (by linarith only [hz1] : 0 ≤ 3 / 10 - z)]
  linarith only [k1, k2, mul_le_mul_of_nonneg_left k3 (by linarith only [hl] : 0 ≤ l)]

/-- The right upper side: the test for the common upward velocity. -/
theorem upper_test {σ γ g G : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 24 / 100) (hq : 0 ≤ q) (hf : q ≤ z) (hv : 0 ≤ v) (hv1 : v ≤ 119 / 1000)
    (hl0 : 78 / 100 ≤ l) (hl : 1 - 2 * v ≤ l) (hγ0 : 0 ≤ γ) (hγ : γ ≤ q) (hσ : σ ≤ 22 / 100 * (z - q)) (hg : g ≤ l)
    (hG0 : 0 ≤ G) (hG1 : G ≤ z ^ 2 - v * (366 / 1000 + v)) (hG2 : G ≤ (z - q) * (1 + (z - q))) :
    (1 + (67 / 100) ^ 2 * l + 33 / 100 * σ) * G < 33 / 100 * (67 / 100 * l * (1 - q) - z - σ * γ - 33 / 100 * g * γ ^ 2) := by
  obtain ⟨f, hf'⟩ : ∃ f, f = z - q := ⟨_, rfl⟩
  have hf0 : 0 ≤ f := by linarith only [hf, hf']
  obtain rfl : q = z - f := by linarith only [hf']
  rw [← hf'] at hσ hG2
  have hz2 : z ^ 2 ≤ 576 / 10000 := by nlinarith only [hz, hz1]
  have hG3 : G ≤ 576 / 10000 := by linarith only [hG1, hz2, mul_nonneg hv (by linarith only [hv] : 0 ≤ 366 / 1000 + v)]
  have k1 : σ * γ ≤ 22 / 100 * f * (24 / 100) := mul_le_mul hσ (by linarith only [hz1, hf0, hγ]) hγ0 (by linarith only [hf0])
  have k2 : σ * G ≤ 22 / 100 * f * (576 / 10000) := mul_le_mul hσ hG3 hG0 (by linarith only [hf0])
  have k3 : γ ^ 2 ≤ (z - f) ^ 2 := by nlinarith only [hγ0, hq, hγ]
  have k3' : (z - f) ^ 2 ≤ z ^ 2 := by nlinarith only [hz, hf0, hq]
  have k4 : g * γ ^ 2 ≤ l * (z - f) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hg (sq_nonneg γ)
    have := mul_le_mul_of_nonneg_left k3 (by linarith only [hl0] : 0 ≤ l)
    linarith
  have k5 : 0 ≤ (l - (1 - 2 * v)) * (2211 / 10000 * (1 - z + f) - 1089 / 10000 * (z - f) ^ 2 - 4489 / 10000 * G) :=
    mul_nonneg (by linarith only [hl]) (by linarith only [hz1, hf0, hz2, hG3, k3'])
  have k6 : 0 < (1 - 2 * v) * (2211 / 10000 * (1 - z + f) - 1089 / 10000 * z ^ 2 - 4489 / 10000 * G) - 33 / 100 * z - 23 / 1000 * f - G := by
    have i1 : 0 ≤ v * G := mul_nonneg hv hG0
    have i2 : 0 ≤ v * z := mul_nonneg hv hz
    have i3 : v * f ≤ 119 / 1000 * f := mul_le_mul_of_nonneg_right hv1 hf0
    have i4 : 0 ≤ v * z ^ 2 := mul_nonneg hv (sq_nonneg z)
    have i5 : 0 ≤ f * (24 / 100 - f) := mul_nonneg hf0 (by linarith only [hz1, hq])
    linarith only [hz1, hv, hG1, hG2, hz2, i1, i2, i3, i4, i5, mul_nonneg hv hv]
  have k7 : (1 - 2 * v) * (z - f) ^ 2 ≤ (1 - 2 * v) * z ^ 2 := mul_le_mul_of_nonneg_left k3' (by linarith only [hv1])
  linarith only [hf0, k1, k2, k4, k5, k6, k7]

/-- The lower right corner. Here `J = j l` and `Q = p l`. -/
theorem right_test {κ γ g j p : ℝ} (hz1 : z ≤ 24 / 100) (hf : q ≤ z) (hl0 : 78 / 100 ≤ l)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ q) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 14489 / 10000 + 33 / 100 * (22 / 100 * (z - q))) (hg : g ≤ l) (hj : 258 / 1000 ≤ j)
    (hp0 : 92 / 100 ≤ p) (hp : p ≤ 1 - q + 67 / 100 * z) :
    g * κ * γ * (p * l) < j * l * (p * l) + 67 / 100 * l * ((j * l) ^ 2 + g * κ * γ ^ 2) := by
  have hl : 0 < l := by linarith only [hl0]
  have k1 : κ * γ ≤ 14489 / 10000 * γ + 11 / 10000 := by
    have h1 := mul_le_mul_of_nonneg_right hκ hγ0
    have h2 : (z - q) * γ ≤ 144 / 10000 := by nlinarith only [hz1, hf, hγ0, hγ, sq_nonneg (z - 2 * γ), mul_nonneg hγ0 (sub_nonneg.2 hγ)]
    linarith only [h1, h2]
  have k2 : κ * γ * (p - 67 / 100 * γ) < j * p + 67 / 100 * l * j ^ 2 := by
    have h1 : 0 ≤ p - 67 / 100 * γ := by linarith only [hz1, hf, hγ, hp0]
    have h2 : (347 / 10000 : ℝ) ≤ 67 / 100 * l * j ^ 2 := by
      have : (258 / 1000 : ℝ) ^ 2 ≤ j ^ 2 := by gcongr
      linarith only [mul_le_mul hl0 this (by positivity) hl.le]
    have h3 : 258 / 1000 * p ≤ j * p := mul_le_mul_of_nonneg_right hj (by linarith only [hp0])
    have h4 := mul_le_mul_of_nonneg_right k1 h1
    have h5 : p ≤ 11608 / 10000 - γ := by linarith only [hz1, hγ, hp]
    have h6 : γ ≤ 24 / 100 := by linarith only [hz1, hf, hγ]
    nlinarith only [hz1, hf, hγ0, hγ, hp0, hp, h2, h3, h4, mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h6)]
  have k3 : g * (κ * γ * (p - 67 / 100 * γ)) ≤ l * (κ * γ * (p - 67 / 100 * γ)) :=
    mul_le_mul_of_nonneg_right hg (mul_nonneg (mul_nonneg hκ0 hγ0) (by linarith only [hz1, hf, hγ, hp0]))
  have k4 := mul_lt_mul_of_pos_left k2 hl
  have k5 := mul_lt_mul_of_pos_left (lt_of_le_of_lt k3 k4) hl
  linarith only [k5]

/-- The lower left corner. -/
theorem left_test {r σ γ V J Q : ℝ} (hJ : 0 < J) (hV : 0 ≤ V) (hγ0 : 0 ≤ γ) (h1 : l * J < (r - σ) * Q) (h2 : l * γ ≤ Q) :
    l * (J ^ 2 + V * γ ^ 2) < ((r - σ) * J + V * γ) * Q := by
  have k1 := mul_lt_mul_of_pos_right h1 hJ
  have k2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hV hγ0)
  linarith only [k1, k2]

end MinimalityExtra.ParallelTriangles.Slide

end
