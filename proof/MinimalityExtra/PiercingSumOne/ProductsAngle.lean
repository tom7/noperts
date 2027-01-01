module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Four products, two pair inequalities and one angle contradict a wrong sign

The main results are `four_products_angle_false` (polynomial form) and
`four_products_angle_false'` (the angle and the wrong sign written with `n_ij`).
The letters `a`, `b`, `k` are the three indices, `(p, q, z) = (c_a, c_b, c_k)`.
-/

namespace MinimalityExtra.ProductsAngle

/-! ### The estimates in the two ratios `r = f / g`, `s = t / g` -/

/-- The first ratio is less than `6 / 7`. -/
theorem ratio_lt {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h1 : r ^ 2 * s ≤ (1 + s) * (s - r)) (h2 : s ^ 2 ≤ r * (1 + r)) : r < 6 / 7 := by
  by_contra hcon
  have hr' : 6 / 7 ≤ r := not_lt.mp hcon
  have hs1 : s ≤ 28 / 19 * r := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  have h3 : r ^ 2 * s ≤ (1 + s) * (9 / 28) * s := by
    have : s - r ≤ 9 / 28 * s := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 + s)]
  have h4 : r ^ 2 ≤ (1 + s) * (9 / 28) := le_of_mul_le_mul_right h3 hs
  nlinarith

/-- The second ratio is less than `19 / 15`. -/
theorem ratio_lt' {r s : ℝ} (hr : 0 < r) (hr' : r < 6 / 7)
    (h2 : s ^ 2 ≤ r * (1 + r)) : s < 19 / 15 := by
  nlinarith

/-- The quotient that bounds `A` and `C` from above is monotone in the first ratio. -/
theorem quot_mono {r r' s : ℝ} (hr : 0 < r) (hrr : r ≤ r') (hs : 0 < s) :
    (1 + r) * (1 + s) * (r + s) / (1 + r + s) ^ 2
      ≤ (1 + r') * (1 + s) * (r' + s) / (1 + r' + s) ^ 2 := by
  have hr0 : 0 < r' := lt_of_lt_of_le hr hrr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : 0 ≤ (1 + s) * ((r' - r) *
      ((1 + r + s) * (1 + r' + s) + s * ((r + s) * (r' + s) - 1))) := by
    have : 0 ≤ (1 + r + s) * (1 + r' + s) + s * ((r + s) * (r' + s) - 1) := by
      have h1 : 0 ≤ s * ((r + s) * (r' + s)) := by positivity
      have h2 : 0 ≤ r + r' + s + (r + s) * (r' + s) := by positivity
      nlinarith
    have h3 : 0 ≤ r' - r := by linarith
    positivity
  linarith [key]

/-- Monotone in both ratios. -/
theorem quot_mono₂ {r r' s s' : ℝ} (hr : 0 < r) (hrr : r ≤ r') (hs : 0 < s) (hss : s ≤ s') :
    (1 + r) * (1 + s) * (r + s) / (1 + r + s) ^ 2
      ≤ (1 + r') * (1 + s') * (r' + s') / (1 + r' + s') ^ 2 := by
  refine (quot_mono hr hrr hs).trans ?_
  have h := quot_mono hs hss (lt_of_lt_of_le hr hrr)
  convert h using 2 <;> ring

/-- All numerical bounds at once.  `A` is any number between the two rational functions. -/
theorem ratio_bounds {r s A : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h1 : r ^ 2 * s ≤ (1 + s) * (s - r)) (h2 : s ^ 2 ≤ r * (1 + r))
    (hK : 0 < s + s * r - r) (hA : s ≤ A * (s + s * r - r))
    (hA' : A ≤ (1 + r) * (1 + s) * (r + s) / (1 + r + s) ^ 2) :
    21 / 25 * (s + s * r - r) < s ∧
      (1 + r) * (1 + s) * (r + s) / (1 + r + s) ^ 2 < 23 / 25 ∧
      7 * (1 + r) < 13 * s ∧ 6 * (s * (1 + r)) < 19 * r := by
  have r1 := ratio_lt hr hs h1 h2
  have s1 := ratio_lt' hr r1 h2
  have hU : 21 / 25 * (s + s * r - r) < s := by
    rcases le_total s 1 with h | h
    · nlinarith
    · nlinarith
  have hD : (1 + r) * (1 + s) * (r + s) / (1 + r + s) ^ 2 < 23 / 25 :=
    (quot_mono₂ hr r1.le hs s1.le).trans_lt (by norm_num)
  have hA1 : 21 / 25 < A := lt_of_mul_lt_mul_right (hU.trans_le hA) hK.le
  have s2 : 1 < s := by
    by_contra hcon
    have h : s ≤ 1 := not_lt.mp hcon
    have : s + s * r - r ≤ s := by nlinarith
    have h3 : 1 * (s + s * r - r) ≤ A * (s + s * r - r) := by linarith
    linarith [le_of_mul_le_mul_right h3 hK]
  have r2 : 2 / 3 < r := by
    by_contra hcon
    have h : r ≤ 2 / 3 := not_lt.mp hcon
    have h3 : s ≤ 16 / 15 := by nlinarith
    have h4 := quot_mono₂ hr h hs h3
    have h5 : (1 + (2 / 3 : ℝ)) * (1 + 16 / 15) * (2 / 3 + 16 / 15) / (1 + 2 / 3 + 16 / 15) ^ 2
      < 21 / 25 := by norm_num
    linarith
  refine ⟨hU, hD, by linarith, ?_⟩
  nlinarith

/-! ### The contradiction in the normalized numbers -/

/-- The last step: with the numerical bounds, the angle fails. -/
theorem angle_step {L f g A C Y m : ℝ} (hL : 0 < L) (hL' : L < 13 / 20) (hf : 0 < f)
    (hg : 0 < g) (hA : 21 / 25 ≤ A) (hC : 21 / 25 ≤ C) (hC' : C ≤ 23 / 25)
    (hY : 21 / 25 * L ≤ Y) (hm : 6 / 19 < m) (hm' : m < 1)
    (h : m * ((A - L) * (L + f * (A - L) + g * (C - L)))
      ≤ (1 - m) * (L * C + f * (A - L) * (C - A) - Y)) : False := by
  have hAL : 0 < A - L := by linarith
  have hW : 0 < L + f * (A - L) := by positivity
  have h1 : L * C + f * (A - L) * (C - A) - Y ≤ 2 / 25 * (L + f * (A - L)) := by
    have := mul_le_mul_of_nonneg_left (by linarith : C - A ≤ 2 / 25) (mul_pos hf hAL).le
    nlinarith
  have h2 : 19 / 100 * (L + f * (A - L)) ≤ (A - L) * (L + f * (A - L) + g * (C - L)) := by
    have : 0 ≤ g * (C - L) := mul_nonneg hg.le (by linarith)
    exact mul_le_mul (by linarith) (by linarith) hW.le hAL.le
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - m)
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ m)
  have h5 : 0 < (27 * m - 8) * (L + f * (A - L)) := mul_pos (by linarith) hW
  linarith

/-- Not both `A` and `C` are at most `L = f + g`. -/
theorem not_both_le {f t g A C Y m : ℝ} (hf : 0 < f) (ht : 0 < t) (hg : 0 < g)
    (hs : f + t + g = 1) (hA : 0 < A) (hC : 0 < C) (hm : m < 1)
    (n1 : f ^ 2 * A ≤ t * (f + g) * m * (1 - f)) (n2 : g - f * A ≤ t * (f + g) * m)
    (n3 : f * A + t * (f + g) * m ≤ Y * (1 - m))
    (ga : Y ≤ (f + g) * C + f * (A - (f + g)) * (C - A))
    (gk : Y ≤ (f + g) * A + g * (C - (f + g)) * (A - C))
    (hAL : A ≤ f + g) (hCL : C ≤ f + g) : False := by
  have hYu : Y ≤ f * A + g * C := by
    rcases le_total A C with h | h
    · have : 0 ≤ g * (C + t) * (C - A) := by
        have : 0 ≤ C - A := by linarith
        positivity
      have e : (f + g) * A + g * (C - (f + g)) * (A - C)
          = f * A + g * C - g * (C + t) * (C - A) := by
        linear_combination (g * (C - A)) * hs
      linarith
    · have : 0 ≤ f * (A + t) * (A - C) := by
        have : 0 ≤ A - C := by linarith
        positivity
      have e : (f + g) * C + f * (A - (f + g)) * (C - A)
          = f * A + g * C - f * (A + t) * (A - C) := by
        linear_combination (f * (A - C)) * hs
      linarith
  -- `X` is the lower bound, `u = f A + g C`, `σ = t L + u`
  obtain ⟨X, hX⟩ : ∃ X, X = f * A + t * (f + g) * m := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = f * A + g * C := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hX1 : X ≤ (1 - m) * u := by
    have := mul_le_mul_of_nonneg_right hYu (by linarith : 0 ≤ 1 - m)
    rw [hX, hu]; linarith
  have hX2 : X * (t * (f + g) + u) ≤ u * (t * (f + g) + f * A) := by
    have h := mul_le_mul_of_nonneg_left hX1 (by positivity : 0 ≤ t * (f + g))
    have e : t * (f + g) * ((1 - m) * u) = u * (t * (f + g) + f * A) - X * u := by
      rw [hX]; ring
    linarith
  have hX3 : u ≤ X * (1 - f + C) := by
    have h1 : f * A ≤ X * (1 - f) := by rw [hX]; linarith
    have h2 : g * C ≤ X * C := mul_le_mul_of_nonneg_right (by rw [hX]; linarith) hC.le
    rw [hu]; linarith
  have hσ : t * (f + g) + u ≤ f + g := by
    have h1 := mul_le_mul_of_nonneg_left hAL hf.le
    have h2 := mul_le_mul_of_nonneg_left hCL hg.le
    have e : t * (f + g) + f * (f + g) + g * (f + g) = f + g := by
      linear_combination (f + g) * hs
    rw [hu]; linarith
  have hσ0 : 0 < t * (f + g) + u := by positivity
  obtain ⟨σ, hσe⟩ : ∃ σ, σ = t * (f + g) + u := ⟨_, rfl⟩
  rw [← hσe] at hX2 hσ hσ0
  have hCz : C * σ ≤ f * σ + g * C := by
    have h1 : (C - f) * σ ≤ g * C := by
      rcases le_total C f with h | h
      · have : 0 ≤ (f - C) * σ := mul_nonneg (by linarith) hσ0.le
        have : 0 < g * C := by positivity
        linarith
      · have h3 := mul_le_mul_of_nonneg_left hσ (by linarith : 0 ≤ C - f)
        have h4 := mul_le_mul_of_nonneg_left hCL hf.le
        linarith
    linarith
  have hX0 : 0 < X := by
    have : 0 < 1 - f + C := by linarith
    exact (pos_iff_pos_of_mul_pos (hu0.trans_le hX3)).2 this
  -- multiply everything by `σ ^ 2`
  have h1 : u * σ ≤ X * (σ + g * C) := by
    have h := mul_le_mul_of_nonneg_right hX3 hσ0.le
    have h' := mul_le_mul_of_nonneg_left hCz hX0.le
    linarith
  have h2 : X * σ ≤ u * (σ - g * C) := by
    have e : σ - g * C = t * (f + g) + f * A := by rw [hσe, hu]; ring
    rw [e]; exact hX2
  have hgC : 0 < g * C := by positivity
  have h3 := mul_le_mul_of_nonneg_right h1 hσ0.le
  have h4 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ σ + g * C)
  have h5 : 0 < u * (g * C) ^ 2 := by positivity
  linarith

/-- `Y` is at most `L * A` and at most `L * C`. -/
theorem le_both {L f g A C Y : ℝ} (hf : 0 < f) (hg : 0 < g) (hL : 0 < L)
    (ga : Y ≤ L * C + f * (A - L) * (C - A)) (gk : Y ≤ L * A + g * (C - L) * (A - C))
    (h : ¬(A ≤ L ∧ C ≤ L)) : Y ≤ L * A ∧ Y ≤ L * C := by
  rcases le_total A C with hAC | hAC
  · have hCL : L < C := by
      by_contra hcon
      exact h ⟨by linarith, by linarith⟩
    have h1 : 0 ≤ g * (C - L) * (C - A) :=
      mul_nonneg (mul_nonneg hg.le (by linarith)) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hAC hL.le
    constructor <;> linarith
  · have hAL : L < A := by
      by_contra hcon
      exact h ⟨by linarith, by linarith⟩
    have h1 : 0 ≤ f * (A - L) * (A - C) :=
      mul_nonneg (mul_nonneg hf.le (by linarith)) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hAC hL.le
    constructor <;> linarith

/-- The contradiction in the normalized numbers.  `n1`, `n2`, `n4`, `n5` are the four products,
`n3` the wrong sign, `ga`, `gk` the two pair inequalities, `ang` the angle. -/
theorem normalized_false {f t g A C Y m : ℝ} (hf : 0 < f) (ht : 0 < t) (hg : 0 < g)
    (hs : f + t + g = 1) (hA : 0 < A) (hC : 0 < C) (hm : m < 1)
    (n1 : f ^ 2 * A ≤ t * (f + g) * m * (1 - f)) (n2 : g - f * A ≤ t * (f + g) * m)
    (n3 : f * A + t * (f + g) * m ≤ Y * (1 - m))
    (n4 : t * C ≤ Y * (1 - g)) (n5 : A * C * g ≤ Y * ((1 - f) * (1 - g)))
    (ga : Y ≤ (f + g) * C + f * (A - (f + g)) * (C - A))
    (gk : Y ≤ (f + g) * A + g * (C - (f + g)) * (A - C))
    (ang : f + g < A → m * ((A - (f + g)) * ((f + g) + f * (A - (f + g)) + g * (C - (f + g))))
      ≤ (1 - m) * ((f + g) * C + f * (A - (f + g)) * (C - A) - Y)) : False := by
  have hL : 0 < f + g := by positivity
  have hf1 : 0 < 1 - f := by linarith
  have hg1 : 0 < 1 - g := by linarith
  obtain ⟨hYA, hYC⟩ := le_both hf hg hL ga gk
    fun h => not_both_le hf ht hg hs hA hC hm n1 n2 n3 ga gk h.1 h.2
  have hm0 : f * g ≤ t * (f + g) * m := by
    have := mul_le_mul_of_nonneg_left n2 hf.le
    linarith
  have hYg : g ≤ Y * (1 - m) := by linarith
  have hY : 0 < Y := (pos_iff_pos_of_mul_pos (hg.trans_le hYg)).2 (by linarith)
  have hYK : g * (t * (f + g)) ≤ Y * (t * (f + g) - f * g) := by
    have h1 := mul_le_mul_of_nonneg_right hYg (by positivity : 0 ≤ t * (f + g))
    have h2 := mul_le_mul_of_nonneg_left hm0 hY.le
    linarith
  have hK : 0 < t * (f + g) - f * g :=
    (pos_iff_pos_of_mul_pos (lt_of_lt_of_le (by positivity) hYK)).1 hY
  have low : ∀ B, Y ≤ (f + g) * B → g * t ≤ B * (t * (f + g) - f * g) := by
    intro B hB
    have h1 := mul_le_mul_of_nonneg_right hB hK.le
    refine le_of_mul_le_mul_left ?_ hL
    linarith
  have hft : f * t ≤ (1 - f) * (t * (f + g) - f * g) := by
    have h1 : f * A ≤ Y * (1 - m) * (1 - f) := by
      have := mul_le_mul_of_nonneg_right n3 hf1.le
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ t * (f + g))
    have h3 := mul_le_mul_of_nonneg_left hm0 (mul_pos hY hf1).le
    have h4 := mul_le_mul_of_nonneg_right hYA (mul_pos hf1 hK).le
    refine le_of_mul_le_mul_left ?_ (mul_pos hL hA)
    linarith
  have htg : t ≤ (f + g) * (1 - g) := by
    have h1 := mul_le_mul_of_nonneg_right hYC hg1.le
    refine le_of_mul_le_mul_right ?_ hC
    linarith
  have hAD : A * g ≤ (f + g) * ((1 - f) * (1 - g)) := by
    have h1 := mul_le_mul_of_nonneg_right hYC (mul_pos hf1 hg1).le
    refine le_of_mul_le_mul_right ?_ hC
    linarith
  have hCD : C * g ≤ (f + g) * ((1 - f) * (1 - g)) := by
    have h1 := mul_le_mul_of_nonneg_right hYA (mul_pos hf1 hg1).le
    refine le_of_mul_le_mul_right ?_ hA
    linarith
  -- pass to the ratios
  obtain ⟨r, hr⟩ : ∃ r, r = f / g := ⟨_, rfl⟩
  obtain ⟨s, hse⟩ : ∃ s, s = t / g := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hs0 : 0 < s := by rw [hse]; positivity
  have ef : f = r * g := by rw [hr]; field_simp
  have et : t = s * g := by rw [hse]; field_simp
  have eg : g * (1 + r + s) = 1 := by rw [ef, et] at hs; linarith
  have e1f : 1 - f = g * (1 + s) := by rw [ef]; linarith
  have e1g : 1 - g = g * (r + s) := by linarith
  have eL : f + g = g * (1 + r) := by rw [ef]; ring
  have eK : t * (f + g) - f * g = g ^ 2 * (s + s * r - r) := by rw [ef, et]; ring
  have hg2 : 0 < g ^ 2 := by positivity
  have hK' : 0 < s + s * r - r := by
    rw [eK] at hK; exact (pos_iff_pos_of_mul_pos hK).1 hg2
  have b1 : r ^ 2 * s ≤ (1 + s) * (s - r) := by
    rw [eK, e1f, ef, et] at hft
    have h1 : r * s ≤ g * ((1 + s) * (s + s * r - r)) := by
      refine le_of_mul_le_mul_left ?_ hg2
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 + r + s)
    have h3 : g * ((1 + s) * (s + s * r - r)) * (1 + r + s) = (1 + s) * (s + s * r - r) := by
      linear_combination ((1 + s) * (s + s * r - r)) * eg
    rw [h3] at h2
    linarith
  have b2 : s ^ 2 ≤ r * (1 + r) := by
    rw [e1g, eL, et] at htg
    have h1 : s ≤ g * ((1 + r) * (r + s)) := by
      refine le_of_mul_le_mul_left ?_ hg
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 + r + s)
    have h3 : g * ((1 + r) * (r + s)) * (1 + r + s) = (1 + r) * (r + s) := by
      linear_combination ((1 + r) * (r + s)) * eg
    rw [h3] at h2
    linarith
  have low' : ∀ B, Y ≤ (f + g) * B → s ≤ B * (s + s * r - r) := by
    intro B hB
    have h := low B hB
    rw [eK, et] at h
    refine le_of_mul_le_mul_left ?_ hg2
    linarith
  have up : ∀ B, B * g ≤ (f + g) * ((1 - f) * (1 - g)) →
      B ≤ (1 + r) * (1 + s) * (r + s) / (1 + r + s) ^ 2 := by
    intro B hB
    rw [eL, e1f, e1g] at hB
    have h1 : B ≤ g ^ 2 * ((1 + r) * (1 + s) * (r + s)) := by
      refine le_of_mul_le_mul_right ?_ hg
      linarith
    have h2 : g ^ 2 = 1 / (1 + r + s) ^ 2 := by
      rw [eq_div_iff (by positivity), ← mul_pow, eg, one_pow]
    rw [h2] at h1
    calc B ≤ _ := h1
      _ = _ := by ring
  have A1 := low' A hYA
  have C1 := low' C hYC
  have A2 := up A hAD
  have C2 := up C hCD
  obtain ⟨c1, c2, c3, c4⟩ := ratio_bounds hr0 hs0 b1 b2 hK' A1 A2
  have A3 : 21 / 25 ≤ A := (lt_of_mul_lt_mul_right (c1.trans_le A1) hK'.le).le
  have C3 : 21 / 25 ≤ C := (lt_of_mul_lt_mul_right (c1.trans_le C1) hK'.le).le
  have hL' : f + g < 13 / 20 := by
    have h1 := mul_lt_mul_of_pos_left c3 hg
    rw [eL]; linarith
  have hY' : 21 / 25 * (f + g) ≤ Y := by
    have h1 : s * (f + g) ≤ Y * (s + s * r - r) := by
      have h := hYK
      rw [eK] at h
      refine le_of_mul_le_mul_left ?_ hg2
      calc g ^ 2 * (s * (f + g)) = g * (t * (f + g)) := by rw [et]; ring
        _ ≤ _ := h
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_right c1.le hL.le
    refine le_of_mul_le_mul_right ?_ hK'
    linarith
  have hm6 : 6 / 19 < m := by
    have h1 : r ≤ s * (1 + r) * m := by
      refine le_of_mul_le_mul_left ?_ hg2
      calc g ^ 2 * r = f * g := by rw [ef]; ring
        _ ≤ t * (f + g) * m := hm0
        _ = _ := by rw [eL, et]; ring
    have h2 : 0 < s * (1 + r) := by positivity
    refine lt_of_mul_lt_mul_left ?_ h2.le
    linarith
  exact angle_step hL hL' hf hg A3 C3 (C2.trans c2.le) hY' hm6 hm
    (ang (by linarith))

/-! ### From the letters `x`, `D`, `c` to the normalized numbers -/

/-- The same contradiction with `l = 1 / (1 / Da + 1 / Db + 1 / Dk)` and `(f, t, g) = l / D`.
`H` is the cap of the entries that end in `b`, and `v` is the entry `x_bk`. -/
theorem scaled_false {p q z Da Db Dk f t g l H xab xak xba v xka y : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hz : 0 < z) (hc : p + q + z = 1)
    (hDa : 0 < Da) (hDb : 0 < Db) (hDk : 0 < Dk) (hl : 0 < l)
    (ef : f * Da = l) (et : t * Db = l) (eg : g * Dk = l) (hs : f + t + g = 1)
    (hH : q * Db * H = f + g)
    (hak : 0 < xak) (hv : 0 < v) (hy : 0 < y)
    (cab : xab ≤ H) (ckb : y ≤ H) (cba : p * Da * xba ≤ 1 - f) (cka : p * Da * xka ≤ 1 - f)
    (cak : z * Dk * xak ≤ 1 - g)
    (Pabk : 1 ≤ xab * v * Dk) (Pbka : 1 ≤ v * xka * Da)
    (Pakb : 1 ≤ xak * y * Db) (Pbak : 1 ≤ xba * xak * Dk)
    (wrong : v * (y + q) ≤ (1 - z) * y)
    (Ga : 0 ≤ (1 - q) * (q * Db) + (1 - z) * (z * Dk) - 1 - p * (p * Da))
    (Gk : 0 ≤ (1 - p) * (p * Da) + (1 - q) * (q * Db) - 1 - z * (z * Dk))
    (ang : (v - p) * (p * Da - q * Db)
      ≤ (1 - z - v) * ((1 - q) * (q * Db) + (1 - z) * (z * Dk) - 1 - p * (p * Da))) :
    False := by
  have hf : 0 < f := (pos_iff_pos_of_mul_pos (ef ▸ hl)).2 hDa
  have ht : 0 < t := (pos_iff_pos_of_mul_pos (et ▸ hl)).2 hDb
  have hg : 0 < g := (pos_iff_pos_of_mul_pos (eg ▸ hl)).2 hDk
  have hH0 : 0 < H := hy.trans_le ckb
  have hw : 0 < 1 - z - v := by
    have : 0 < (1 - z - v) * y := by
      have : 0 < v * q := by positivity
      linarith
    exact (pos_iff_pos_of_mul_pos this).2 hy
  obtain ⟨m, hm⟩ : ∃ m, m = (v - p) / q := ⟨_, rfl⟩
  have qm : q * m = v - p := by rw [hm]; field_simp
  have qm' : q * (1 - m) = 1 - z - v := by linarith
  have hm1 : m < 1 := by
    have := (pos_iff_pos_of_mul_pos (by rw [qm']; exact hw : 0 < q * (1 - m))).1 hq
    linarith
  -- `t L / q = l H`
  have tL : t * (f + g) = q * (l * H) := by rw [← hH, ← et]; ring
  have tLm : t * (f + g) * m = l * H * (v - p) := by rw [tL, ← qm]; ring
  have k1 : p ≤ v * (1 - f) := by
    have h1 := mul_le_mul_of_nonneg_left cka hv.le
    have h2 := mul_le_mul_of_nonneg_left Pbka hp.le
    linarith
  have k2 : 1 ≤ H * v * Dk := by
    have := mul_le_mul_of_nonneg_right cab (mul_pos hv hDk).le
    linarith
  have k3 : q * v ≤ H * (1 - z - v) := by
    have := mul_le_mul_of_nonneg_right ckb hw.le
    linarith
  have k4 : z * Dk ≤ H * Db * (1 - g) := by
    have h1 := mul_le_mul_of_nonneg_left cak (mul_pos hH0 hDb).le
    have h2 := mul_le_mul_of_nonneg_right ckb (mul_pos hak hDb).le
    have h3 := mul_le_mul_of_nonneg_left (Pakb.trans (by linarith : _ ≤ H * (xak * Db)))
      (mul_pos hz hDk).le
    linarith
  have hg1 : 0 < 1 - g := by linarith
  have k5 : p * Da * z ≤ (1 - f) * (1 - g) := by
    have hzx : 0 < z * Dk * xak := by positivity
    have h1 := mul_le_mul cba cak hzx.le (by linarith)
    have h2 := mul_le_mul_of_nonneg_left Pbak (by positivity : 0 ≤ p * Da * z)
    linarith
  have hGa : (f + g) * (z * Dk * H)
      + f * (p * Da * H - (f + g)) * (z * Dk * H - p * Da * H) - H ^ 2 * l
      = l * H ^ 2 * ((1 - q) * (q * Db) + (1 - z) * (z * Dk) - 1 - p * (p * Da)) := by
    rw [← hH]
    linear_combination H ^ 2 * (-(q * Db * (z * Dk)) * hs
      + p * (z * Dk - p * Da + q * Db) * ef + q * (z * Dk) * et + z * (q * Db) * eg
      + l * (q * Db + z * Dk) * hc)
  refine normalized_false (A := p * Da * H) (C := z * Dk * H) (Y := H ^ 2 * l) (m := m)
    hf ht hg hs (by positivity) (by positivity) hm1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h := mul_le_mul_of_nonneg_left k1 (mul_pos hl hH0).le
    have e : f ^ 2 * (p * Da * H) = l * H * (f * p) := by rw [← ef]; ring
    rw [tLm, e]
    linarith
  · have h := mul_le_mul_of_nonneg_left k2 hg.le
    have e : f * (p * Da * H) = l * H * p := by rw [← ef]; ring
    have e' : g * (H * v * Dk) = l * H * v := by rw [← eg]; ring
    rw [tLm, e]; linarith
  · have h := mul_le_mul_of_nonneg_left k3 (mul_pos hl hH0).le
    have e : f * (p * Da * H) = l * H * p := by rw [← ef]; ring
    rw [tLm, e]
    refine le_of_mul_le_mul_left ?_ hq
    calc q * (l * H * p + l * H * (v - p)) = l * H * (q * v) := by ring
      _ ≤ _ := h
      _ = _ := by rw [← qm']; ring
  · have h := mul_le_mul_of_nonneg_left k4 (mul_pos ht hH0).le
    have e : H ^ 2 * l * (1 - g) = t * H * (H * Db * (1 - g)) := by rw [← et]; ring
    rw [e]; linarith
  · have h := mul_le_mul_of_nonneg_left k5 (by positivity : 0 ≤ H ^ 2 * l)
    have e : p * Da * H * (z * Dk * H) * g = H ^ 2 * l * (p * Da * z) := by rw [← eg]; ring
    rw [e]; exact h
  · linarith [mul_nonneg (by positivity : 0 ≤ l * H ^ 2) Ga]
  · rw [← hH]
    have h := mul_nonneg (by positivity : 0 ≤ l * H ^ 2) Gk
    have e : q * Db * H * (p * Da * H)
        + g * (z * Dk * H - q * Db * H) * (p * Da * H - z * Dk * H) - H ^ 2 * l
        = l * H ^ 2 * ((1 - p) * (p * Da) + (1 - q) * (q * Db) - 1 - z * (z * Dk)) := by
      linear_combination H ^ 2 * (-(q * Db * (p * Da)) * hs
        + z * (p * Da - z * Dk + q * Db) * eg + q * (p * Da) * et + p * (q * Db) * ef
        + l * (q * Db + p * Da) * hc)
    linarith
  · intro _
    have e : (f + g) + f * (p * Da * H - (f + g)) + g * (z * Dk * H - (f + g)) = l * H := by
      rw [← hH]
      linear_combination H * (-(q * Db) * hs + p * ef + q * et + z * eg + l * hc)
    rw [e, hGa, ← hH]
    have h := mul_le_mul_of_nonneg_left ang (by positivity : 0 ≤ l * H ^ 2)
    refine le_of_mul_le_mul_left ?_ hq
    calc q * (m * ((p * Da * H - q * Db * H) * (l * H)))
        = l * H ^ 2 * ((v - p) * (p * Da - q * Db)) := by rw [← qm]; ring
      _ ≤ _ := h
      _ = _ := by rw [← qm']; ring

/-- One product and one cap put the special entry above `c_a`. -/
theorem lt_entry {p Da Db Dk xbk xka : ℝ} (hp : 0 < p)
    (hDa : 0 < Da) (hDb : 0 < Db) (hDk : 0 < Dk) (hbk : 0 < xbk)
    (cka : p * xka * (Da * Db + Db * Dk + Dk * Da) ≤ Db + Dk)
    (Pbka : 1 ≤ xbk * xka * Da) : p < xbk := by
  have hQ : 0 < Da * Db + Db * Dk + Dk * Da := by positivity
  have h1 := mul_le_mul_of_nonneg_left cka (mul_pos hbk hDa).le
  have h2 := mul_le_mul_of_nonneg_left Pbka (mul_pos hp hQ).le
  have h3 : 0 < xbk * (Db * Dk) := by positivity
  refine lt_of_mul_lt_mul_right ?_ hQ.le
  linarith

/-- The wrong sign bounds the denominator of the angle from below. -/
theorem angle_den_ge {p q z v y : ℝ} (hz : 0 < z) (hc : p + q + z = 1) (hv : 0 < v)
    (wrong : v * (y + q) ≤ (1 - z) * y) :
    v * (v - p) ≤ (y * v + q * v + z * y - v) * (1 - z - v) := by
  have h := mul_le_mul_of_nonneg_right wrong (by positivity : 0 ≤ v + z)
  have e : v - p = q - (1 - z - v) := by linarith
  rw [e]; linarith

/-- **Four products, two pair inequalities and one angle contradict a wrong sign.**
`Q = Da Db + Db Dk + Dk Da`.  Five of the six caps are used. -/
theorem four_products_angle_false {p q z Da Db Dk xab xak xba xbk xka xkb : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hz : 0 < z) (hc : p + q + z = 1)
    (hDa : 0 < Da) (hDb : 0 < Db) (hDk : 0 < Dk)
    (hak : 0 < xak) (hbk : 0 < xbk) (hkb : 0 < xkb)
    (cab : q * xab * (Da * Db + Db * Dk + Dk * Da) ≤ Da + Dk)
    (ckb : q * xkb * (Da * Db + Db * Dk + Dk * Da) ≤ Da + Dk)
    (cba : p * xba * (Da * Db + Db * Dk + Dk * Da) ≤ Db + Dk)
    (cka : p * xka * (Da * Db + Db * Dk + Dk * Da) ≤ Db + Dk)
    (cak : z * xak * (Da * Db + Db * Dk + Dk * Da) ≤ Da + Db)
    (Pabk : 1 ≤ xab * xbk * Dk) (Pbka : 1 ≤ xbk * xka * Da)
    (Pakb : 1 ≤ xak * xkb * Db) (Pbak : 1 ≤ xba * xak * Dk)
    (Ga : 0 ≤ (1 - q) * (q * Db) + (1 - z) * (z * Dk) - 1 - p * (p * Da))
    (Gk : 0 ≤ (1 - p) * (p * Da) + (1 - q) * (q * Db) - 1 - z * (z * Dk))
    (wrong : xbk * (xkb + q) ≤ (1 - z) * xkb)
    (ang : (xkb * xbk + q * xbk + z * xkb - xbk)
        * ((1 - p) * (p * Da) + (1 - z) * (z * Dk) - 1 - q * (q * Db))
      ≤ (xkb * xbk + q * xbk + z * xkb)
        * ((1 - q) * (q * Db) + (1 - z) * (z * Dk) - 1 - p * (p * Da))) : False := by
  have hp0 : 0 ≤ xbk - p := by linarith [lt_entry hp hDa hDb hDk hbk cka Pbka]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Da * Db + Db * Dk + Dk * Da := ⟨_, rfl⟩
  rw [← hQ] at cab ckb cba cka cak
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have cap : ∀ {x c D D' D'' : ℝ}, 0 < D → c * x * Q ≤ D' + D'' →
      Q = D * (D' + D'') + D' * D'' → c * D * x ≤ 1 - D' * D'' / Q := by
    intro x c D D' D'' hD h e
    have h1 : 1 - D' * D'' / Q = D * (D' + D'') / Q := by
      rw [eq_div_iff hQ0.ne', sub_mul, div_mul_cancel₀ _ hQ0.ne']; linarith
    rw [h1, le_div_iff₀ hQ0]
    linarith [mul_le_mul_of_nonneg_left h hD.le]
  have hw : 0 < 1 - z - xbk := by
    have : 0 < (1 - z - xbk) * xkb := by
      have : 0 < xbk * q := by positivity
      linarith
    exact (pos_iff_pos_of_mul_pos this).2 hkb
  refine scaled_false (f := Db * Dk / Q) (t := Da * Dk / Q) (g := Da * Db / Q)
    (l := Da * Db * Dk / Q) (H := (Da + Dk) / (q * Q)) (xab := xab) (xak := xak) (xba := xba)
    (v := xbk) (xka := xka) (y := xkb)
    hp hq hz hc hDa hDb hDk (by positivity) (by ring) (by ring) (by ring) ?_ ?_ hak hbk hkb
    ?_ ?_ (cap hDa cba (by rw [hQ]; ring)) (cap hDa cka (by rw [hQ]; ring))
    (cap hDk cak (by rw [hQ]; ring)) Pabk Pbka Pakb Pbak wrong Ga Gk ?_
  · field_simp; rw [hQ]; ring
  · field_simp; ring
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [le_div_iff₀ (by positivity)]; linarith
  · -- the angle: first cancel the common part of the two `G`
    obtain ⟨G, hG⟩ : ∃ G, G = (1 - q) * (q * Db) + (1 - z) * (z * Dk) - 1 - p * (p * Da) :=
      ⟨_, rfl⟩
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = p * Da - q * Db := ⟨_, rfl⟩
    have e : (1 - p) * (p * Da) + (1 - z) * (z * Dk) - 1 - q * (q * Db) = G + δ := by
      rw [hG, hδ]; ring
    rw [e, ← hG] at ang
    rw [← hG] at Ga ⊢
    rw [← hδ]
    have a1 : (xkb * xbk + q * xbk + z * xkb - xbk) * δ ≤ xbk * G := by linarith
    rcases le_total δ 0 with h | h
    · linarith [mul_nonneg hp0 (by linarith : 0 ≤ -δ), mul_nonneg hw.le Ga]
    · have a2 := angle_den_ge hz hc hbk wrong
      have a3 := mul_le_mul_of_nonneg_right a2 h
      have a4 := mul_le_mul_of_nonneg_left a1 hw.le
      refine le_of_mul_le_mul_left ?_ hbk
      linarith

/-- `four_products_angle_false` with the wrong sign `n_ak ≤ 0` and the angle at `(a, b)`
written with `n_ij = 1 - 1 / (x_kj + c_j + c_k * x_kj / x_jk)`. -/
theorem four_products_angle_false' {p q z Da Db Dk xab xak xba xbk xka xkb : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hz : 0 < z) (hc : p + q + z = 1)
    (hDa : 0 < Da) (hDb : 0 < Db) (hDk : 0 < Dk)
    (hak : 0 < xak) (hbk : 0 < xbk) (hkb : 0 < xkb)
    (cab : q * xab * (Da * Db + Db * Dk + Dk * Da) ≤ Da + Dk)
    (ckb : q * xkb * (Da * Db + Db * Dk + Dk * Da) ≤ Da + Dk)
    (cba : p * xba * (Da * Db + Db * Dk + Dk * Da) ≤ Db + Dk)
    (cka : p * xka * (Da * Db + Db * Dk + Dk * Da) ≤ Db + Dk)
    (cak : z * xak * (Da * Db + Db * Dk + Dk * Da) ≤ Da + Db)
    (Pabk : 1 ≤ xab * xbk * Dk) (Pbka : 1 ≤ xbk * xka * Da)
    (Pakb : 1 ≤ xak * xkb * Db) (Pbak : 1 ≤ xba * xak * Dk)
    (Ga : 0 ≤ (1 - q) * (q * Db) + (1 - z) * (z * Dk) - 1 - p * (p * Da))
    (Gk : 0 ≤ (1 - p) * (p * Da) + (1 - q) * (q * Db) - 1 - z * (z * Dk))
    (wrong : 1 - 1 / (xbk + z + q * xbk / xkb) ≤ 0)
    (ang : 1 - 1 / (xkb + q + z * xkb / xbk) ≤ 0 ∨
      (1 - 1 / (xkb + q + z * xkb / xbk))
        * ((1 - p) * (p * Da) + (1 - z) * (z * Dk) - 1 - q * (q * Db))
      ≤ (1 - q) * (q * Db) + (1 - z) * (z * Dk) - 1 - p * (p * Da)) : False := by
  have hN : 0 < xkb + q + z * xkb / xbk := by positivity
  have hM : 0 < xbk + z + q * xbk / xkb := by positivity
  have wrong' : xbk * (xkb + q) ≤ (1 - z) * xkb := by
    have h1 : xbk + z + q * xbk / xkb ≤ 1 := by
      have h : 1 ≤ 1 / (xbk + z + q * xbk / xkb) := by linarith
      rwa [le_div_iff₀ hM, one_mul] at h
    have h2 := mul_le_mul_of_nonneg_right h1 hkb.le
    have e : (xbk + z + q * xbk / xkb) * xkb = xbk * (xkb + q) + z * xkb := by
      field_simp; ring
    linarith
  have hden : 0 < xkb * xbk + q * xbk + z * xkb := by positivity
  have en : 1 - 1 / (xkb + q + z * xkb / xbk)
      = (xkb * xbk + q * xbk + z * xkb - xbk) / (xkb * xbk + q * xbk + z * xkb) := by
    field_simp
  refine four_products_angle_false hp hq hz hc hDa hDb hDk hak hbk hkb cab ckb cba cka cak
    Pabk Pbka Pakb Pbak Ga Gk wrong' ?_
  rw [en] at ang
  rcases ang with h | h
  · have h1 := lt_entry hp hDa hDb hDk hbk cka Pbka
    have h2 := angle_den_ge hz hc hbk wrong'
    have h3 : xkb * xbk + q * xbk + z * xkb - xbk ≤ 0 := by
      rwa [div_le_iff₀ hden, zero_mul] at h
    have h4 : 0 < xbk * (xbk - p) := mul_pos hbk (by linarith)
    have hw : 0 < 1 - z - xbk := by
      have h5 : 0 < (1 - z - xbk) * xkb := by linarith [mul_pos hbk hq]
      exact (pos_iff_pos_of_mul_pos h5).2 hkb
    linarith [mul_nonneg (by linarith : 0 ≤ -(xkb * xbk + q * xbk + z * xkb - xbk)) hw.le]
  · rwa [div_mul_eq_mul_div, div_le_iff₀ hden, mul_comm _ (xkb * xbk + _ + _)] at h

end MinimalityExtra.ProductsAngle
