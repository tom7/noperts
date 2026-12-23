module

public import Minimality.PlateRule
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.Intrinsic

@[expose] public section

namespace Minimality

open scoped RealInnerProductSpace
open Finset

/-! ## L0 -/

/-! ## L1 -/

def HullComb (V : Finset ℝ³) (P : ℝ³) : Prop :=
  ∃ ν : ℝ³ → ℝ, (∀ v ∈ V, 0 ≤ ν v) ∧ ∑ v ∈ V, ν v = 1 ∧ P = ∑ v ∈ V, ν v • v

theorem hullComb_of_mem {V : Finset ℝ³} {p : ℝ³} (hp : p ∈ V) : HullComb V p := by
  classical
  refine ⟨fun v => if v = p then 1 else 0, ?_, ?_, ?_⟩
  · intro v _; dsimp only; split_ifs <;> norm_num
  · simp [hp]
  · simp [ite_smul, hp]

theorem posComb_of_bary_hull (V : Finset ℝ³) (R₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (P₁ P₂ P₃ : ℝ³) (h₁ : HullComb V P₁) (h₂ : HullComb V P₂) (h₃ : HullComb V P₃)
    (l₁ l₂ l₃ : ℝ² → ℝ) (hsum : ∀ z, l₁ z + l₂ z + l₃ z = 1)
    (hrec : ∀ z, l₁ z • proj_xy (R₂.toEuclideanLin P₁) + l₂ z • proj_xy (R₂.toEuclideanLin P₂)
      + l₃ z • proj_xy (R₂.toEuclideanLin P₃) = z)
    (x : ℝ²) (hx₁ : 0 < l₁ x) (hx₂ : 0 < l₂ x) (hx₃ : 0 < l₃ x) :
    PosComb V R₂ x := by
  classical
  obtain ⟨ν₁, hν₁, hs₁, e₁⟩ := h₁
  obtain ⟨ν₂, hν₂, hs₂, e₂⟩ := h₂
  obtain ⟨ν₃, hν₃, hs₃, e₃⟩ := h₃
  set φ : ℝ³ → ℝ² := fun w => proj_xy (R₂.toEuclideanLin w) with hφ
  have hφsum : ∀ ν : ℝ³ → ℝ, φ (∑ v ∈ V, ν v • v) = ∑ v ∈ V, ν v • φ v := by
    intro ν
    simp only [hφ, map_sum, map_smul, ← projL_apply, map_sum projL]
  have hne : V.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hs₁
  set n : ℝ := (V.card : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast hne.card_pos
  set c : ℝ² := ∑ w ∈ V, (1 / n) • φ w with hc
  set m : ℝ := min (l₁ x) (min (l₂ x) (l₃ x)) with hm
  have hmpos : 0 < m := lt_min hx₁ (lt_min hx₂ hx₃)
  set K : ℝ := |l₁ c| + |l₂ c| + |l₃ c| with hK
  have hK0 : 0 ≤ K := by positivity
  set ε : ℝ := m / (1 + K) with hε
  have hεpos : 0 < ε := by positivity
  have hεK : ε * K < m := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by linarith only [hK0, hmpos])]; linarith only [hK0, hmpos]
  have hbd : ∀ t : ℝ, |t| ≤ K → ε * t < m := by
    intro t ht
    have := neg_abs_le t
    have := le_abs_self t
    nlinarith only [hεK, hεpos, ht, this]
  have ha₁ : 0 < l₁ x - ε * l₁ c := by
    have := hbd (l₁ c) (by simp only [hK]; linarith [abs_nonneg (l₂ c), abs_nonneg (l₃ c)])
    have := min_le_left (l₁ x) (min (l₂ x) (l₃ x))
    linarith
  have ha₂ : 0 < l₂ x - ε * l₂ c := by
    have := hbd (l₂ c) (by simp only [hK]; linarith [abs_nonneg (l₁ c), abs_nonneg (l₃ c)])
    have := (min_le_right (l₁ x) (min (l₂ x) (l₃ x))).trans (min_le_left _ (l₃ x))
    linarith
  have ha₃ : 0 < l₃ x - ε * l₃ c := by
    have := hbd (l₃ c) (by simp only [hK]; linarith [abs_nonneg (l₂ c), abs_nonneg (l₁ c)])
    have := (min_le_right (l₁ x) (min (l₂ x) (l₃ x))).trans (min_le_right _ (l₃ x))
    linarith
  set a₁ := l₁ x - ε * l₁ c
  set a₂ := l₂ x - ε * l₂ c
  set a₃ := l₃ x - ε * l₃ c
  refine ⟨fun w => ε / n + a₁ * ν₁ w + a₂ * ν₂ w + a₃ * ν₃ w, ?_, ?_, ?_⟩
  · intro w hw
    have : 0 < ε / n := by positivity
    have := mul_nonneg ha₁.le (hν₁ w hw)
    have := mul_nonneg ha₂.le (hν₂ w hw)
    have := mul_nonneg ha₃.le (hν₃ w hw)
    linarith
  · simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hs₁, hs₂,
      hs₃]
    rw [← hn]
    have : n ≠ 0 := hnpos.ne'
    have h1 := hsum x
    have h2 := hsum c
    field_simp
    simp only [a₁, a₂, a₃]
    nlinarith only [h1, h2, hεpos]
  · have hcsum : ε • c = ∑ w ∈ V, (ε / n) • φ w := by
      rw [hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [smul_smul]; congr 1; field_simp
    have k1 : φ P₁ = ∑ v ∈ V, ν₁ v • φ v := by rw [e₁]; exact hφsum ν₁
    have k2 : φ P₂ = ∑ v ∈ V, ν₂ v • φ v := by rw [e₂]; exact hφsum ν₂
    have k3 : φ P₃ = ∑ v ∈ V, ν₃ v • φ v := by rw [e₃]; exact hφsum ν₃
    have goal : ∑ w ∈ V, (ε / n + a₁ * ν₁ w + a₂ * ν₂ w + a₃ * ν₃ w) • φ w
        = ε • c + a₁ • φ P₁ + a₂ • φ P₂ + a₃ • φ P₃ := by
      rw [hcsum, k1, k2, k3]
      simp only [Finset.smul_sum, add_smul, Finset.sum_add_distrib, mul_smul]
    show x = ∑ w ∈ V, (ε / n + a₁ * ν₁ w + a₂ * ν₂ w + a₃ * ν₃ w) • φ w
    rw [goal]
    have e1 := hrec x
    have e2 := hrec c
    have : ε • c = ε • (l₁ c • φ P₁ + l₂ c • φ P₂ + l₃ c • φ P₃) := by rw [e2]
    rw [smul_add, smul_add] at this
    rw [this]
    simp only [a₁, a₂, a₃, sub_smul, mul_smul]
    conv_lhs => rw [← e1]
    abel

/-! ## L2 -/

/-! ## L7 -/

end Minimality

end
