module

public import MinimalityExtra.MetricFootRule

@[expose] public section

/-!
# Convex intervals of metrics and strict segment pruning (Task 21)

Extends `MinimalityExtra.MetricFootRule` with interval-level preservation:

1. `isMetric_convex_combo`: Any convex combination `(1 - λ) • G₀ + λ • G₁`
   (`0 ≤ λ ≤ 1`) of two symmetric positive-definite bilinear forms is itself
   a symmetric positive-definite bilinear form!
2. `foot_strict_interior_on_segment`: If two metrics `G₀, G₁` both place the
   `G`-perpendicular foot strictly inside `(0, 1)` on the segment `[a, a + d]`
   for point `p`, then **every** metric `(1 - λ) • G₀ + λ • G₁` (`0 ≤ λ ≤ 1`)
   is positive-definite AND places the foot strictly inside `(0, 1)`!
3. `foot_endpoint_separation_iff`: The strict interior condition `t* ∈ (0, 1)`
   is equivalent to strict opposite signs of the two endpoint inner products:
   `G (a - p) d < 0` and `0 < G (a + d - p) d`.
-/

namespace MinimalityExtra.MetricFootRuleGeom

open MinimalityExtra.MetricFootRule

/-- **Convex combination of two positive-definite symmetric metrics is a metric:** -/
theorem isMetric_convex_combo {E : Type*} [AddCommGroup E] [Module ℝ E]
    {G₀ G₁ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (h0 : IsMetric G₀) (h1 : IsMetric G₁)
    {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    IsMetric ((1 - lam) • G₀ + lam • G₁) := by
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [h0.symm x y, h1.symm x y]
  · intro x hx
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have hp0 : 0 < G₀ x x := h0.pos x hx
    have hp1 : 0 < G₁ x x := h1.pos x hx
    by_cases hzero : lam = 0
    · subst hzero; simp [hp0]
    · have hl_pos : 0 < lam := lt_of_le_of_ne hl0 (Ne.symm hzero)
      nlinarith

/-- **Opposite-sign endpoint characterization of a strict interior foot `t* ∈ (0, 1)`:** -/
theorem foot_endpoint_separation_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (a p d : E) (hdd : 0 < G d d) :
    (0 < -G (a - p) d / G d d ∧ -G (a - p) d / G d d < 1) ↔
    (G (a - p) d < 0 ∧ 0 < G (a + d - p) d) := by
  have hadd : G (a + d - p) d = G (a - p) d + G d d := by
    have : a + d - p = (a - p) + d := by abel
    rw [this, map_add, LinearMap.add_apply]
  rw [hadd]
  constructor
  · rintro ⟨hlo, hhi⟩
    have h1 : 0 < -G (a - p) d := (div_pos_iff_of_pos_right hdd).mp hlo
    have h2 : -G (a - p) d < G d d := (div_lt_one hdd).mp hhi
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨div_pos (by linarith) hdd, (div_lt_one hdd).mpr (by linarith)⟩

/-- **Strict interior foot persists across an entire convex segment of metrics:**
If `G₀, G₁` are metrics both satisfying `t* ∈ (0, 1)` for `(a, p, d)` (`d ≠ 0`),
then every convex combination `G = (1 - λ) • G₀ + λ • G₁` (`0 ≤ λ ≤ 1`) is a
metric AND satisfies `t* ∈ (0, 1)`! -/
theorem foot_strict_interior_on_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    {G₀ G₁ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (h0 : IsMetric G₀) (h1 : IsMetric G₁)
    {a p d : E} (hd : d ≠ 0)
    (hi0 : G₀ (a - p) d < 0 ∧ 0 < G₀ (a + d - p) d)
    (hi1 : G₁ (a - p) d < 0 ∧ 0 < G₁ (a + d - p) d)
    {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    let G := (1 - lam) • G₀ + lam • G₁
    IsMetric G ∧ 0 < -G (a - p) d / G d d ∧ -G (a - p) d / G d d < 1 := by
  dsimp only
  set G := (1 - lam) • G₀ + lam • G₁
  have hG : IsMetric G := isMetric_convex_combo h0 h1 hl0 hl1
  have hdd : 0 < G d d := hG.pos d hd
  refine ⟨hG, (foot_endpoint_separation_iff G a p d hdd).mpr ⟨?_, ?_⟩⟩
  · show ((1 - lam) • G₀ + lam • G₁) (a - p) d < 0
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hz : lam = 0
    · subst hz; have h := hi0.1; linarith
    · have hl_pos : 0 < lam := lt_of_le_of_ne hl0 (Ne.symm hz)
      nlinarith
  · show 0 < ((1 - lam) • G₀ + lam • G₁) (a + d - p) d
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hz : lam = 0
    · subst hz; have h := hi0.2; linarith
    · have hl_pos : 0 < lam := lt_of_le_of_ne hl0 (Ne.symm hz)
      nlinarith

end MinimalityExtra.MetricFootRuleGeom
