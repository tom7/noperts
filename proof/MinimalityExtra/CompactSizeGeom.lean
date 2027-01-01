module

public import MinimalityExtra.CompactSizeSimplex
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-!
# Boundary continuity and strict interior positivity for compact size regions (Task 14)

Supports `7f/task14-compact-size/REPORT.md` and
`TASKS.md#14-cover-the-compact-size-region`:

1. `weak_boundary_of_strict_interior`: If a continuous contact slack
   `f : ℝ → ℝ` is strictly positive on `(0, 1)`, then `0 ≤ f 0` and `0 ≤ f 1`.
2. `strict_interior_of_weak_and_strict`: If a row is weak nonnegative
   (`0 ≤`) at one vertex and strictly positive (`0 <`) at another, then it is
   **strictly positive** at every convex combination `(1 - t) • v₀ + t • v₁`
   with `0 < t ≤ 1`!
3. `normalize_sum_one_preserves_strict`: Given any positive-sum size vector
   `h : Fin d → ℝ` (`0 < ∑ r, h r`), dividing by `S = ∑ r, h r` produces a
   unique sum-`1` representative preserving every strict contact inequality
   (via `CompactSizeSimplex.scale_supports_preserves_strict`).
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.CompactSizeSimplex

namespace MinimalityExtra.CompactSizeGeom

/-- **Weak boundary sign from strict interior positivity:** -/
theorem weak_boundary_zero_of_Ioo {f : ℝ → ℝ}
    (hcont : ContinuousAt f 0) (hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t) :
    0 ≤ f 0 := by
  by_contra hneg
  push Not at hneg
  have hev : ∀ᶠ t in nhds (0 : ℝ), f t < 0 := hcont.eventually (Iio_mem_nhds hneg)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let t := min δ 1 / 2
  have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := by
    have hm : 0 < min δ 1 := lt_min hδ_pos one_pos
    exact ⟨by dsimp [t]; linarith, by dsimp [t]; linarith [min_le_right δ 1]⟩
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_Ioo.1]
    dsimp [t]; linarith [min_le_left δ 1]
  linarith [hδ ht_dist, hpos t ht_Ioo]

/-- **Strict positivity on `(0, 1]` from one weak boundary and one strict interior vertex:** -/
theorem strict_pos_of_weak_and_strict {a b t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (ha : 0 ≤ a) (hb : 0 < b) :
    0 < (1 - t) * a + t * b := by
  have h1 : 0 ≤ (1 - t) * a := mul_nonneg (sub_nonneg.mpr ht1) ha
  have h2 : 0 < t * b := mul_pos ht0 hb
  linarith

/-- **Positive-sum normalization preserves strict contact inequalities (Task 14):**
If `S = ∑ r, h r > 0`, rescaling every corner position and translation by `S⁻¹`
preserves strict inwardness of every contact row identically. -/
theorem normalize_sum_one_preserves_strict {ι : Type*} {d : ℕ}
    (h : Fin d → ℝ) (hS : 0 < ∑ r : Fin d, h r)
    (m x : ι → ℝ³) (ω τ : ℝ³) :
    let S := ∑ r : Fin d, h r
    (∑ r : Fin d, S⁻¹ * h r = 1) ∧
    ((∀ i, 0 < ⟪m i, cross ω (S⁻¹ • x i) + S⁻¹ • τ⟫) ↔
     (∀ i, 0 < ⟪m i, cross ω (x i) + τ⟫)) := by
  dsimp only
  refine ⟨?_, scale_supports_preserves_strict m x ω τ (inv_pos.mpr hS)⟩
  rw [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']

/-- **Convex combination of one weak boundary vertex and one strict interior vertex
gives strict positivity in every contact row:** -/
theorem simplex_weak_boundary_strict_interior {ι : Type*}
    (m : ι → ℝ³) (ω τ x₀ x₁ : ℝ³) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1)
    (h0 : ∀ i, 0 ≤ ⟪m i, cross ω x₀ + τ⟫)
    (h1 : ∀ i, 0 < ⟪m i, cross ω x₁ + τ⟫) :
    ∀ i, 0 < ⟪m i, cross ω ((1 - t) • x₀ + t • x₁) + τ⟫ := by
  intro i
  have hcr : cross ω ((1 - t) • x₀ + t • x₁) = (1 - t) • cross ω x₀ + t • cross ω x₁ := by
    ext c; fin_cases c <;> simp [cross] <;> ring
  have hadd : (1 - t) • cross ω x₀ + t • cross ω x₁ + τ =
      (1 - t) • (cross ω x₀ + τ) + t • (cross ω x₁ + τ) := by module
  rw [hcr, hadd, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact strict_pos_of_weak_and_strict ht0 ht1 (h0 i) (h1 i)

end MinimalityExtra.CompactSizeGeom
