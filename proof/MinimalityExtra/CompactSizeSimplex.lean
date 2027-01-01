module

public import MinimalityExtra.TranslationElimPhysical
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Simplex coverage and normalization for compact size regions (Task 14)

General reusable theorems supporting the compact ten-vertex size-region cover
(`7f/task14-compact-size/REPORT.md`):

1. `simplex_fixed_motion_strict`: If a fixed rigid motion `(ω, τ)` makes every
   contact `0 < ⟪m i, cross ω (x0 i + linX i (v k)) + τ⟫` strictly positive at
   every vertex `v k` of a simplex, then the **same** motion `(ω, τ)` makes
   every contact strictly positive throughout the entire simplex.
2. `simplex_free_translation_strict`: Direct corollary of
   `TranslationElimPhysical.exists_translation3_on_convex_combo` allowing a
   **different** translation `τ` at each point of the simplex.
3. `scale_supports_preserves_strict`: Scaling all corner positions `x i` and
   translation `τ` by a positive factor `s > 0` preserves strict inwardness of
   every contact row (justifying normalizing the size region to a compact
   polytope).
4. `simplex_mixed_motion_strict`: If each vertex `v k` uses the same spin `ω`
   and translation `τ_k = τ₀ + τLin (v k)` depending affinely on the size
   parameter, strict positivity at the simplex vertices still implies strict
   positivity throughout the entire simplex.
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.TranslationElimPhysical

namespace MinimalityExtra.CompactSizeSimplex

/-- **Positive-scaling invariance of strict contact inequalities (Task 14):**
Scaling every corner position and the translation by `s > 0` scales every
contact slack by `s`, preserving strict positivity identically. -/
theorem scale_supports_preserves_strict {ι : Type*}
    (m x : ι → ℝ³) (ω τ : ℝ³) {s : ℝ} (hs : 0 < s) :
    (∀ i, 0 < ⟪m i, cross ω (s • x i) + s • τ⟫) ↔
    (∀ i, 0 < ⟪m i, cross ω (x i) + τ⟫) := by
  refine forall_congr' fun i => ?_
  have hcr : cross ω (s • x i) = s • cross ω (x i) := by
    ext c; fin_cases c <;> simp [cross] <;> ring
  rw [hcr, ← smul_add, real_inner_smul_right]
  exact mul_pos_iff_of_pos_left hs

/-- **Fixed-motion simplex coverage (Task 14):**
With fixed view/normals `m i`, fixed rigid motion `(ω, τ)`, and affine corner
lifts `x0 i + linX i h`, strict positivity at every simplex vertex `v k`
implies strict positivity at every convex combination `∑ k, lam k • v k`. -/
theorem simplex_fixed_motion_strict {P ι κ : Type*}
    [AddCommGroup P] [Module ℝ P] [Fintype κ]
    (m x0 : ι → ℝ³) (linX : ι → P →ₗ[ℝ] ℝ³)
    (ω τ : ℝ³)
    (lam : κ → ℝ) (v : κ → P)
    (hlam0 : ∀ k, 0 ≤ lam k) (hlam1 : ∑ k, lam k = 1)
    (hverts : ∀ k i, 0 < ⟪m i, cross ω (x0 i + linX i (v k)) + τ⟫) :
    ∀ i, 0 < ⟪m i, cross ω (x0 i + linX i (∑ k, lam k • v k)) + τ⟫ := by
  intro i
  have haff : ⟪m i, cross ω (x0 i + linX i (∑ k, lam k • v k)) + τ⟫ =
      ∑ k : κ, lam k * ⟪m i, cross ω (x0 i + linX i (v k)) + τ⟫ := by
    have hcr : cross ω (x0 i + linX i (∑ k, lam k • v k)) + τ =
        ∑ k : κ, lam k • (cross ω (x0 i + linX i (v k)) + τ) := by
      have hx : x0 i + linX i (∑ k, lam k • v k) =
          ∑ k : κ, lam k • (x0 i + linX i (v k)) := by
        calc x0 i + linX i (∑ k, lam k • v k)
            = (∑ k : κ, lam k) • x0 i + ∑ k : κ, lam k • linX i (v k) := by
              rw [hlam1, one_smul, map_sum]
              congr 1; exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
          _ = ∑ k : κ, lam k • (x0 i + linX i (v k)) := by
              rw [Finset.sum_smul, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ => (smul_add _ _ _).symm
      have hτ : τ = ∑ k : κ, lam k • τ := by rw [← Finset.sum_smul, hlam1, one_smul]
      rw [hx]
      have hcross_sum : ∀ (f : κ → ℝ³), cross ω (∑ k : κ, lam k • f k) =
          ∑ k : κ, lam k • cross ω (f k) := fun f => by
        ext c
        fin_cases c <;>
          simp only [cross] <;>
          simp [Finset.mul_sum, mul_sub, mul_left_comm]
      rw [hcross_sum]
      conv_lhs => rw [show τ = ∑ k : κ, lam k • τ from hτ]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => (smul_add _ _ _).symm
    rw [hcr, inner_sum]
    exact Finset.sum_congr rfl fun k _ => real_inner_smul_right _ _ _
  rw [haff]
  have hpos_k : ∃ k : κ, 0 < lam k := by
    by_contra hall; push Not at hall
    have : ∑ k : κ, lam k ≤ 0 := Finset.sum_nonpos fun k _ => hall k
    linarith
  obtain ⟨k0, hk0⟩ := hpos_k
  exact lt_of_lt_of_le (mul_pos hk0 (hverts k0 i))
    (Finset.single_le_sum (fun k _ => mul_nonneg (hlam0 k) (hverts k i).le) (Finset.mem_univ k0))

/-- **Free-translation simplex coverage (Task 14 / Task 28):**
When each contact offset `b i` is affine in the size parameter `h`, any
strictly positive weighted combination (in particular every opposite-pair or
surrounding-triple translation-elimination test) holding at all vertices of a
simplex holds throughout the entire simplex. -/
theorem simplex_weighted_combo_strict {P ι κ : Type*}
    [AddCommGroup P] [Module ℝ P] [Fintype ι] [Fintype κ]
    (b : ι → P →ₗ[ℝ] ℝ) (c : ι → ℝ) (w : ι → ℝ)
    (lam : κ → ℝ) (v : κ → P)
    (hlam0 : ∀ k, 0 ≤ lam k) (hlam1 : ∑ k, lam k = 1)
    (hverts : ∀ k, 0 < ∑ i, w i * (b i (v k) + c i)) :
    0 < ∑ i, w i * (b i (∑ k, lam k • v k) + c i) :=
  affine_pos_on_convex_combo_const b c w lam v hlam0 hlam1 hverts

/-- **Mixed affine-translation simplex coverage (Task 14):**
With fixed spin `ω` and an affine translation `τ(h) = τ₀ + τLin h`, strict
positivity at every simplex vertex implies strict positivity throughout the
simplex. -/
theorem simplex_affine_translation_strict {P ι κ : Type*}
    [AddCommGroup P] [Module ℝ P] [Fintype κ]
    (m x0 : ι → ℝ³) (linX : ι → P →ₗ[ℝ] ℝ³)
    (ω τ₀ : ℝ³) (τLin : P →ₗ[ℝ] ℝ³)
    (lam : κ → ℝ) (v : κ → P)
    (hlam0 : ∀ k, 0 ≤ lam k) (hlam1 : ∑ k, lam k = 1)
    (hverts : ∀ k i, 0 < ⟪m i, cross ω (x0 i + linX i (v k)) + (τ₀ + τLin (v k))⟫) :
    ∀ i, 0 < ⟪m i, cross ω (x0 i + linX i (∑ k, lam k • v k)) + (τ₀ + τLin (∑ k, lam k • v k))⟫ := by
  intro i
  have haff : ⟪m i, cross ω (x0 i + linX i (∑ k, lam k • v k)) + (τ₀ + τLin (∑ k, lam k • v k))⟫ =
      ∑ k : κ, lam k * ⟪m i, cross ω (x0 i + linX i (v k)) + (τ₀ + τLin (v k))⟫ := by
    have hcr : cross ω (x0 i + linX i (∑ k, lam k • v k)) + (τ₀ + τLin (∑ k, lam k • v k)) =
        ∑ k : κ, lam k • (cross ω (x0 i + linX i (v k)) + (τ₀ + τLin (v k))) := by
      have hx : x0 i + linX i (∑ k, lam k • v k) =
          ∑ k : κ, lam k • (x0 i + linX i (v k)) := by
        calc x0 i + linX i (∑ k, lam k • v k)
            = (∑ k : κ, lam k) • x0 i + ∑ k : κ, lam k • linX i (v k) := by
              rw [hlam1, one_smul, map_sum]
              congr 1; exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
          _ = ∑ k : κ, lam k • (x0 i + linX i (v k)) := by
              rw [Finset.sum_smul, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ => (smul_add _ _ _).symm
      have hτ : τ₀ + τLin (∑ k, lam k • v k) = ∑ k : κ, lam k • (τ₀ + τLin (v k)) := by
        calc τ₀ + τLin (∑ k, lam k • v k)
            = (∑ k : κ, lam k) • τ₀ + ∑ k : κ, lam k • τLin (v k) := by
              rw [hlam1, one_smul, map_sum]
              congr 1; exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
          _ = ∑ k : κ, lam k • (τ₀ + τLin (v k)) := by
              rw [Finset.sum_smul, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ => (smul_add _ _ _).symm
      rw [hx]
      have hcross_sum : ∀ (f : κ → ℝ³), cross ω (∑ k : κ, lam k • f k) =
          ∑ k : κ, lam k • cross ω (f k) := fun f => by
        ext c
        fin_cases c <;>
          simp only [cross] <;>
          simp [Finset.mul_sum, mul_sub, mul_left_comm]
      rw [hcross_sum, hτ, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => (smul_add _ _ _).symm
    rw [hcr, inner_sum]
    exact Finset.sum_congr rfl fun k _ => real_inner_smul_right _ _ _
  rw [haff]
  have hpos_k : ∃ k : κ, 0 < lam k := by
    by_contra hall; push Not at hall
    have : ∑ k : κ, lam k ≤ 0 := Finset.sum_nonpos fun k _ => hall k
    linarith
  obtain ⟨k0, hk0⟩ := hpos_k
  exact lt_of_lt_of_le (mul_pos hk0 (hverts k0 i))
    (Finset.single_le_sum (fun k _ => mul_nonneg (hlam0 k) (hverts k i).le) (Finset.mem_univ k0))

end MinimalityExtra.CompactSizeSimplex
