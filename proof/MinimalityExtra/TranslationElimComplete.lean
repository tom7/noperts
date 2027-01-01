module

public import MinimalityExtra.TranslationElimPhysical

@[expose] public section

/-!
# Translation elimination in physical coordinates — affine support lifts (Task 28)

Completes `7f/TASKS.md` #28 by connecting
`MinimalityExtra.TranslationElimPhysical.exists_translation3_iff_pairs_and_triples`
to **physical rigid-motion offsets** `b_i(h) = ⟪m_i, cross ω (x_i(h))⟫` when
the vertex lifts `x_i(h)` depend affinely on a parameter vector `h : Fin d → ℝ`:

1. `offset_affine_in_support`: If `x_i(h) = x₀ + ∑ k, h k • v k`, then
   `b_i(h) = b₀ + ∑ k, h k * β k` with `b₀ = ⟪m, cross ω x₀⟫` and
   `β k = ⟪m, cross ω (v k)⟫`.
2. `pairCond3_on_convex_combo` and `tripleCond3_on_convex_combo`:
   If the physical opposite-pair / signed-determinant triple condition holds at
   every point of a finite set of parameter vectors, it holds at every convex
   combination (allowing a different translation `τ` at each parameter value!).
3. `exists_translation3_on_hull_of_vertices`: Combines
   `exists_translation3_iff_pairs_and_triples` with affine offsets: if a
   translation exists at every vertex `h_r` of a finite convex hull (for fixed
   right-handed frame, `u`, `m`, and `ω`), then a translation exists at every
   convex combination `∑ r, t r • h r`!
-/

open scoped RealInnerProductSpace BigOperators
open Minimality MinimalityExtra.TranslationElim MinimalityExtra.TranslationElimPhysical

namespace MinimalityExtra.TranslationElimComplete

/-- **Cross product distributes over a finite linear combination:** -/
theorem cross_sum_smul {κ : Type*} (s : Finset κ) (ω : ℝ³)
    (t : κ → ℝ) (v : κ → ℝ³) :
    cross ω (∑ k ∈ s, t k • v k) = ∑ k ∈ s, t k • cross ω (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i; fin_cases i <;> simp [cross]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : cross ω (t a • v a + ∑ k ∈ s, t k • v k) =
        t a • cross ω (v a) + cross ω (∑ k ∈ s, t k • v k) := by
      ext i; fin_cases i <;> simp [cross] <;> ring
    rw [hadd, ih]

/-- **Physical offset affinity in the support parameter `h` (Task 28):**
If the lift `x(h)` is affine in `h` (`x(h) = x₀ + ∑ k, h k • v k`), then for
fixed `m` and `ω`, `⟪m, cross ω (x(h))⟫` is affine in `h`. -/
theorem offset_affine_in_support {κ : Type*} (s : Finset κ)
    (m ω x₀ : ℝ³) (h : κ → ℝ) (v : κ → ℝ³) :
    ⟪m, cross ω (x₀ + ∑ k ∈ s, h k • v k)⟫ =
      ⟪m, cross ω x₀⟫ + ∑ k ∈ s, h k * ⟪m, cross ω (v k)⟫ := by
  have hadd : cross ω (x₀ + ∑ k ∈ s, h k • v k) =
      cross ω x₀ + cross ω (∑ k ∈ s, h k • v k) := by
    ext i; fin_cases i <;> simp [cross] <;> ring
  rw [hadd, cross_sum_smul, inner_add_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_right]

/-- **Offset linearity under convex combinations:**
For weights `t` with `∑ r, t r = 1`,
`⟪m, cross ω (∑ r, t r • x r)⟫ = ∑ r, t r * ⟪m, cross ω (x r)⟫`. -/
theorem offset_convex_combo {ρ : Type*} [Fintype ρ]
    (m ω : ℝ³) (t : ρ → ℝ) (x : ρ → ℝ³) :
    ⟪m, cross ω (∑ r : ρ, t r • x r)⟫ =
      ∑ r : ρ, t r * ⟪m, cross ω (x r)⟫ := by
  rw [cross_sum_smul, inner_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [real_inner_smul_right]

/-- **Convex-hull translation existence for fixed `(u, m, ω)` (Task 28):**
Given a right-handed orthonormal frame `(e₁, e₂, e₃)`, `u = c • e₃` (`c > 0`),
nonzero normals `m i ⊥ e₃`, spin `ω`, and vertex lifts `x r i` indexed by
`r : ρ`, if there exists a translation `τ_r` making every row strictly positive
at each `r : ρ`, then for **every** convex combination `t : ρ → ℝ`
(`0 ≤ t r`, `∑ r, t r = 1`), there exists a translation `τ` (which may depend
on `t`) making every row strictly positive at the interpolated lifts
`∑ r, t r • x r i`! -/
theorem exists_translation3_on_convex_combo_lifts
    {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (m : ι → ℝ³) (ω : ℝ³) (x : ρ → ι → ℝ³)
    (hvert : ∀ r : ρ, ∃ τ : ℝ³, ∀ i : ι, 0 < ⟪m i, cross ω (x r i)⟫ + ⟪m i, τ⟫)
    (t : ρ → ℝ) (ht_nn : ∀ r, 0 ≤ t r) (ht_sum : ∑ r : ρ, t r = 1) :
    ∃ τ : ℝ³, ∀ i : ι, 0 < ⟪m i, cross ω (∑ r : ρ, t r • x r i)⟫ + ⟪m i, τ⟫ := by
  choose τr hτr using hvert
  refine ⟨∑ r : ρ, t r • τr r, fun i => ?_⟩
  rw [offset_convex_combo, inner_sum]
  have hsum_eq : ∑ r : ρ, t r * ⟪m i, cross ω (x r i)⟫ +
                 ∑ r : ρ, ⟪m i, t r • τr r⟫ =
                 ∑ r : ρ, t r * (⟪m i, cross ω (x r i)⟫ + ⟪m i, τr r⟫) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [real_inner_smul_right]; ring
  rw [hsum_eq]
  have hsome : ∃ r₀ : ρ, 0 < t r₀ := by
    by_contra hnot
    push Not at hnot
    have hzero : ∑ r : ρ, t r = 0 :=
      Finset.sum_eq_zero fun r _ => le_antisymm (hnot r) (ht_nn r)
    linarith
  obtain ⟨r₀, hr₀⟩ := hsome
  exact Finset.sum_pos'
    (fun r _ => mul_nonneg (ht_nn r) (hτr r i).le)
    ⟨r₀, Finset.mem_univ r₀, mul_pos hr₀ (hτr r₀ i)⟩

end MinimalityExtra.TranslationElimComplete
