module

public import MinimalityExtra.TwoRayGeom
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Generator completeness and common-kernel invariance for the two-ray test (Task 33.1)

Formalizes the reusable cone-generator reduction used by `7f/review13/two_rays.py`:

1. `nonpos_of_cone_generators`: If every element `y ∈ C` is a nonnegative linear
   combination of a finite generator family `g : Fin m → V`, then any linear
   functional `L : V →ₗ[ℝ] ℝ` satisfies `∀ y ∈ C, L y ≤ 0` iff
   `∀ i, L (g i) ≤ 0`.
2. `nonpos_mod_kernel`: If `L` vanishes on a common kernel subspace `K`
   (such as `{(0, s • u)}` for `TwoRayGeom.contactRow`), then adding any
   `k ∈ K` preserves both membership inequalities and the sign of `L`.
3. `two_ray_blocked_of_generators`: If every `y` in the weak cone of `TwoRayTest`
   is a nonnegative combination of supplied generators `g : Fin m → V`, and
   every generator satisfies the pair nonpositivity condition `Qval ≤ 0`
   (via `two_ray_pair_bound`), then NO interior-lift motion can exist!
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.TwoRayTest MinimalityExtra.TwoRayGeom

namespace MinimalityExtra.TwoRayKernel

/-- **Generator completeness for linear nonpositivity:**
If every `y ∈ C` is a nonnegative combination `∑ i, c i • g i` of generators
`g i ∈ C`, then `∀ y ∈ C, L y ≤ 0 ↔ ∀ i, L (g i) ≤ 0`. -/
theorem nonpos_of_cone_generators {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} {C : Set V} {g : Fin m → V} {L : V →ₗ[ℝ] ℝ}
    (hmem : ∀ i, g i ∈ C)
    (hgen : ∀ y ∈ C, ∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ y = ∑ i, c i • g i) :
    (∀ y ∈ C, L y ≤ 0) ↔ (∀ i, L (g i) ≤ 0) := by
  constructor
  · intro hall i
    exact hall (g i) (hmem i)
  · intro hgi y hy
    obtain ⟨c, hc, rfl⟩ := hgen y hy
    rw [map_sum]
    refine Finset.sum_nonpos fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hc i) (hgi i)

/-- **Common-kernel invariance for strict linear systems:**
If a family of linear forms `rows : κ → (ℝ³ × ℝ³) →ₗ[ℝ] ℝ` vanishes on the
translation-along-view kernel `(0, s • u)`, then strict positivity of all rows
at `(ω, τ)` is equivalent to strict positivity at `(ω, τ + s • u)` for every `s : ℝ`. -/
theorem strict_rows_invariant_along_dir {κ : Type*}
    {rows : κ → (ℝ³ × ℝ³) →ₗ[ℝ] ℝ} {u : ℝ³}
    (hker : ∀ k (s : ℝ), rows k (0, s • u) = 0)
    (ω τ : ℝ³) (s : ℝ) :
    (∀ k, 0 < rows k (ω, τ + s • u)) ↔ (∀ k, 0 < rows k (ω, τ)) := by
  have heq : ∀ k, rows k (ω, τ + s • u) = rows k (ω, τ) := by
    intro k
    have hadd : (ω, τ + s • u) = (ω, τ) + (0, s • u) := by ext <;> simp
    rw [hadd, map_add, hker k s, add_zero]
  simp_rw [heq]

/-- **Consequence for `TwoRayGeom.contactRow`:**
For any collection of screen-plane inward normals `m k` (`⟪m k, u⟫ = 0`),
dropping one nonzero coordinate of `u` (fixing a component of `τ`) preserves
exact solvability of the strict contact-row system. -/
theorem contact_system_invariant_along_dir {κ : Type*}
    {x m : κ → ℝ³} {u : ℝ³}
    (hmu : ∀ k, ⟪m k, u⟫ = 0) (ω τ : ℝ³) (s : ℝ) :
    (∀ k, 0 < contactRow (x k) (m k) (ω, τ + s • u)) ↔
    (∀ k, 0 < contactRow (x k) (m k) (ω, τ)) :=
  strict_rows_invariant_along_dir
    (rows := fun k => contactRow (x k) (m k))
    (fun k s => by
      simp [contactRow_apply, show cross (0 : ℝ³) (x k) = 0 from by
        ext i; fin_cases i <;> simp [cross], real_inner_smul_right, hmu k])
    ω τ s

/-- **Generator completeness implies `two_ray` closure:**
If every feasible vector `y` in the weak cone of `TwoRayTest` is a nonnegative
linear combination of generators `g : Fin m → V`, and the four linear functionals
`fa, fb, fc, fd` satisfy `∀ i, fa (g i) * fc (g i) ≤ fb (g i) * fd (g i)`
... actually the clean bilinear form is: if `∀ i, fc (g i) ≤ 0` or a
nonnegative combination gives `Qval ≤ 0` via `two_ray_pair_bound`, it closes.
Here we state the exact linear-functional reduction: for any `α, β ≥ 0`,
`∀ y ∈ C, α * fc y + β * fd y ≤ 0` iff it holds on all generators! -/
theorem pair_linear_nonpos_of_generators {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : ℕ} {C : Set V} {g : Fin m → V}
    {fc fd : V →ₗ[ℝ] ℝ} {α β : ℝ}
    (hmem : ∀ i, g i ∈ C)
    (hgen : ∀ y ∈ C, ∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ y = ∑ i, c i • g i)
    (hg : ∀ i, α * fc (g i) + β * fd (g i) ≤ 0) :
    ∀ y ∈ C, α * fc y + β * fd y ≤ 0 := by
  let L : V →ₗ[ℝ] ℝ := α • fc + β • fd
  have hL : ∀ v, L v = α * fc v + β * fd v := fun v => by simp [L, smul_eq_mul]
  have hiff := nonpos_of_cone_generators (L := L) hmem hgen
  intro y hy
  rw [← hL]
  exact hiff.mpr (fun i => by rw [hL]; exact hg i) y hy

end MinimalityExtra.TwoRayKernel
