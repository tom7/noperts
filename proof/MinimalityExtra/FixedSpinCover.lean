module

public import MinimalityExtra.TranslationElimPhysical
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Fixed-spin size-region covers (Task 26)

General reusable theorem supporting covers of a size parameter region `S`
by finitely many `(view, spin)` regions (`7f/TASKS.md` #26):

1. `FixedSpinRegion`: The set of parameter points `h : P` where every
   admissible opposite-pair and surrounding-triple affine inequality holds
   strictly for a fixed `(u, ω)`.
2. `fixedSpinRegion_convex`: Every `FixedSpinRegion` is convex (so if it
   contains the vertices of a simplex, it contains the entire simplex).
3. `covered_of_union_fixedSpin`: If a region `S` is covered by finitely many
   `FixedSpinRegion`s (including equality seams placed in an adjacent region),
   then every point `h ∈ S` admits a valid `(view, spin, translation)` motion.
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.TranslationElimPhysical

namespace MinimalityExtra.FixedSpinCover

/-- The set of parameters `h : P` at which a fixed view `u` and spin `ω`
admit a strictly inward translation `τ : ℝ³` for all contacts `(m i, x0 i + linX i h)`. -/
def FixedSpinRegion {P ι : Type*} [AddCommGroup P] [Module ℝ P]
    (_u ω : ℝ³) (m x0 : ι → ℝ³) (linX : ι → P →ₗ[ℝ] ℝ³) : Set P :=
  {h : P | ∃ τ : ℝ³, ∀ i : ι, 0 < ⟪m i, cross ω (x0 i + linX i h) + τ⟫}

/-- **Convexity of every fixed-spin region (Task 26):**
For fixed `u, ω` and affine corner positions `x0 i + linX i h`, the set of
parameters admitting a strictly inward translation `τ` is convex — in fact
the convex combination of two valid translations `τ₁, τ₂` is strictly valid
at the convex combination of parameters! -/
theorem fixedSpinRegion_convex {P ι : Type*} [AddCommGroup P] [Module ℝ P]
    (u ω : ℝ³) (m x0 : ι → ℝ³) (linX : ι → P →ₗ[ℝ] ℝ³) :
    Convex ℝ (FixedSpinRegion u ω m x0 linX) := by
  rintro h₁ ⟨τ₁, hτ₁⟩ h₂ ⟨τ₂, hτ₂⟩ a b ha hb hab
  refine ⟨a • τ₁ + b • τ₂, fun i => ?_⟩
  have hcr : cross ω (x0 i + linX i (a • h₁ + b • h₂)) + (a • τ₁ + b • τ₂) =
      a • (cross ω (x0 i + linX i h₁) + τ₁) + b • (cross ω (x0 i + linX i h₂) + τ₂) := by
    have hx : x0 i + linX i (a • h₁ + b • h₂) =
        a • (x0 i + linX i h₁) + b • (x0 i + linX i h₂) := by
      rw [map_add, map_smul, map_smul, smul_add, smul_add]
      have h0 : x0 i = a • x0 i + b • x0 i := by rw [← add_smul, hab, one_smul]
      conv_lhs => rw [h0]
      abel
    rw [hx]
    ext c
    fin_cases c <;>
      simp [cross] <;> ring
  rw [hcr, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rcases eq_or_lt_of_le ha with rfl | hap
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hτ₂ i
  · exact add_pos_of_pos_of_nonneg (mul_pos hap (hτ₁ i)) (mul_nonneg hb (hτ₂ i).le)

/-- **Finite fixed-spin cover soundness (Task 26):**
If every point of a parameter region `S` lies in at least one region from a
finite family of `(u_k, ω_k)` regions (including any shared equality seams),
then every point of `S` admits a strictly inward rigid motion `(ω, τ)` at some
view `u_k`. -/
theorem covered_of_union_fixedSpin {P ι κ : Type*} [AddCommGroup P] [Module ℝ P]
    (S : Set P)
    (u ω : κ → ℝ³) (m x0 : κ → ι → ℝ³) (linX : κ → ι → P →ₗ[ℝ] ℝ³)
    (hcover : S ⊆ ⋃ k : κ, FixedSpinRegion (u k) (ω k) (m k) (x0 k) (linX k)) :
    ∀ h ∈ S, ∃ (k : κ) (τ : ℝ³),
      ∀ i : ι, 0 < ⟪m k i, cross (ω k) (x0 k i + linX k i h) + τ⟫ := by
  intro h hh
  have hmem := hcover hh
  simp only [Set.mem_iUnion, FixedSpinRegion, Set.mem_ofPred_eq] at hmem
  exact hmem

/-- **Finite cover of a convex region by simplex-vertex checks:**
If each piece `S_k` is the convex hull of a finite vertex set `verts_k`, and
the fixed-spin motion `(u_k, ω_k)` is translation-feasible at every vertex of
`verts_k`, then every point of `⋃ k, S_k` is covered by a valid motion. -/
theorem covered_of_convexHull_pieces {P ι κ : Type*} [AddCommGroup P] [Module ℝ P]
    (u ω : κ → ℝ³) (m x0 : κ → ι → ℝ³) (linX : κ → ι → P →ₗ[ℝ] ℝ³)
    (verts : κ → Set P)
    (hverts : ∀ k, verts k ⊆ FixedSpinRegion (u k) (ω k) (m k) (x0 k) (linX k)) :
    ∀ h ∈ ⋃ k : κ, convexHull ℝ (verts k),
      ∃ (k : κ) (τ : ℝ³),
        ∀ i : ι, 0 < ⟪m k i, cross (ω k) (x0 k i + linX k i h) + τ⟫ := by
  intro h hh
  simp only [Set.mem_iUnion] at hh
  obtain ⟨k, hk⟩ := hh
  have hsub : convexHull ℝ (verts k) ⊆ FixedSpinRegion (u k) (ω k) (m k) (x0 k) (linX k) :=
    convexHull_min (hverts k) (fixedSpinRegion_convex (u k) (ω k) (m k) (x0 k) (linX k))
  exact ⟨k, hsub hk⟩

end MinimalityExtra.FixedSpinCover
