module

public import MinimalityExtra.UniformMarginTheorem

@[expose] public section

/-!
# Screen projection, maximizing corners, and simultaneous fiber lift (Task 16)

Bridges `MinimalityExtra.UniformMarginTheorem` toward the full
uniform-margin limit argument (`7f/task5-limits/REPORT.md`):

1. `screen_proj_orth_unit`: For a unit view `u` (`‖u‖ = 1`) and any vector
   `m : ℝ³` not parallel to `u` (`m - ⟪m, u⟫ • u ≠ 0`), its normalized screen
   projection `p = ‖m - ⟪m, u⟫ • u‖⁻¹ • (m - ⟪m, u⟫ • u)` satisfies
   `⟪p, u⟫ = 0` and `‖p‖ = 1`.
2. `screen_proj_inner_eq`: For any velocity `v` and any `m` with `⟪m, u⟫ = 0`,
   the screen projection preserves inner products `⟪m - ⟪m, u⟫ • u, v⟫ = ⟪m, v⟫`.
3. `limit_corner_single_lift_of_approx`: Combines `margin_passes_to_limit`
   and `limit_corner_has_single_lift`: if every unit direction `m` in the
   nonnegative cone of `{m₁, m₂}` is approximated by a sequence of directions
   with points `x_j` on the compact segment `[a, b]` satisfying
   `⟪m_j, cross (ω_j) (x_j) + τ_j⟫ ≤ -δ` (`δ > 0`) along convergent motions
   `(ω_j, τ_j) → (ω₀, τ₀)`, then `[a, b]` has a **single** lift strictly
   inward for both `m₁` and `m₂` simultaneously!
-/

open scoped RealInnerProductSpace Topology
open Filter Minimality MinimalityExtra.UniformMarginTheorem

namespace MinimalityExtra.UniformMarginBridge

/-- **Orthogonality and unit norm of normalized screen projection:** -/
theorem screen_proj_orth_unit {u m : ℝ³}
    (hu : ‖u‖ = 1) (hnp : m - ⟪m, u⟫ • u ≠ 0) :
    let q := m - ⟪m, u⟫ • u
    let p := ‖q‖⁻¹ • q
    ⟪p, u⟫ = 0 ∧ ‖p‖ = 1 := by
  dsimp only
  have hu2 : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hqu : ⟪m - ⟪m, u⟫ • u, u⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, hu2, mul_one, sub_self]
  have hnq : ‖m - ⟪m, u⟫ • u‖ ≠ 0 := norm_ne_zero_iff.mpr hnp
  refine ⟨?_, ?_⟩
  · rw [real_inner_smul_left, hqu, mul_zero]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnq]

/-- **Screen projection leaves `⟪m, v⟫` unchanged when `m ⊥ u`:** -/
theorem screen_proj_inner_eq {u m v : ℝ³} (hm : ⟪m, u⟫ = 0) :
    ⟪m - ⟪m, u⟫ • u, v⟫ = ⟪m, v⟫ := by
  rw [hm, zero_smul, sub_zero]

/-- **Simultaneous lift on a compact corner fiber from approximating sequences:**
If `(ω_j, τ_j) → (ω₀, τ₀)` and every unit vector `m` in the nonnegative cone
of `{m₁, m₂}` is approximated by directions `dir_j → m` with lifts
`x_j = (1 - t_j) • a + t_j • b` (`t_j ∈ [0, 1]`) satisfying the uniform margin
`⟪dir_j, cross (ω_j) (x_j) + τ_j⟫ ≤ -δ` (`δ > 0`), then there exists a **single**
lift `t ∈ [0, 1]` satisfying both `⟪m₁, cross ω₀ x + τ₀⟫ < 0` and
`⟪m₂, cross ω₀ x + τ₀⟫ < 0` simultaneously! -/
theorem limit_corner_single_lift_of_approx
    {a b m₁ m₂ ω₀ τ₀ : ℝ³} {ω τ : ℕ → ℝ³} {δ : ℝ}
    (hδ : 0 < δ)
    (hω : Tendsto ω atTop (𝓝 ω₀)) (hτ : Tendsto τ atTop (𝓝 τ₀))
    (hcone_ne : ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → 0 < c₁ + c₂ → c₁ • m₁ + c₂ • m₂ ≠ 0)
    (happrox : ∀ c₁ c₂ : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → 0 < c₁ + c₂ →
      ∃ (dir : ℕ → ℝ³) (t : ℕ → ℝ),
        Tendsto dir atTop (𝓝 (‖c₁ • m₁ + c₂ • m₂‖⁻¹ • (c₁ • m₁ + c₂ • m₂))) ∧
        (∀ j, 0 ≤ t j ∧ t j ≤ 1) ∧
        (∀ j, ⟪dir j, cross (ω j) ((1 - t j) • a + t j • b) + τ j⟫ ≤ -δ)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ⟪m₁, cross ω₀ ((1 - t) • a + t • b) + τ₀⟫ < 0 ∧
      ⟪m₂, cross ω₀ ((1 - t) • a + t • b) + τ₀⟫ < 0 := by
  refine limit_corner_has_single_lift hδ hcone_ne fun c₁ c₂ hc1 hc2 hcsum => ?_
  obtain ⟨dir, t, hdir, ht, hmargin⟩ := happrox c₁ c₂ hc1 hc2 hcsum
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨t₀, ⟨ht0, ht1⟩, φ, hφ, htlim⟩ := hcomp.tendsto_subseq ht
  have hx_lim : Tendsto (fun j => (1 - t (φ j)) • a + t (φ j) • b) atTop
      (𝓝 ((1 - t₀) • a + t₀ • b)) := by
    have h1 : Tendsto (fun j => (1 - t (φ j)) • a) atTop (𝓝 ((1 - t₀) • a)) :=
      (tendsto_const_nhds.sub htlim).smul_const a
    have h2 : Tendsto (fun j => t (φ j) • b) atTop (𝓝 (t₀ • b)) :=
      htlim.smul_const b
    exact h1.add h2
  have hdir_sub : Tendsto (dir ∘ φ) atTop (𝓝 (‖c₁ • m₁ + c₂ • m₂‖⁻¹ • (c₁ • m₁ + c₂ • m₂))) :=
    hdir.comp hφ.tendsto_atTop
  have hω_sub : Tendsto (ω ∘ φ) atTop (𝓝 ω₀) := hω.comp hφ.tendsto_atTop
  have hτ_sub : Tendsto (τ ∘ φ) atTop (𝓝 τ₀) := hτ.comp hφ.tendsto_atTop
  have hle := margin_passes_to_limit hdir_sub hx_lim hω_sub hτ_sub
    (fun j => hmargin (φ j))
  exact ⟨t₀, ht0, ht1, hle⟩

end MinimalityExtra.UniformMarginBridge
