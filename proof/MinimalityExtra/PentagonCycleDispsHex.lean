module

public import MinimalityExtra.PentagonCycleDisps

@[expose] public section

/-!
# Generalized bad-displacement avoidance for pentagons and hexagons (Task 44.1)

Generalizes `PentagonCycleDisps` from pentagons (`5` bad displacements, `6` views)
to arbitrary `m` bad displacements and `m + 1` pairwise linearly independent views
in `nF⊥` — covering **both** pentagons (`m = 5`, `6` views) and hexagons
(`m = 7`, `8` views) occurring in `7f/review-bridge/REPORT.md`.

Also allows zero/missing entries in the displacement list, and connects
projected horizontal double normals directly back to `point_line_perp_unique`
and `common_perp_unique_even_parallel`!
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.PentagonCycle MinimalityExtra.PentagonCycleDisps

namespace MinimalityExtra.PentagonCycleDispsHex

/-- **General `(m + 1)`-view avoidance theorem:**
For any `m : ℕ`, any `m` displacements `v : Fin m → ℝ³` whose nonzero entries
are transverse to `nF` (`cross (v k) nF ≠ 0`), and any `m + 1` pairwise linearly
independent views `u : Fin (m + 1) → ℝ³` in `nF⊥`, at least one view `u i`
satisfies `∀ k, v k ≠ 0 → ⟪u i, v k⟫ ≠ 0`. -/
theorem views_avoid_bad_disps {m : ℕ}
    (nF : ℝ³) (u : Fin (m + 1) → ℝ³) (v : Fin m → ℝ³)
    (hun : ∀ i, ⟪u i, nF⟫ = 0)
    (hu_indep : ∀ i j : Fin (m + 1), i ≠ j → cross (u i) (u j) ≠ 0)
    (hv_trans : ∀ k : Fin m, v k ≠ 0 → cross (v k) nF ≠ 0) :
    ∃ i : Fin (m + 1), ∀ k : Fin m, v k ≠ 0 → ⟪u i, v k⟫ ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  choose f hf using hall
  have hcard : Fintype.card (Fin m) < Fintype.card (Fin (m + 1)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have h1 : v (f i) ≠ 0 ∧ ⟪u i, v (f i)⟫ = 0 := hf i
  have h2 : ⟪u j, v (f i)⟫ = 0 := by rw [hfeq]; exact (hf j).2
  have hcol := orth_both_implies_collinear (hv_trans (f i) h1.1) (hun i) h1.2 (hun j) h2
  exact hu_indep i j hij hcol

/-- **Pentagon case allowing zero/missing entries (`m = 5`, `6` views):** -/
theorem pentagon_six_views_avoid_nonzero
    {nF e : ℝ³} (htrans : ⟪e, nF⟫ ≠ 0)
    (u : Fin 6 → ℝ³) (v : Fin 5 → ℝ³)
    (hun : ∀ i, ⟪u i, nF⟫ = 0)
    (hu_indep : ∀ i j : Fin 6, i ≠ j → cross (u i) (u j) ≠ 0)
    (hv_orth : ∀ k : Fin 5, ⟪v k, e⟫ = 0) :
    ∃ i : Fin 6, ∀ k : Fin 5, v k ≠ 0 → ⟪u i, v k⟫ ≠ 0 :=
  views_avoid_bad_disps nF u v hun hu_indep
    (fun k hne => cross_ne_zero_of_perp_transverse hne (hv_orth k) htrans)

/-- **Hexagon case allowing zero/missing entries (`m = 7`, `8` views):** -/
theorem hexagon_eight_views_avoid_nonzero
    {nF e : ℝ³} (htrans : ⟪e, nF⟫ ≠ 0)
    (u : Fin 8 → ℝ³) (v : Fin 7 → ℝ³)
    (hun : ∀ i, ⟪u i, nF⟫ = 0)
    (hu_indep : ∀ i j : Fin 8, i ≠ j → cross (u i) (u j) ≠ 0)
    (hv_orth : ∀ k : Fin 7, ⟪v k, e⟫ = 0) :
    ∃ i : Fin 8, ∀ k : Fin 7, v k ≠ 0 → ⟪u i, v k⟫ ≠ 0 :=
  views_avoid_bad_disps nF u v hun hu_indep
    (fun k hne => cross_ne_zero_of_perp_transverse hne (hv_orth k) htrans)

/-- **Point-to-line forbidden displacement check:**
If a view `u` satisfies `⟪u, perpToLine B e P⟫ ≠ 0` (when `perpToLine B e P ≠ 0`),
then NO point `Q = B + t • e` on the line `B + ℝ • e` can form a nonzero
displacement `v = P - Q` orthogonal to both `u` and `e`! -/
theorem no_point_line_double_normal
    {B e P u : ℝ³} {t : ℝ}
    (he : e ≠ 0)
    (havoid : perpToLine B e P ≠ 0 → ⟪u, perpToLine B e P⟫ ≠ 0)
    (horth_e : ⟪P - (B + t • e), e⟫ = 0)
    (horth_u : ⟪u, P - (B + t • e)⟫ = 0) :
    P - (B + t • e) = 0 := by
  have heq := point_line_perp_unique he rfl horth_e
  by_contra hne
  rw [← heq] at havoid
  exact havoid hne horth_u

/-- **Line-to-line forbidden displacement check (even for parallel lines!):**
If `v₀ = (D + s₀ • e₂) - (B + t₀ • e₁)` is a known common perpendicular
displacement and `u` satisfies `v₀ ≠ 0 → ⟪u, v₀⟫ ≠ 0`, then NO pair of points
`Q₁ = B + t • e₁`, `Q₂ = D + s • e₂` can form a nonzero displacement orthogonal
to `e₁`, `e₂`, and `u`! -/
theorem no_line_line_double_normal
    {B D e₁ e₂ v₀ u : ℝ³} {t₀ s₀ t s : ℝ}
    (hv₀ : v₀ = (D + s₀ • e₂) - (B + t₀ • e₁))
    (h01 : ⟪v₀, e₁⟫ = 0) (h02 : ⟪v₀, e₂⟫ = 0)
    (havoid : v₀ ≠ 0 → ⟪u, v₀⟫ ≠ 0)
    (h1 : ⟪(D + s • e₂) - (B + t • e₁), e₁⟫ = 0)
    (h2 : ⟪(D + s • e₂) - (B + t • e₁), e₂⟫ = 0)
    (hu : ⟪u, (D + s • e₂) - (B + t • e₁)⟫ = 0) :
    (D + s • e₂) - (B + t • e₁) = 0 := by
  have heq := common_perp_unique_even_parallel rfl hv₀ h1 h2 h01 h02
  by_contra hne
  rw [← heq] at havoid
  exact havoid hne hu

/-- **Perpendicularity in `ℝ³` from vanishing horizontal projection inner product:**
If `u ∈ nF⊥` is nonzero and we view along `u`, a displacement `v = P - Q` is
orthogonal to `u` (`⟪u, v⟫ = 0`) iff `P` and `Q` project onto the same line
perpendicular to `u` in any orthonormal frame containing `u`. This states the
exact algebraic condition for a horizontal double normal along `u`. -/
theorem proj_orth_iff_inner_zero {u P Q : ℝ³} :
    ⟪u, P - Q⟫ = 0 ↔ ⟪u, P⟫ = ⟪u, Q⟫ := by
  rw [inner_sub_right, sub_eq_zero]

end MinimalityExtra.PentagonCycleDispsHex
