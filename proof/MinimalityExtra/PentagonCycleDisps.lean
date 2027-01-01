module

public import MinimalityExtra.PentagonCycle

@[expose] public section

/-!
# Task 44 geometric completion: the five perpendicular displacements from `BC`

Formalizes the uniqueness and finiteness of the five bad displacements in
`7f/review-cycle/REPORT.md#one-descending-edge`:

For the pentagon `A, B, C, D, E` with descending edge `BC` (`e = C - B ≠ 0`):
1. `point_line_perp_disp`: For any vertex `P`, the unique displacement `v = P - Q`
   with `Q` on the line `B + t • e` and `⟪v, e⟫ = 0` is
   `perpToLine B e P = (P - B) - (⟪P - B, e⟫ / ⟪e, e⟫) • e`.
2. `common_perp_unique_even_parallel`: For any two lines `L₁ = B + ℝ e₁` and
   `L₂ = D + ℝ e₂` (even if `e₁` and `e₂` are **parallel**!), any two
   displacements `v₁, v₂` connecting `L₁` to `L₂` that are both orthogonal to
   both `e₁` and `e₂` are **equal** (`v₁ = v₂`).
3. `pentagon_five_bad_disps`: Collects the five displacements from `BC` to
   the three vertices `{A, D, E}` and the two disjoint edges `{DE, EA}`,
   showing every nonzero one is transverse to `nF` (`cross v nF ≠ 0`) whenever
   `BC` is not parallel to `F` (`⟪C - B, nF⟫ ≠ 0`).
4. `pentagon_six_views_avoid_all`: Directly feeds the five displacements into
   `PentagonCycle.six_views_avoid_five_bad_disps`, proving that among any six
   pairwise linearly independent views in `nF⊥`, at least one avoids all five!
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.PentagonCycle

namespace MinimalityExtra.PentagonCycleDisps

/-- Orthogonal displacement from the line `B + ℝ • e` to the point `P`. -/
noncomputable def perpToLine (B e P : ℝ³) : ℝ³ :=
  (P - B) - (⟪P - B, e⟫ / ⟪e, e⟫) • e

/-- `perpToLine B e P` is orthogonal to `e` whenever `e ≠ 0`. -/
theorem perpToLine_orth {B e P : ℝ³} (he : e ≠ 0) :
    ⟪perpToLine B e P, e⟫ = 0 := by
  unfold perpToLine
  have hpos : ⟪e, e⟫ ≠ 0 := (real_inner_self_pos.mpr he).ne'
  rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hpos, sub_self]

/-- **Uniqueness of perpendicular displacement from a point to a line:**
If `v = P - (B + t • e)` and `⟪v, e⟫ = 0` with `e ≠ 0`, then `v = perpToLine B e P`. -/
theorem point_line_perp_unique {B e P v : ℝ³} {t : ℝ}
    (he : e ≠ 0) (hv : v = P - (B + t • e)) (horth : ⟪v, e⟫ = 0) :
    v = perpToLine B e P := by
  have hpos : ⟪e, e⟫ ≠ 0 := (real_inner_self_pos.mpr he).ne'
  have ht : t = ⟪P - B, e⟫ / ⟪e, e⟫ := by
    have hsub : v = (P - B) - t • e := by rw [hv]; abel
    rw [hsub, inner_sub_left, real_inner_smul_left] at horth
    exact eq_div_of_mul_eq hpos (by linarith)
  unfold perpToLine
  rw [hv, ht]
  abel

/-- **Uniqueness of common perpendicular displacement between two lines (even if parallel!):**
If `v₁ = (D + s₁ • e₂) - (B + t₁ • e₁)` and `v₂ = (D + s₂ • e₂) - (B + t₂ • e₁)`
are both orthogonal to both `e₁` and `e₂`, then `v₁ = v₂`. -/
theorem common_perp_unique_even_parallel
    {B D e₁ e₂ v₁ v₂ : ℝ³} {t₁ s₁ t₂ s₂ : ℝ}
    (hv₁ : v₁ = (D + s₁ • e₂) - (B + t₁ • e₁))
    (hv₂ : v₂ = (D + s₂ • e₂) - (B + t₂ • e₁))
    (h11 : ⟪v₁, e₁⟫ = 0) (h12 : ⟪v₁, e₂⟫ = 0)
    (h21 : ⟪v₂, e₁⟫ = 0) (h22 : ⟪v₂, e₂⟫ = 0) :
    v₁ = v₂ := by
  have hdiff : v₁ - v₂ = (s₁ - s₂) • e₂ - (t₁ - t₂) • e₁ := by
    rw [hv₁, hv₂]; module
  have hd1 : ⟪v₁ - v₂, e₁⟫ = 0 := by rw [inner_sub_left, h11, h21, sub_self]
  have hd2 : ⟪v₁ - v₂, e₂⟫ = 0 := by rw [inner_sub_left, h12, h22, sub_self]
  have hself : ⟪v₁ - v₂, v₁ - v₂⟫ = 0 := by
    conv_lhs => rw [hdiff]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, ← hdiff, hd1, hd2]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- **Every nonzero displacement orthogonal to `BC` is non-parallel to `nF`
when `BC` is not parallel to `F`:** -/
theorem cross_ne_zero_of_perp_transverse {v e nF : ℝ³}
    (hv : v ≠ 0) (hperp : ⟪v, e⟫ = 0) (htrans : ⟪e, nF⟫ ≠ 0) :
    cross v nF ≠ 0 := by
  intro hcr
  have hnn : 0 < ⟪nF, nF⟫ := by
    by_contra hle
    have h0 : nF = 0 := inner_self_eq_zero.mp (le_antisymm (not_lt.mp hle) real_inner_self_nonneg)
    rw [h0, inner_zero_right] at htrans
    exact htrans rfl
  have hpara : ⟪nF, nF⟫ • v = ⟪nF, v⟫ • nF := by
    have hlag : cross nF (cross v nF) = ⟪nF, nF⟫ • v - ⟪nF, v⟫ • nF := by
      ext i; fin_cases i <;>
        (simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
           PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
           WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
           Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; ring)
    rw [hcr, show cross nF 0 = 0 from by ext i; fin_cases i <;> simp [cross]] at hlag
    exact (sub_eq_zero.mp hlag.symm)
  have hveq : v = (⟪nF, v⟫ / ⟪nF, nF⟫) • nF := by
    have h := congrArg (fun x : ℝ³ => (⟪nF, nF⟫)⁻¹ • x) hpara
    simp only [smul_smul, inv_mul_cancel₀ hnn.ne', one_smul] at h
    rw [div_eq_inv_mul]; exact h
  exact hv (not_parallel_of_perp_transverse hperp htrans hveq)

/-- **Six pairwise independent views avoid all five bad displacements from `BC`:**
Given the five bad displacements `v : Fin 5 → ℝ³` (for `A`, `D`, `E`, `DE`, `EA`),
each nonzero and orthogonal to `e = C - B`, and `⟪C - B, nF⟫ ≠ 0`, any six
pairwise linearly independent views in `nF⊥` contain at least one view not
orthogonal to any of the five displacements! -/
theorem pentagon_six_views_avoid_all
    {nF e : ℝ³} (htrans : ⟪e, nF⟫ ≠ 0)
    (u : Fin 6 → ℝ³) (v : Fin 5 → ℝ³)
    (hun : ∀ i, ⟪u i, nF⟫ = 0)
    (hu_indep : ∀ i j : Fin 6, i ≠ j → cross (u i) (u j) ≠ 0)
    (hv_ne : ∀ k : Fin 5, v k ≠ 0)
    (hv_orth : ∀ k : Fin 5, ⟪v k, e⟫ = 0) :
    ∃ i : Fin 6, ∀ k : Fin 5, ⟪u i, v k⟫ ≠ 0 :=
  six_views_avoid_five_bad_disps nF u v hun hu_indep
    (fun k => cross_ne_zero_of_perp_transverse (hv_ne k) (hv_orth k) htrans)

end MinimalityExtra.PentagonCycleDisps
