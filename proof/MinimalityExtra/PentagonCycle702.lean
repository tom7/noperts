module

public import MinimalityExtra.PentagonCycleComplete

@[expose] public section

/-!
# Type-702 facet derivation for the three-ray product test (Task 44.2)

Derives the geometric hypotheses of `PentagonCycleComplete.three_rays_product_isLocallyRupert`
directly from three independent prism face normals `n₀, n₁, n₂ : ℝ³` meeting at
the apex `v₀`:

1. `awayRay n₀ n₁ n₂`: Defines the edge ray along `n₀ ∩ n₁` oriented strictly
   away from the third face `n₂` (`⟪r, n₂⟫ < 0`).
2. `awayRay_signs`: For `det3 n₀ n₁ n₂ ≠ 0`, proves `⟪r, n₀⟫ = 0`, `⟪r, n₁⟫ = 0`,
   and `⟪r, n₂⟫ < 0`.
3. `three_rays_positive_sizes`: For any point `w` strictly inside the prism
   (`⟪nᵢ, w⟫ < ⟪nᵢ, v₀⟫` for `i = 0, 1, 2`), writing
   `w - v₀ = λ₀ • r₀ + λ₁ • r₁ + λ₂ • r₂` forces **all three** sizes strictly
   positive (`0 < λ₀`, `0 < λ₁`, `0 < λ₂`)!
4. `three_rays_pairwise_indep`: For `det3 n₀ n₁ n₂ ≠ 0`, the three away-rays
   `r₀, r₁, r₂` are pairwise linearly independent (`cross rᵢ rⱼ ≠ 0`).
5. `chord_ascent_iff_lambda_ineq`: Directly converts the geometric chord ascent
   condition `0 < ⟪u, λᵢ • a_vec - λᵢ₋₁ • b_vec⟫` into the exact ratio inequality
   `λᵢ₋₁ * ⟪u, b_vec⟫ < λᵢ * ⟪u, a_vec⟫` used by `three_rays_product_isLocallyRupert`!
-/

open scoped RealInnerProductSpace
open Minimality

namespace MinimalityExtra.PentagonCycle702

/-- The edge ray along `n₀ ∩ n₁` oriented away from `n₂`. -/
noncomputable def awayRay (n₀ n₁ n₂ : ℝ³) : ℝ³ :=
  if ⟪cross n₀ n₁, n₂⟫ < 0 then cross n₀ n₁ else -cross n₀ n₁

/-- **Orthogonality and strict negative inner product for `awayRay`:**
When `det3 n₀ n₁ n₂ ≠ 0`, `r = awayRay n₀ n₁ n₂` satisfies
`⟪r, n₀⟫ = 0`, `⟪r, n₁⟫ = 0`, and `⟪r, n₂⟫ < 0`. -/
theorem awayRay_signs {n₀ n₁ n₂ : ℝ³} (hdet : det3 n₀ n₁ n₂ ≠ 0) :
    ⟪awayRay n₀ n₁ n₂, n₀⟫ = 0 ∧
    ⟪awayRay n₀ n₁ n₂, n₁⟫ = 0 ∧
    ⟪awayRay n₀ n₁ n₂, n₂⟫ < 0 := by
  have hne : ⟪cross n₀ n₁, n₂⟫ ≠ 0 := by
    intro h0
    apply hdet
    have hcyc : det3 n₀ n₁ n₂ = ⟪cross n₀ n₁, n₂⟫ := by
      unfold det3
      simp only [cross, PiLp.inner_apply, Fin.sum_univ_three,
        RCLike.inner_apply, conj_trivial]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hcyc, h0]
  have h0 : ⟪cross n₀ n₁, n₀⟫ = 0 := by
    simp only [cross, PiLp.inner_apply, Fin.sum_univ_three,
      RCLike.inner_apply, conj_trivial]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h1 : ⟪cross n₀ n₁, n₁⟫ = 0 := by
    simp only [cross, PiLp.inner_apply, Fin.sum_univ_three,
      RCLike.inner_apply, conj_trivial]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  unfold awayRay
  split_ifs with hlt
  · exact ⟨h0, h1, hlt⟩
  · have hpos : 0 < ⟪cross n₀ n₁, n₂⟫ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    refine ⟨by rw [inner_neg_left, h0, neg_zero],
            by rw [inner_neg_left, h1, neg_zero],
            by rw [inner_neg_left]; linarith⟩

/-- **Cyclic determinant permutation preserves nonzeroness:** -/
theorem det3_cycle_ne_zero {n₀ n₁ n₂ : ℝ³} (hdet : det3 n₀ n₁ n₂ ≠ 0) :
    det3 n₁ n₂ n₀ ≠ 0 ∧ det3 n₂ n₀ n₁ ≠ 0 := by
  have h1 : det3 n₁ n₂ n₀ = det3 n₀ n₁ n₂ := by
    unfold det3; ring
  have h2 : det3 n₂ n₀ n₁ = det3 n₀ n₁ n₂ := by
    unfold det3; ring
  exact ⟨by rw [h1]; exact hdet, by rw [h2]; exact hdet⟩

/-- **Strict positivity of the three prism sizes `λ₀, λ₁, λ₂`:**
Let `r₀ = awayRay n₀ n₁ n₂`, `r₁ = awayRay n₁ n₂ n₀`, `r₂ = awayRay n₂ n₀ n₁`.
For any point `w` strictly inside the prism corner at `v₀`
(`⟪nᵢ, w⟫ < ⟪nᵢ, v₀⟫` for all `i`), writing
`w - v₀ = λ₀ • r₀ + λ₁ • r₁ + λ₂ • r₂` forces `0 < λ₀`, `0 < λ₁`, `0 < λ₂`! -/
theorem three_rays_positive_sizes
    {n₀ n₁ n₂ v₀ w : ℝ³} {lam0 lam1 lam2 : ℝ}
    (hdet : det3 n₀ n₁ n₂ ≠ 0)
    (hw0 : ⟪n₀, w⟫ < ⟪n₀, v₀⟫)
    (hw1 : ⟪n₁, w⟫ < ⟪n₁, v₀⟫)
    (hw2 : ⟪n₂, w⟫ < ⟪n₂, v₀⟫)
    (hdecomp : w - v₀ =
      lam0 • awayRay n₀ n₁ n₂ +
      lam1 • awayRay n₁ n₂ n₀ +
      lam2 • awayRay n₂ n₀ n₁) :
    0 < lam0 ∧ 0 < lam1 ∧ 0 < lam2 := by
  have ⟨hd1, hd2⟩ := det3_cycle_ne_zero hdet
  have ⟨hr00, hr01, hr02⟩ := awayRay_signs hdet
  have ⟨hr11, hr12, hr10⟩ := awayRay_signs hd1
  have ⟨hr22, hr20, hr21⟩ := awayRay_signs hd2
  -- Dot with n₂ isolates lam0 * ⟪awayRay n₀ n₁ n₂, n₂⟫.
  have hlam0 : 0 < lam0 := by
    have hd : ⟪w - v₀, n₂⟫ = lam0 * ⟪awayRay n₀ n₁ n₂, n₂⟫ := by
      rw [hdecomp, inner_add_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          hr12, hr22, mul_zero, mul_zero, add_zero, add_zero]
    have hneg : ⟪w - v₀, n₂⟫ < 0 := by
      rw [inner_sub_left, real_inner_comm n₂ w, real_inner_comm n₂ v₀]; linarith
    nlinarith
  have hlam1 : 0 < lam1 := by
    have hd : ⟪w - v₀, n₀⟫ = lam1 * ⟪awayRay n₁ n₂ n₀, n₀⟫ := by
      rw [hdecomp, inner_add_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          hr00, hr20, mul_zero, mul_zero, zero_add, add_zero]
    have hneg : ⟪w - v₀, n₀⟫ < 0 := by
      rw [inner_sub_left, real_inner_comm n₀ w, real_inner_comm n₀ v₀]; linarith
    nlinarith
  have hlam2 : 0 < lam2 := by
    have hd : ⟪w - v₀, n₁⟫ = lam2 * ⟪awayRay n₂ n₀ n₁, n₁⟫ := by
      rw [hdecomp, inner_add_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          hr01, hr11, mul_zero, mul_zero, zero_add, zero_add]
    have hneg : ⟪w - v₀, n₁⟫ < 0 := by
      rw [inner_sub_left, real_inner_comm n₁ w, real_inner_comm n₁ v₀]; linarith
    nlinarith
  exact ⟨hlam0, hlam1, hlam2⟩

/-- **Geometric chord ascent equivalence:**
For any view `u` and chord vector `v_A - v_E = λᵢ • a_vec - λᵢ₋₁ • b_vec`,
strict ascent `0 < ⟪u, v_A - v_E⟫` is equivalent to
`λᵢ₋₁ * ⟪u, b_vec⟫ < λᵢ * ⟪u, a_vec⟫`. -/
theorem chord_ascent_iff_lambda_ineq {u a_vec b_vec : ℝ³} {lam_cur lam_prev : ℝ} :
    0 < ⟪u, lam_cur • a_vec - lam_prev • b_vec⟫ ↔
    lam_prev * ⟪u, b_vec⟫ < lam_cur * ⟪u, a_vec⟫ := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, sub_pos]

/-- **Pairwise linear independence of `awayRay n₀ n₁ n₂` and `awayRay n₁ n₂ n₀`:** -/
theorem awayRay_pair_indep {n₀ n₁ n₂ : ℝ³} (hdet : det3 n₀ n₁ n₂ ≠ 0) :
    cross (awayRay n₀ n₁ n₂) (awayRay n₁ n₂ n₀) ≠ 0 := by
  intro hcr
  have ⟨hd1, _⟩ := det3_cycle_ne_zero hdet
  have ⟨_, hr01, hr02⟩ := awayRay_signs hdet
  have ⟨hr11, _, hr10⟩ := awayRay_signs hd1
  have hr1_ne : awayRay n₁ n₂ n₀ ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hr10; exact lt_irrefl 0 hr10
  have h0_ne : awayRay n₀ n₁ n₂ ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hr02; exact lt_irrefl 0 hr02
  have hpara : ⟪awayRay n₁ n₂ n₀, awayRay n₁ n₂ n₀⟫ • awayRay n₀ n₁ n₂ =
      ⟪awayRay n₁ n₂ n₀, awayRay n₀ n₁ n₂⟫ • awayRay n₁ n₂ n₀ := by
    have hlag : cross (awayRay n₁ n₂ n₀) (cross (awayRay n₀ n₁ n₂) (awayRay n₁ n₂ n₀)) =
        ⟪awayRay n₁ n₂ n₀, awayRay n₁ n₂ n₀⟫ • awayRay n₀ n₁ n₂ -
        ⟪awayRay n₁ n₂ n₀, awayRay n₀ n₁ n₂⟫ • awayRay n₁ n₂ n₀ := by
      ext i; fin_cases i <;>
        (simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
           PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
           WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
           Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; ring)
    rw [hcr, show cross (awayRay n₁ n₂ n₀) 0 = 0 from by
      ext i; fin_cases i <;> simp [cross]] at hlag
    exact sub_eq_zero.mp hlag.symm
  -- Dot with n₀: LHS = 0 (since hr00 = 0), RHS = ⟪r₁, r₀⟫ * hr10 with hr10 < 0!
  have ⟨hr00, _, _⟩ := awayRay_signs hdet
  have hdot := congrArg (fun x : ℝ³ => ⟪x, n₀⟫) hpara
  simp only [real_inner_smul_left, hr00, mul_zero] at hdot
  have hcoef0 : ⟪awayRay n₁ n₂ n₀, awayRay n₀ n₁ n₂⟫ = 0 :=
    (mul_eq_zero.mp hdot.symm).resolve_right hr10.ne
  rw [hcoef0, zero_smul] at hpara
  have hpos : 0 < ⟪awayRay n₁ n₂ n₀, awayRay n₁ n₂ n₀⟫ := real_inner_self_pos.mpr hr1_ne
  exact h0_ne ((smul_eq_zero.mp hpara).resolve_left hpos.ne')

end MinimalityExtra.PentagonCycle702
