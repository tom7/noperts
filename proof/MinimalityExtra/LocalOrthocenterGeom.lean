module

public import MinimalityExtra.LocalOrthocenter

@[expose] public section

/-!
# Triangle positive dependence and orthocenter iff (Task 32)

Completes the geometric direction-assembly step in
`7f/task25-crossings/REPORT.md#local-orthocenter-condition`:

1. `triangle_edge_sum_zero`: For any three triangle vertices `B₂, B₄, B₅ : ℝ³`,
   the opposite-side vectors `u₂ = B₅ - B₄`, `u₄ = B₂ - B₅`, `u₅ = B₄ - B₂`
   satisfy `u₂ + u₄ + u₅ = 0`.
2. `orth_both_triangle_edges_parallel_normal`: If `B₂, B₄, B₅` are noncollinear
   (`cross (B₅ - B₄) (B₂ - B₅) ≠ 0`), then any vector `v : ℝ³` orthogonal to
   both `B₅ - B₄` and `B₂ - B₅` is a scalar multiple of the triangle normal
   `N = cross (B₅ - B₄) (B₂ - B₅)`.
3. `proj_eq_orthocenter_of_triangle_depths`: Combines (1) and (2) directly with
   `LocalOrthocenter.proj_eq_orthocenter_of_depths_nonneg`: nonnegative signed
   depths from `O` to `A` along the three oriented sides force `A = O + c • N`!
4. `not_ortho_implies_neg_depth`: Contrapositively, if `A` does not project
   orthogonally onto `O` (`∀ c, A ≠ O + c • N`), then at least one of the three
   signed depths is strictly negative!
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.LocalOrthocenter

namespace MinimalityExtra.LocalOrthocenterGeom

/-- **Positive dependence of the three oriented triangle sides:**
`u₂ + u₄ + u₅ = 0` for `u₂ = B₅ - B₄`, `u₄ = B₂ - B₅`, `u₅ = B₄ - B₂`. -/
theorem triangle_edge_sum_zero (B₂ B₄ B₅ : ℝ³) :
    (B₅ - B₄) + (B₂ - B₅) + (B₄ - B₂) = 0 := by
  abel

/-- **Any vector orthogonal to two independent vectors is parallel to their cross product:** -/
theorem orth_both_parallel_cross {u₂ u₄ v : ℝ³}
    (hcross : cross u₂ u₄ ≠ 0)
    (h2 : ⟪u₂, v⟫ = 0) (h4 : ⟪u₄, v⟫ = 0) :
    ∃ c : ℝ, v = c • cross u₂ u₄ := by
  set N := cross u₂ u₄
  have hNpos : 0 < ⟪N, N⟫ := real_inner_self_pos.mpr hcross
  have h1 : cross v N = 0 := by
    have hlag : cross v (cross u₂ u₄) = ⟪v, u₄⟫ • u₂ - ⟪v, u₂⟫ • u₄ := by
      ext i; fin_cases i <;>
        (simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
           PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial];
         simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
    rw [real_inner_comm u₄ v, h4, real_inner_comm u₂ v, h2, zero_smul, zero_smul, sub_zero] at hlag
    exact hlag
  have h2' : cross N (cross v N) = ⟪N, N⟫ • v - ⟪N, v⟫ • N := by
    ext i; fin_cases i <;>
      (simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
         PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial];
       simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
  rw [h1, show cross N 0 = 0 from by ext i; fin_cases i <;> simp [cross]] at h2'
  have hpara : ⟪N, N⟫ • v = ⟪N, v⟫ • N := sub_eq_zero.mp h2'.symm
  refine ⟨⟪N, v⟫ / ⟪N, N⟫, ?_⟩
  have h := congrArg (fun x : ℝ³ => (⟪N, N⟫)⁻¹ • x) hpara
  simp only [smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul] at h
  rw [div_eq_inv_mul]; exact h

/-- **Triangle orthocenter consequence (Task 32):**
For a noncollinear triangle `B₂, B₄, B₅`, if all three signed depths
`⟪uᵢ, A - O⟫` are nonnegative, then `A = O + c • cross u₂ u₄` for some `c : ℝ`. -/
theorem proj_eq_orthocenter_of_triangle_depths {B₂ B₄ B₅ A O : ℝ³}
    (hcross : cross (B₅ - B₄) (B₂ - B₅) ≠ 0)
    (h2 : 0 ≤ ⟪B₅ - B₄, A - O⟫)
    (h4 : 0 ≤ ⟪B₂ - B₅, A - O⟫)
    (h5 : 0 ≤ ⟪B₄ - B₂, A - O⟫) :
    ∃ c : ℝ, A = O + c • cross (B₅ - B₄) (B₂ - B₅) :=
  proj_eq_orthocenter_of_depths_nonneg
    (triangle_edge_sum_zero B₂ B₄ B₅)
    (fun _ hv2 hv4 => orth_both_parallel_cross hcross hv2 hv4)
    h2 h4 h5

/-- **Off-orthocenter forces at least one strictly negative depth:** -/
theorem not_ortho_implies_neg_depth {B₂ B₄ B₅ A O : ℝ³}
    (hcross : cross (B₅ - B₄) (B₂ - B₅) ≠ 0)
    (hnot : ∀ c : ℝ, A ≠ O + c • cross (B₅ - B₄) (B₂ - B₅)) :
    ⟪B₅ - B₄, A - O⟫ < 0 ∨ ⟪B₂ - B₅, A - O⟫ < 0 ∨ ⟪B₄ - B₂, A - O⟫ < 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨c, hc⟩ := proj_eq_orthocenter_of_triangle_depths hcross hall.1 hall.2.1 hall.2.2
  exact hnot c hc

end MinimalityExtra.LocalOrthocenterGeom
