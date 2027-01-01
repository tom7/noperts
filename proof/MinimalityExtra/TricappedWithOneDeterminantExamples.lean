module

public import MinimalityExtra.TricappedWithOneDeterminant
public import MinimalityExtra.TricappedInequalities.Statements1

/-!
# One determinant for a tetrahedron with three caps: two examples

`ex_isLocallyRupert` is a solid with whole numbers. `isLocallyRupert_of_decimals` is a choice of the nine numbers and of the six products of `l`, `m`, `w` that are given
with seventeen digits.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews

namespace Minimality.OneDeterminant

/-! ### Examples -/

/-- A solid with whole numbers: `d₁, b₁₂, b₁₃ = 1, 1, 3/4`, `d₂, b₂₁, b₂₃ = 1, 3/2, 2/3`, `d₃, b₃₁, b₃₂ = 1, 2, 2`, and `1`, `2`, `3` at `(1,-1,-1)`,
`(1,-2,0)`, `(2,0,0)`. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![0, !₂[1, -1, -1], !₂[1, -2, 0], !₂[2, 0, 0], !₂[1 / 2, -3 / 2, -1 / 2], !₂[6 / 7, -4 / 7, 4 / 7], !₂[11 / 13, 3 / 13, -9 / 13]]

theorem ex_solid : Solid ex := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], ex j⟫ = ⟪!₂[a, c, e], ex i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], ex j⟫ < ⟪!₂[a, c, e], ex i⟫)) →
      ∃ m, IsOuterNormal ex t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ (-1) 0 (-1) ?_
  on_goal 2 => refine key _ (-6) 1 (-7) ?_
  on_goal 3 => refine key _ (-2) (-1) 1 ?_
  on_goal 4 => refine key _ (-2) (-1) 2 ?_
  on_goal 5 => refine key _ 0 1 1 ?_
  on_goal 6 => refine key _ 0 3 1 ?_
  on_goal 7 => refine key _ 2 (-1) (-1) ?_
  on_goal 8 => refine key _ 0 (-1) (-1) ?_
  on_goal 9 => refine key _ 2 1 (-3) ?_
  on_goal 10 => refine key _ 2 (-1) 3 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [ex, inner3] <;> norm_num)

theorem ex_isLocallyRupert : IsLocallyRupert (univ.image ex) := by
  refine tricappedWithOneDeterminantLocally ex 1 1 (3 / 4) 1 (3 / 2) (2 / 3) 1 2 2 ex_solid ?_ ?_ ?_ le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  iterate 3
    · show _ = _
      ext l; fin_cases l <;> norm_num [ex]
  · simp only [ex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner3]; norm_num [inner3]

/-- The numbers and the six products of a solid with decimal fractions of length 17, for all vectors with these products. -/
theorem isLocallyRupert_of_decimals (x : Fin 7 → ℝ³)
    (hS : ∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} : Finset (Finset (Fin 7))),
      ∃ m, IsOuterNormal x t m)
    (c1 : IsCapWithNumbers x 1 2 3 5 1.5108142111873284 (1.5108142111873284 * 0.97461285437030176) (1.5108142111873284 * 0.94414717216470645))
    (c2 : IsCapWithNumbers x 2 1 3 6 1.0128197911139203 (1.0128197911139203 * 1.1918759584624314) (1.0128197911139203 * 0.97869264352400531))
    (c3 : IsCapWithNumbers x 3 1 2 4 1.0003375897110205 1.2442768775185777 1.0234865405579638)
    (ww : ⟪x 3 - x 0, x 3 - x 0⟫ = 0.3166642585783781)
    (yy : ⟪(x 3 - x 0) - (x 2 - x 0), (x 3 - x 0) - (x 2 - x 0)⟫ = 0.43311661643895916)
    (zz : ⟪(x 3 - x 0) - (x 1 - x 0), (x 3 - x 0) - (x 1 - x 0)⟫ = 0.25021912498266274)
    (wy : ⟪x 3 - x 0, (x 3 - x 0) - (x 2 - x 0)⟫ = 0.21556566146503103)
    (wz : ⟪x 3 - x 0, (x 3 - x 0) - (x 1 - x 0)⟫ = 0.079754211830109931)
    (yz : ⟪(x 3 - x 0) - (x 2 - x 0), (x 3 - x 0) - (x 1 - x 0)⟫ = 0.22517613384983601) : IsLocallyRupert (univ.image x) := by
  refine tricappedWithOneDeterminantLocally x _ _ _ _ _ _ _ _ _ hS c1 c2 c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_
  have D2 : (1 : ℝ) - 1.0128197911139203 + 1.0128197911139203 * 1.1918759584624314 + 1.0128197911139203 * 0.97869264352400531 ≠ 0 := by norm_num
  have eM : x 6 - x 0 = (1 - 1.0128197911139203 + 1.0128197911139203 * 1.1918759584624314 + 1.0128197911139203 * 0.97869264352400531 : ℝ)⁻¹ •
      ((1.0128197911139203 * 1.1918759584624314 : ℝ) • (x 1 - x 0) - (1.0128197911139203 : ℝ) • (x 2 - x 0) +
        (1.0128197911139203 * 0.97869264352400531 : ℝ) • (x 3 - x 0)) := by
    rw [eq_inv_smul_iff₀ D2]
    unfold IsCapWithNumbers at c2
    linear_combination (norm := module) (-1 : ℝ) • c2
  show _ < _
  rw [eM]
  obtain ⟨y, hy⟩ : ∃ y, (x 3 - x 0) - (x 2 - x 0) = y := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, (x 3 - x 0) - (x 1 - x 0) = z := ⟨_, rfl⟩
  have e1 : x 1 - x 0 = (x 3 - x 0) - z := by rw [← hz]; abel
  have e2 : x 2 - x 0 = (x 3 - x 0) - y := by rw [← hy]; abel
  rw [hy] at yy wy yz
  rw [hz] at zz wz yz
  rw [hy, hz, e1, e2]
  generalize x 3 - x 0 = w at *
  simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm w y, real_inner_comm w z, real_inner_comm y z, ww, yy, zz, wy, wz, yz]
  norm_num

end Minimality.OneDeterminant
