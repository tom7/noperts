module

public import Minimality.Type29FailureInterval

@[expose] public section

/-! A transverse comparison uniform in two of the corner metric directions. -/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- The 015 × 023 direction is a positive multiple of 1−0 plus a multiple
of the transverse edge 1−5 on the chamber where dG is negative. -/
theorem u015023_decomp (N : NF29 x) :
    N.u015_023 x = (-N.dG) • (x 0 - x 1) - N.D02 • (x 5 - x 1) := by
  dsimp [NF29.u015_023, NF29.dG, NF29.D02]
  nf29_vec N

/-- Complete the square in the first depth row of the 015 × 023 cone. -/
theorem u015023_square (N : NF29 x) :
    let d := x 0 - x 1
    let v := x 5 - x 1
    let l := -N.dG
    let m := N.D02
    let y := (2 * l) • d - m • v
    ⟪y, y⟫ = 4 * l * ⟪d, N.u015_023 x⟫ + m ^ 2 * ⟪v, v⟫ := by
  let d := x 0 - x 1
  let v := x 5 - x 1
  let l := -N.dG
  let m := N.D02
  change ⟪(2 * l) • d - m • v, (2 * l) • d - m • v⟫ =
    4 * l * ⟪d, N.u015_023 x⟫ + m ^ 2 * ⟪v, v⟫
  rw [u015023_decomp N]
  change ⟪(2 * l) • d - m • v, (2 * l) • d - m • v⟫ =
    4 * l * ⟪d, l • d - m • v⟫ + m ^ 2 * ⟪v, v⟫
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    ← real_inner_comm v d]
  ring

/-- A single transverse component of the first depth row can force that row
to pass, uniformly in all components of the metric unseen by this comparison. -/
theorem lexAny_of_015023_transverse (N : NF29 x)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (w : ℝ³) (hw : ⟪x 5 - x 1, w⟫ = 0)
    (hsep : N.D02 ^ 2 * ⟪x 5 - x 1, x 5 - x 1⟫ * ⟪w, w⟫ <
      4 * N.dG ^ 2 * ⟪x 0 - x 1, w⟫ ^ 2) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  let d := x 0 - x 1
  let v := x 5 - x 1
  let l := -N.dG
  let m := N.D02
  let y := (2 * l) • d - m • v
  have hl : 0 < l := neg_pos.mpr hc.1
  have hrow : ⟪d, N.u015_023 x⟫ ≤ 0 := by
    dsimp only [d]
    rw [inner_sub_left, sub_nonpos]
    exact (cone015023_of_not_lexAny N hc hf hn).1
  have hy : ⟪y, y⟫ = 4 * l * ⟪d, N.u015_023 x⟫ + m ^ 2 * ⟪v, v⟫ :=
    u015023_square N
  have hyn : ⟪y, y⟫ ≤ m ^ 2 * ⟪v, v⟫ := by
    rw [hy]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * l by positivity) hrow]
  have hyw : ⟪y, w⟫ = 2 * l * ⟪d, w⟫ := by
    change ⟪(2 * l) • d - m • v, w⟫ = _
    simp [inner_sub_left, real_inner_smul_left, show ⟪v, w⟫ = 0 from hw]
  have hcs : ⟪y, w⟫ ^ 2 ≤ (‖y‖ * ‖w‖) ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact abs_real_inner_le_norm y w
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hyw] at hcs
  have hu := hcs.trans (mul_le_mul_of_nonneg_right hyn (real_inner_self_nonneg (x := w)))
  change m ^ 2 * ⟪v, v⟫ * ⟪w, w⟫ < 4 * N.dG ^ 2 * ⟪d, w⟫ ^ 2 at hsep
  dsimp only [l] at hu
  nlinarith only [hu, hsep]

/-- A transverse vector orthogonal to 1−5, computed entirely in corner axes 4 and 5. -/
noncomputable def frontTransverse (x : Fin 7 → ℝ³) : ℝ³ :=
  let v := x 5 - x 1
  let b := x 5 - x 6
  ⟪v, v⟫ • b - ⟪b, v⟫ • v

theorem frontTransverse_orth (x : Fin 7 → ℝ³) :
    ⟪x 5 - x 1, frontTransverse x⟫ = 0 := by
  rw [frontTransverse, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (x 5 - x 6) (x 5 - x 1)]
  ring

/-- The edge 1−5 has no axial coordinate. Its transverse coefficients
are fixed by the affine shape. -/
theorem edge15_transverse (N : NF29 x) :
    x 5 - x 1 = (-(N.s / S_sp N.s N.t)) • (x 4 - x 6) +
      (1 - N.t / S_sp N.s N.t) • (x 5 - x 6) := by
  have hS : S_sp N.s N.t ≠ 0 := (sub_pos.mpr N.hst).ne'
  have he : x 1 - x 6 = (N.s / S_sp N.s N.t) • (x 4 - x 6) +
      (N.t / S_sp N.s N.t) • (x 5 - x 6) := by
    rw [div_eq_inv_mul N.s, div_eq_inv_mul N.t, ← smul_smul, ← smul_smul, ← smul_add,
      ← (nf29_q_coords N).2.1, smul_smul, inv_mul_cancel₀ hS, one_smul]
  calc
    x 5 - x 1 = (x 5 - x 6) - (x 1 - x 6) := by module
    _ = _ := by rw [he]; module

/-- Necessary comparison for a non-Rupert point on the front-diagonal chamber. -/
def FrontProjectionRes (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  let w := frontTransverse x
  4 * N.dG ^ 2 * ⟪x 0 - x 1, w⟫ ^ 2 ≤
    N.D02 ^ 2 * ⟪x 5 - x 1, x 5 - x 1⟫ * ⟪w, w⟫

theorem frontProjectionRes_of_hole (N : NF29 x) (h : Hole29R9 x N)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x)) :
    FrontProjectionRes x N := by
  apply le_of_not_gt
  intro hsep
  exact (hole29_of_hole29R7 h.1.1).2.2.2.2.2.1
    (lexAny_of_015023_transverse N hc hf (frontTransverse x) (frontTransverse_orth x) hsep)

/-- The type-29 residue with the transverse comparison on the front-diagonal chamber. -/
def Hole29R10 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R9 x N ∧ (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
    FrontProjectionRes x N)

theorem type29_rupert_or_holeR10 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R10 x N :=
  (type29_rupert_or_holeR9 N hK1 hZ hOB).imp id (fun h => ⟨h, frontProjectionRes_of_hole N h⟩)

end Minimality.H29
