module

public import Minimality.Type29FrontProjection

@[expose] public section

/-! Both transverse components of the first 015 × 023 failure row. -/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S

namespace Minimality.H29

/-- The squared contributions of two orthogonal components, with denominators cleared. -/
theorem twoComponent_le (y v w : ℝ³) (h : ⟪v, w⟫ = 0) :
    ⟪w, w⟫ * ⟪y, v⟫ ^ 2 + ⟪v, v⟫ * ⟪y, w⟫ ^ 2 ≤
      ⟪y, y⟫ * ⟪v, v⟫ * ⟪w, w⟫ := by
  by_cases hv : v = 0
  · simp [hv]
  by_cases hw : w = 0
  · simp [hw]
  let A := ⟪v, v⟫
  let B := ⟪w, w⟫
  let P := ⟪y, v⟫
  let Q := ⟪y, w⟫
  let r := (A * B) • y - (B * P) • v - (A * Q) • w
  have hA : 0 < A := real_inner_self_pos.mpr hv
  have hB : 0 < B := real_inner_self_pos.mpr hw
  have hnorm : ⟪r, r⟫ = (A * B) * (⟪y, y⟫ * A * B - B * P ^ 2 - A * Q ^ 2) := by
    dsimp only [r]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      ← real_inner_comm v y, ← real_inner_comm w y, ← real_inner_comm w v, h]
    ring
  have hr := real_inner_self_nonneg (x := r)
  rw [hnorm] at hr
  have hdiff := nonneg_of_mul_nonneg_right hr (mul_pos hA hB)
  change B * P ^ 2 + A * Q ^ 2 ≤ ⟪y, y⟫ * A * B
  linarith only [hdiff]

variable {x : Fin 7 → ℝ³}

/-- With the transverse Gram block fixed, a quadratic bound on the two mixed entries.
It is the disk obtained by orthogonally projecting the completed square onto axes 4 and 5. -/
def FrontDiskRes (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  let d := x 0 - x 1
  let v := x 5 - x 1
  let w := frontTransverse x
  let l := -N.dG
  let m := N.D02
  let A := ⟪v, v⟫
  let B := ⟪w, w⟫
  B * (2 * l * ⟪d, v⟫ - m * A) ^ 2 + A * (2 * l * ⟪d, w⟫) ^ 2 ≤ m ^ 2 * A * A * B

/-- The failing first row implies the whole transverse disk bound. -/
theorem frontDiskRes_of_not_lexAny (N : NF29 x) (hc : GramCutoffCell N)
    (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : FrontDiskRes x N := by
  let d := x 0 - x 1
  let v := x 5 - x 1
  let w := frontTransverse x
  let l := -N.dG
  let m := N.D02
  let y := (2 * l) • d - m • v
  let A := ⟪v, v⟫
  let B := ⟪w, w⟫
  have hrow : ⟪d, N.u015_023 x⟫ ≤ 0 := by
    dsimp only [d]
    rw [inner_sub_left, sub_nonpos]
    exact (cone015023_of_not_lexAny N hc hf hn).1
  have hy : ⟪y, y⟫ ≤ m ^ 2 * A := by
    have hsq : ⟪y, y⟫ = 4 * l * ⟪d, N.u015_023 x⟫ + m ^ 2 * A := u015023_square N
    rw [hsq]
    exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) (neg_nonneg.mpr hc.1.le)) hrow)
  have hv : ⟪y, v⟫ = 2 * l * ⟪d, v⟫ - m * A := by
    simp only [y, A, inner_sub_left, real_inner_smul_left]
  have hw : ⟪y, w⟫ = 2 * l * ⟪d, w⟫ := by
    simp only [y, inner_sub_left, real_inner_smul_left, show ⟪v, w⟫ = 0 from frontTransverse_orth x,
      mul_zero, sub_zero]
  have h := twoComponent_le y v w (frontTransverse_orth x)
  rw [hv, hw] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hy (real_inner_self_nonneg (x := v))) (real_inner_self_nonneg (x := w)))

theorem lexAny_of_not_frontDiskRes (N : NF29 x) (hc : GramCutoffCell N)
    (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x)) (h : ¬ FrontDiskRes x N) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  exact h (frontDiskRes_of_not_lexAny N hc hf hn)

/-- The disk replaces the earlier strip bound in the definition of the residue. -/
theorem frontProjectionRes_of_disk (N : NF29 x) (h : FrontDiskRes x N) :
    FrontProjectionRes x N := by
  let A := ⟪x 5 - x 1, x 5 - x 1⟫
  let B := ⟪frontTransverse x, frontTransverse x⟫
  let P := ⟪x 0 - x 1, x 5 - x 1⟫
  let Q := ⟪x 0 - x 1, frontTransverse x⟫
  have hA : 0 < A := real_inner_self_pos.mpr
    (sub_ne_zero.mpr (fun he => absurd (N.inj he) (by decide)))
  have hB : 0 ≤ B := real_inner_self_nonneg
  change B * (2 * (-N.dG) * P - N.D02 * A) ^ 2 + A * (2 * (-N.dG) * Q) ^ 2 ≤
    N.D02 ^ 2 * A * A * B at h
  have h1 : A * (4 * N.dG ^ 2 * Q ^ 2) ≤ A * (N.D02 ^ 2 * A * B) := by
    nlinarith only [h, mul_nonneg hB (sq_nonneg (2 * (-N.dG) * P - N.D02 * A))]
  exact (mul_le_mul_iff_right₀ hA).1 h1

/-- The type-29 residue with the full transverse disk bound on the front-diagonal chamber. -/
def Hole29R11 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R9 x N ∧ (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
    FrontDiskRes x N)

theorem hole29R10_of_hole29R11 (N : NF29 x) (h : Hole29R11 x N) : Hole29R10 x N :=
  ⟨h.1, fun hc hf => frontProjectionRes_of_disk N (h.2 hc hf)⟩

theorem type29_rupert_or_holeR11 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R11 x N :=
  (type29_rupert_or_holeR9 N hK1 hZ hOB).imp id (fun h => ⟨h, fun hc hf =>
    frontDiskRes_of_not_lexAny N hc hf (hole29_of_hole29R7 h.1.1).2.2.2.2.2.1⟩)

end Minimality.H29
