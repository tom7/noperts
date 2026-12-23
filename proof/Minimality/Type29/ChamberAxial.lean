module

public import Minimality.Type29.ChamberCofactor

@[expose] public section

/-! An axial cancellation of the two-view rows, including the weak OB6 boundary. -/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- Negative of the transverse determinant of the 2−3 and 5−1 edges,
in the NF29 parametrization used by the axial cancellation. -/
def chamberAxialScale (N : NF29 x) : ℝ := -N.a2 - N.s * (N.h2 - 1)

noncomputable def chamberAxial23 (N : NF29 x) : ℝ :=
  (-N.dG) * (-N.a0 - N.s * N.h0)

noncomputable def chamberAxial3 (N : NF29 x) : ℝ :=
  chamberAxial23 N * (N.h2 - 1) - chamberAxialScale N * (-N.dG) * N.h0

noncomputable def chamberAxial51 (N : NF29 x) : ℝ :=
  chamberAxialScale N * ((N.a0 * (1 - N.h2) + N.a2 * N.h0) * N.b0 - N.a0 * N.b2) -
    chamberAxial23 N * N.b2 - chamberAxial3 N * N.t

/-- The three depth rows cancel both transverse components in a positive
combination whenever the displayed shape coefficients are positive. -/
theorem chamber_axial_identity (N : NF29 x) :
    chamberAxialScale N • N.u015_023 x =
      chamberAxial23 N • (x 2 - x 3) + chamberAxial51 N • (x 5 - x 1) -
        chamberAxial3 N • (x 3 - x 6) := by
  dsimp [chamberAxialScale, chamberAxial23, chamberAxial51, chamberAxial3, NF29.u015_023, NF29.dG]
  nf29_vec N

/-- The same three differences span the Q direction when the axial scale is nonzero. -/
theorem chamber_q_span (N : NF29 x) :
    chamberAxialScale N • chamberQView N =
      N.P4 • (x 2 - x 3) +
        (chamberAxialScale N * N.P5 - N.P4 * N.b2 - N.P4 * (N.h2 - 1) * N.t) • (x 5 - x 1) -
        (N.P4 * (N.h2 - 1)) • (x 3 - x 6) := by
  rw [chamberQView, crossingDirection015023 N]
  dsimp [chamberAxialScale, NF29.P4, NF29.P5]
  nf29_vec N

/-- The axis-5 coefficient of the Q view, scaled by s + t − 1. -/
noncomputable def chamberQAxis5 (N : NF29 x) : ℝ :=
  (N.s - 1) * N.P5 + N.t * N.P4

theorem chamberQ_scaled_coordinates (N : NF29 x) :
    S_sp N.s N.t • chamberQView N =
      chamberQAxis4 N • (x 4 - x 6) + chamberQAxis5 N • (x 5 - x 6) := by
  rw [chamberQView, crossingDirection015023 N]
  dsimp [S_sp, chamberQAxis4, chamberQAxis5, NF29.P4, NF29.P5]
  nf29_vec N

/-- Shape signs of the axial cancellation, independent of the orientation
of the Q ray in the corner plane. -/
def ChamberAxialSigns (N : NF29 x) : Prop :=
  N.h0 ≤ N.h2 ∧ 0 < chamberAxialScale N ∧ 0 < chamberAxial23 N ∧
    0 < chamberAxial51 N ∧ 0 < chamberAxial3 N

/-- A shape-only cover condition for the common two-view chamber. -/
def ChamberAxialCover (N : NF29 x) : Prop :=
  ChamberAxialSigns N ∧ 0 ≤ chamberQAxis4 N ∧ 0 ≤ chamberQAxis5 N

/-- The two rows needed at the Q view, together with the axial sign,
contradict the first view's crossed-bounds comparison. -/
theorem chamber_axial_contradiction (N : NF29 x) (h : ChamberAxialSigns N)
    (hqne : chamberQView N ≠ 0)
    (hu : ⟪chamberQView N, N.u015_023 x⟫ ≤ 0)
    (hD : 0 ≤ ⟪chamberQView N, x 2 - x 3⟫)
    (hV : 0 ≤ ⟪chamberQView N, x 5 - x 1⟫)
    (hE : ⟪chamberQView N, x 3 - x 6⟫ ≤ 0) : False := by
  obtain ⟨_, hK, hA, hB, hG⟩ := h
  let q := chamberQView N
  have he := congrArg (fun z : ℝ³ => ⟪q, z⟫) (chamber_axial_identity N)
  rw [inner_smul_right, inner_sub_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_smul_right] at he
  have hku := mul_nonpos_of_nonneg_of_nonpos hK.le hu
  have ha := mul_nonneg hA.le hD
  have hb := mul_nonneg hB.le hV
  have hg := mul_nonpos_of_nonneg_of_nonpos hG.le hE
  have hD₀ : ⟪q, x 2 - x 3⟫ = 0 :=
    (mul_eq_zero.mp (show chamberAxial23 N * ⟪q, x 2 - x 3⟫ = 0 by
      linarith only [he, hku, ha, hb, hg])).resolve_left hA.ne'
  have hV₀ : ⟪q, x 5 - x 1⟫ = 0 :=
    (mul_eq_zero.mp (show chamberAxial51 N * ⟪q, x 5 - x 1⟫ = 0 by
      linarith only [he, hku, ha, hb, hg])).resolve_left hB.ne'
  have hE₀ : ⟪q, x 3 - x 6⟫ = 0 :=
    (mul_eq_zero.mp (show chamberAxial3 N * ⟪q, x 3 - x 6⟫ = 0 by
      linarith only [he, hku, ha, hb, hg])).resolve_left hG.ne'
  have hspan := congrArg (fun z : ℝ³ => ⟪q, z⟫) (chamber_q_span N)
  rw [inner_smul_right, inner_sub_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_smul_right, hD₀, hV₀, hE₀] at hspan
  have hpos := mul_pos hK (real_inner_self_pos.mpr hqne)
  change 0 < chamberAxialScale N * ⟪q, chamberQView N⟫ at hpos
  linarith only [hspan, hpos]

/-- If all three relevant rows fail, the axial cancellation forces three
zero inner products. The spanning identity then forces the Q view to vanish.
This closes both transverse sectors and the wall where both mixed entries vanish. -/
theorem lexAny_of_chamberAxialWeakCover (N : NF29 x) (hOB : OB6 x)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hq : ChamberQWeakCell N) (h : ChamberAxialCover N) : LexAny29 (s0x_fac29 N.facets) := by
  obtain ⟨hs, h₄, h₅⟩ := h
  by_contra hn
  let q := chamberQView N
  have hband : ProjectedFailure015023 N :=
    (exists_failure015023_iff N hc).1 ⟨_, gramSchurFloor_lt_nf29 N,
      failureRows015023_of_not_lexAny N hc hf hn⟩
  have hu : ⟪q, N.u015_023 x⟫ ≤ 0 := by
    unfold q chamberQView
    rw [inner_neg_left, neg_nonpos, crossingDirection015023 N]
    exact crossed015023_nonneg N hband hs.1
  have hrows := chamberQ_weak_rows_of_not_lexAny N hq hn
  have hD : 0 ≤ ⟪q, x 2 - x 3⟫ := by
    rw [← real_inner_comm, inner_sub_left, sub_nonneg]
    exact hrows.2.2.1
  have hV : 0 ≤ ⟪q, x 5 - x 1⟫ := by
    rw [← real_inner_comm, inner_sub_left, sub_nonneg]
    exact hrows.2.1
  have hE : ⟪q, x 3 - x 6⟫ ≤ 0 := by
    have hcoords := congrArg (fun z : ℝ³ => ⟪z, x 3 - x 6⟫) (chamberQ_scaled_coordinates N)
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (x 3 - x 6) (x 4 - x 6), real_inner_comm (x 3 - x 6) (x 5 - x 6)] at hcoords
    apply nonpos_of_mul_nonpos_right _ (show 0 < S_sp N.s N.t from sub_pos.mpr N.hst)
    change S_sp N.s N.t * ⟪chamberQView N, x 3 - x 6⟫ ≤ 0
    rw [hcoords]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos h₄ hOB.1)
      (mul_nonpos_of_nonneg_of_nonpos h₅ hOB.2.1)
  have hqne : q ≠ 0 := by
    intro hz
    have hp : 0 < ⟪(s0x_fac29 N.facets).N 1, q⟫ := hq.1 1 (by decide)
    rw [hz, inner_zero_right] at hp
    exact (lt_irrefl 0) hp
  exact chamber_axial_contradiction N hs hqne hu hD hV hE

theorem lexAny_of_chamberAxialCover (N : NF29 x) (hOB : OB6 x)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hq : ChamberQCell N) (h : ChamberAxialCover N) : LexAny29 (s0x_fac29 N.facets) :=
  lexAny_of_chamberAxialWeakCover N hOB hc hf
    ⟨hq.1, fun i hi => hq.2.1 i (by
      simp only [mem_insert, mem_singleton] at hi ⊢
      tauto), (hq.2.1 8 (by decide)).le, hq.2.2⟩ h

/-- The residue after the full two-view axial cover on its shape subregion. -/
def Hole29R16 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R15 x N ∧ (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
    ChamberQCell N → ¬ ChamberAxialCover N)

theorem type29_rupert_or_holeR16 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R16 x N :=
  (type29_rupert_or_holeR15 N hK1 hZ hOB).imp id (fun h => ⟨h, fun hc hf hq hw =>
    (hole29_of_hole29R7 h.1.1.1.1.1).2.2.2.2.2.1 (lexAny_of_chamberAxialCover N hOB hc hf hq hw)⟩)

end Minimality.H29
