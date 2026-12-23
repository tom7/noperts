module

public import Minimality.Type29.ChamberEdgeCover

@[expose] public section

/-! The two adjacent five-rim views cover their common mixed-ray shape region,
including the exceptional axial-orthogonal metrics. -/

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- The shape region common to both five-rim tilts, with strict 2−1 depth
on the axial tie. -/
def ChamberFiveCover (N : NF29 x) : Prop :=
  ChamberQFiveCell N ∧ ChamberQOtherCell N ∧ ChamberAxialSigns N ∧
    chamberQAxis4 N ≤ 0 ∧ 0 < chamberQAxis5 N ∧ ChamberEdge21Signs N ∧
    ((P2_sp N.a2 N.b2 N.h2 N.s N.t < N.s ∧ chamberQAxis4 N < 0) ∨
      N.t < D234_sp N.a2 N.b2 N.h2 N.s N.t)

/-- The two five-rim views close the mixed-ray region whenever failure of
the first view makes the 2−1 depth positive in the nonnegative axial sector. -/
theorem lexAny_of_chamberFive_depth21 (N : NF29 x) (hOB : OB6 x)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hq : ChamberQFiveCell N) (hq' : ChamberQOtherCell N) (hs : ChamberAxialSigns N)
    (h4 : chamberQAxis4 N ≤ 0) (h5 : 0 < chamberQAxis5 N)
    (h21 : ⟪chamberQView N, N.u015_023 x⟫ ≤ 0 → 0 ≤ ⟪chamberQView N, x 3 - x 6⟫ →
      0 < ⟪chamberQView N, x 2 - x 1⟫) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  let q := chamberQView N
  have hu : ⟪q, N.u015_023 x⟫ ≤ 0 := by
    have hproj := (exists_failure015023_iff N hc).1 ⟨_, gramSchurFloor_lt_nf29 N,
      failureRows015023_of_not_lexAny N hc hf hn⟩
    unfold q chamberQView
    rw [inner_neg_left, neg_nonpos, crossingDirection015023 N]
    exact crossed015023_nonneg N hproj hs.1
  have h3n := chamberQ_axial_nonneg_of_not_lexAny N hOB hc hf hq hs h4 h5 hn
  have h21d := h21 hu h3n
  have h3 := le_antisymm
    (le_of_not_gt fun he => hn (lexAny_of_chamberQOther_depths N hq' h21d he)) h3n
  have h56 := chamberQ_depth5_pos_of_mixed N hOB h4 h5
  have hqne : q ≠ 0 := by
    intro he
    change 0 < ⟪q, x 5 - x 6⟫ at h56
    rw [he, inner_zero_left] at h56
    exact (lt_irrefl 0) h56
  have hD : 0 ≤ ⟪q, x 2 - x 3⟫ :=
    le_of_not_gt fun he => hn (lexAny_of_chamberQOther_between N hq' h21d he)
  have hV : 0 ≤ ⟪q, x 5 - x 1⟫ :=
    le_of_not_gt fun he => hn (lexAny_of_chamberQFive_tie51 N hq h56 h21d h3 he)
  exact chamber_axial_contradiction N hs hqne hu hD hV h3.le

/-- Every metric left in the common mixed-ray region has the axial
and 2−1 depth comparisons in opposite weak directions. -/
theorem chamberFive_depths_of_not_lexAny (N : NF29 x) (hOB : OB6 x)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hq : ChamberQFiveCell N) (hq' : ChamberQOtherCell N) (hs : ChamberAxialSigns N)
    (h4 : chamberQAxis4 N ≤ 0) (h5 : 0 < chamberQAxis5 N)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    0 ≤ ⟪chamberQView N, x 3 - x 6⟫ ∧ ⟪chamberQView N, x 2 - x 1⟫ ≤ 0 :=
  ⟨chamberQ_axial_nonneg_of_not_lexAny N hOB hc hf hq hs h4 h5 hn,
    le_of_not_gt fun he => hn (lexAny_of_chamberFive_depth21 N hOB hc hf hq hq' hs h4 h5
      (fun _ _ => he))⟩

/-- The fourth depth is weakly negative even on the axis-4 wall. -/
theorem chamberQ_depth4_nonpos_of_mixed (N : NF29 x) (hOB : OB6 x)
    (h4 : chamberQAxis4 N ≤ 0) (h5 : 0 ≤ chamberQAxis5 N) :
    ⟪chamberQView N, x 4 - x 6⟫ ≤ 0 := by
  have he := congrArg (fun z : ℝ³ => ⟪z, x 4 - x 6⟫) (chamberQ_scaled_coordinates N)
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm (x 4 - x 6) (x 5 - x 6)] at he
  apply nonpos_of_mul_nonpos_right _ (show 0 < S_sp N.s N.t from sub_pos.mpr N.hst)
  rw [he]
  exact add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg h4 real_inner_self_nonneg)
    (mul_nonpos_of_nonneg_of_nonpos h5 hOB.2.2)

/-- One of the three views certifies Rupert for every weak OB6 metric
on the common five-rim shape region. -/
theorem lexAny_of_chamberFiveCover (N : NF29 x) (hOB : OB6 x)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (h : ChamberFiveCover N) : LexAny29 (s0x_fac29 N.facets) := by
  obtain ⟨hq, hq', hs, h4, h5, h21, hstrict⟩ := h
  refine lexAny_of_chamberFive_depth21 N hOB hc hf hq hq' hs h4 h5 ?_
  intro _ h3
  let q := chamberQView N
  have h4d := chamberQ_depth4_nonpos_of_mixed N hOB h4 h5.le
  have h5d := chamberQ_depth5_pos_of_mixed N hOB h4 h5
  have hS : 0 < S_sp N.s N.t := sub_pos.mpr N.hst
  have hd := congrArg (fun z : ℝ³ => ⟪q, z⟫) (chamber_edge21_scaled N)
  simp only [inner_add_right, real_inner_smul_right] at hd
  have hp : 0 < S_sp N.s N.t * ⟪q, x 2 - x 1⟫ := by
    rw [hd]
    apply add_pos_of_pos_of_nonneg _ (mul_nonneg (mul_nonneg hS.le N.hh2.le) h3)
    rcases hstrict with ⟨ha, h4'⟩ | hb
    · exact add_pos_of_pos_of_nonneg
        (mul_pos_of_neg_of_neg (sub_neg.mpr ha) (chamberQ_depth4_neg_of_mixed N hOB h4' h5.le))
        (mul_nonneg (sub_nonneg.mpr h21.2) h5d.le)
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h21.1) h4d)
        (mul_pos (sub_pos.mpr hb) h5d)
  exact pos_of_mul_pos_right hp hS.le

/-- After covering the exceptional metric stratum, only the complementary
shape regions survive on this branch. -/
def Hole29R20 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R19 x N ∧ (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
    ¬ ChamberFiveCover N)

theorem type29_rupert_or_holeR20 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R20 x N :=
  (type29_rupert_or_holeR19 N hK1 hZ hOB).imp id (fun h => ⟨h, fun hc hf hh =>
    (hole29_of_hole29R7 h.1.1.1.1.1.1.1.1.1).2.2.2.2.2.1
      (lexAny_of_chamberFiveCover N hOB hc hf hh)⟩)

end Minimality.H29
