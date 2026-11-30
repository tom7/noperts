module

public import Minimality.Type29ChamberTieChoice

@[expose] public section

/-! Choose the five-rim tilt at an axial tie by its second-level depth sign. -/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- One strict transverse coefficient ensures the 2−1 comparison stays
strict even on the axial tie. -/
def ChamberEdge21Strict (N : NF29 x) : Prop :=
  ChamberEdge21Signs N ∧
    (P2_sp N.a2 N.b2 N.h2 N.s N.t < N.s ∨ N.t < D234_sp N.a2 N.b2 N.h2 N.s N.t)

theorem chamber_depth21_pos_at_tie (N : NF29 x) (hOB : OB6 x)
    (h4 : chamberQAxis4 N < 0) (h5 : 0 < chamberQAxis5 N)
    (h21 : ChamberEdge21Strict N) (h3 : ⟪chamberQView N, x 3 - x 6⟫ = 0) :
    0 < ⟪chamberQView N, x 2 - x 1⟫ := by
  let q := chamberQView N
  have h4d := chamberQ_depth4_neg_of_mixed N hOB h4 h5.le
  have h5d := chamberQ_depth5_pos_of_mixed N hOB h4.le h5
  have hS : 0 < S_sp N.s N.t := sub_pos.mpr N.hst
  have hd := congrArg (fun z : ℝ³ => ⟪q, z⟫) (chamber_edge21_scaled N)
  simp only [inner_add_right, real_inner_smul_right, show ⟪q, x 3 - x 6⟫ = 0 from h3,
    mul_zero, add_zero] at hd
  have hp : 0 < S_sp N.s N.t * ⟪q, x 2 - x 1⟫ := by
    rw [hd]
    rcases h21.2 with hs | ht
    · exact add_pos_of_pos_of_nonneg
        (mul_pos_of_neg_of_neg (sub_neg.mpr hs) h4d) (mul_nonneg (sub_nonneg.mpr h21.1.2) h5d.le)
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h21.1.1) h4d.le) (mul_pos (sub_pos.mpr ht) h5d)
  by_contra hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hS.le (le_of_not_gt hn))) hp

/-- The ray perpendicular to the axial edge admits one of the two useful
tilts unless the axial edge is perpendicular to the whole quad plane. -/
theorem chamberQ_axial_orthogonality_of_hole (N : NF29 x) (hOB : OB6 x) (h : Hole29R18 x N)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hq : ChamberQFiveCell N) (hq' : ChamberQOtherCell N) (hs : ChamberAxialSigns N)
    (h4 : chamberQAxis4 N < 0) (h5 : 0 < chamberQAxis5 N) (h21 : ChamberEdge21Strict N) :
    ⟪x 3 - x 6, x 4 - x 6⟫ = 0 ∧ ⟪x 3 - x 6, x 5 - x 6⟫ = 0 := by
  let q := chamberQView N
  let e := x 3 - x 6
  have htie : ⟪q, e⟫ = 0 := h.2 hc hf hq hq' hs h4 h5 h21.1
  have hp := chamberQ_depth5_pos_of_mixed N hOB h4.le h5
  have hqne : q ≠ 0 := by
    intro he
    change 0 < ⟪q, x 5 - x 6⟫ at hp
    rw [he, inner_zero_left] at hp
    exact (lt_irrefl 0) hp
  have hn := (hole29_of_hole29R7 h.1.1.1.1.1.1.1.1).2.2.2.2.2.1
  by_contra horth
  have hmixed : ⟪x 3 - x 6, x 4 - x 6⟫ ≠ 0 ∨ ⟪x 3 - x 6, x 5 - x 6⟫ ≠ 0 :=
    not_and_or.mp horth
  obtain ⟨d, hd0, hd⟩ := exists_chamber_axial_tie_tilt N hqne htie hmixed
  have heq : ⟪x 3, q⟫ = ⟪x 6, q⟫ := by
    change ⟪q, x 3 - x 6⟫ = 0 at htie
    rw [← real_inner_comm, inner_sub_left] at htie
    exact sub_eq_zero.mp htie
  rcases hd with ⟨hd5, he⟩ | ⟨hd5, he⟩
  · apply hn (lexAny_of_chamberQOther_lexDepth N hq' d hd0 hd5
      (chamber_depth21_pos_at_tie N hOB h4 h5 h21 htie) _)
    right
    refine ⟨sub_eq_zero.mpr heq, Or.inl ?_⟩
    change 0 < ⟪x 3, d⟫ - ⟪x 6, d⟫
    change 0 < ⟪x 3 - x 6, d⟫ at he
    rwa [inner_sub_left] at he
  · have hlex : Minimality.LexCell.LexLt3 (⟪x 3, q⟫, ⟪x 3, d⟫, 0) (⟪x 6, q⟫, ⟪x 6, d⟫, 0) := by
      right
      refine ⟨sub_eq_zero.mpr heq.symm, Or.inl ?_⟩
      change 0 < ⟪x 6, d⟫ - ⟪x 3, d⟫
      change ⟪x 3 - x 6, d⟫ < 0 at he
      rw [inner_sub_left, sub_neg] at he
      exact sub_pos.mpr he
    obtain ⟨hD,hV⟩ := chamberQFive_rows_of_lexDepth N hq d hd0 hd5 hp hlex hn
    have hu : ⟪q, N.u015_023 x⟫ ≤ 0 := by
      have hproj := (exists_failure015023_iff N hc).1 ⟨_, gramSchurFloor_lt_nf29 N,
        failureRows015023_of_not_lexAny N hc hf hn⟩
      unfold q chamberQView
      rw [inner_neg_left, neg_nonpos, crossingDirection015023 N]
      exact crossed015023_nonneg N hproj hs.1
    exact chamber_axial_contradiction N hs hqne hu hD hV htie.le

/-- Both mixed Gram entries vanish on the guarded tie branch. -/
def Hole29R19 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R18 x N ∧ (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
    ChamberQFiveCell N → ChamberQOtherCell N → ChamberAxialSigns N →
    chamberQAxis4 N < 0 → 0 < chamberQAxis5 N → ChamberEdge21Strict N →
      ⟪x 3 - x 6, x 4 - x 6⟫ = 0 ∧ ⟪x 3 - x 6, x 5 - x 6⟫ = 0)

theorem type29_rupert_or_holeR19 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R19 x N :=
  (type29_rupert_or_holeR18 N hK1 hZ hOB).imp id (fun h => ⟨h, chamberQ_axial_orthogonality_of_hole N hOB h⟩)

/-- The remaining orthogonal-axial stratum has just one strictly obtuse pair,
since the trirectangular corner was already handled. -/
theorem chamber_transverse_neg_of_axial_orthogonal (hOB : OB6 x) (hZ : ¬ Z29 x)
    (h : ⟪x 3 - x 6, x 4 - x 6⟫ = 0 ∧ ⟪x 3 - x 6, x 5 - x 6⟫ = 0) :
    ⟪x 4 - x 6, x 5 - x 6⟫ < 0 :=
  lt_of_le_of_ne hOB.2.2 (fun hz => hZ ⟨h.1, h.2, hz⟩)

end Minimality.H29
