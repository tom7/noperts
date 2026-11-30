module

public import Minimality.Type29ChamberTie

@[expose] public section

/-! The two adjacent five-rim views cover their common mixed-ray shape region,
including the exceptional axial-orthogonal metrics. -/

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- The shape region common to both five-rim tilts, with strict 2−1 depth
on the axial tie. -/
def ChamberFiveCover (N : NF29 x) : Prop :=
  ChamberQFiveCell N ∧ ChamberQOtherCell N ∧ ChamberAxialSigns N ∧
    chamberQAxis4 N < 0 ∧ 0 < chamberQAxis5 N ∧ ChamberEdge21Strict N

/-- One of the three views certifies Rupert for every weak OB6 metric
on the common five-rim shape region. -/
theorem lexAny_of_chamberFiveCover (N : NF29 x) (hOB : OB6 x)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (h : ChamberFiveCover N) : LexAny29 (s0x_fac29 N.facets) := by
  obtain ⟨hq, hq', hs, h4, h5, h21⟩ := h
  by_contra hn
  let q := chamberQView N
  have h3 := chamberQ_axial_eq_of_not_lexAny N hOB hn hc hf hq hq' hs h4 h5 h21.1
  have h21d := chamber_depth21_pos_at_tie N hOB h4 h5 h21 h3
  have h56 := chamberQ_depth5_pos_of_mixed N hOB h4.le h5
  have hqne : q ≠ 0 := by
    intro he
    change 0 < ⟪q, x 5 - x 6⟫ at h56
    rw [he, inner_zero_left] at h56
    exact (lt_irrefl 0) h56
  have hD : 0 ≤ ⟪q, x 2 - x 3⟫ :=
    le_of_not_gt fun he => hn (lexAny_of_chamberQOther_between N hq' h21d he)
  have hV : 0 ≤ ⟪q, x 5 - x 1⟫ :=
    le_of_not_gt fun he => hn (lexAny_of_chamberQFive_tie51 N hq h56 h21d h3 he)
  have hu : ⟪q, N.u015_023 x⟫ ≤ 0 := by
    have hproj := (exists_failure015023_iff N hc).1 ⟨_, gramSchurFloor_lt_nf29 N,
      failureRows015023_of_not_lexAny N hc hf hn⟩
    unfold q chamberQView
    rw [inner_neg_left, neg_nonpos, crossingDirection015023 N]
    exact crossed015023_nonneg N hproj hs.1
  exact chamber_axial_contradiction N hs hqne hu hD hV h3.le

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
