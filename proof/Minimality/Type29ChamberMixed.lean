module

public import Minimality.Type29ChamberAxial
public import Minimality.Type29ChamberFive

@[expose] public section

/-! On the mixed-sign Q ray, the five-rim view confines the remaining mixed Gram entries. -/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

theorem chamberQ_depth5_pos_of_mixed (N : NF29 x) (hOB : OB6 x)
    (h4 : chamberQAxis4 N ≤ 0) (h5 : 0 < chamberQAxis5 N) :
    0 < ⟪chamberQView N, x 5 - x 6⟫ := by
  have hcoords := congrArg (fun z : ℝ³ => ⟪z, x 5 - x 6⟫) (chamberQ_scaled_coordinates N)
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hcoords
  have h55 : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (fun he => absurd (N.inj he) (by decide)))
  have hp : 0 < S_sp N.s N.t * ⟪chamberQView N, x 5 - x 6⟫ := by
    rw [hcoords]
    exact add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos h4 hOB.2.2) (mul_pos h5 h55)
  by_contra hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr N.hst).le (le_of_not_gt hn))) hp

/-- The joint five-rim and axial argument eliminates the entire negative
Q-depth half-plane in the two mixed Gram entries. -/
theorem chamberQ_axial_nonneg_of_not_lexAny (N : NF29 x) (hOB : OB6 x)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hq : ChamberQFiveCell N) (hs : ChamberAxialSigns N)
    (h4 : chamberQAxis4 N ≤ 0) (h5 : 0 < chamberQAxis5 N) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    0 ≤ ⟪chamberQView N, x 3 - x 6⟫ := by
  let q := chamberQView N
  by_contra hneg
  have h5d := chamberQ_depth5_pos_of_mixed N hOB h4 h5
  obtain ⟨hD,hV⟩ := chamberQFive_rows_of_not_lexAny N hq h5d (lt_of_not_ge hneg) hn
  have hu : ⟪q, N.u015_023 x⟫ ≤ 0 := by
    have hproj := (exists_failure015023_iff N hc).1 ⟨_, gramSchurFloor_lt_nf29 N,
      failureRows015023_of_not_lexAny N hc hf hn⟩
    unfold q chamberQView
    rw [inner_neg_left, neg_nonpos, crossingDirection015023 N]
    exact crossed015023_nonneg N hproj hs.1
  have hqne : q ≠ 0 := by
    intro he
    change 0 < ⟪q, x 5 - x 6⟫ at h5d
    rw [he, inner_zero_left] at h5d
    exact (lt_irrefl 0) h5d
  exact chamber_axial_contradiction N hs hqne hu hD hV (lt_of_not_ge hneg).le

/-- A necessary linear comparison in G34 and G35 on the five-rim branch. -/
theorem chamberQ_mixedGram_nonneg (N : NF29 x) (h : 0 ≤ ⟪chamberQView N, x 3 - x 6⟫) :
    0 ≤ chamberQAxis4 N * ⟪x 3 - x 6, x 4 - x 6⟫ +
      chamberQAxis5 N * ⟪x 3 - x 6, x 5 - x 6⟫ := by
  have he := congrArg (fun z : ℝ³ => ⟪z, x 3 - x 6⟫) (chamberQ_scaled_coordinates N)
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm (x 3 - x 6) (x 4 - x 6), real_inner_comm (x 3 - x 6) (x 5 - x 6)] at he
  rw [← he]
  exact mul_nonneg (sub_pos.mpr N.hst).le h

/-- The original chamber now has a shape-only four-rim cut and a five-rim
half-plane restriction. The equality and positive half-plane remain. -/
def Hole29R17 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R16 x N ∧ (GramCutoffCell N → FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x) →
    ChamberQFiveCell N → ChamberAxialSigns N → chamberQAxis4 N ≤ 0 → 0 < chamberQAxis5 N →
      0 ≤ ⟪chamberQView N, x 3 - x 6⟫)

theorem type29_rupert_or_holeR17 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R17 x N :=
  (type29_rupert_or_holeR16 N hK1 hZ hOB).imp id (fun h => ⟨h, fun hc hf hq hs h4 h5 =>
    chamberQ_axial_nonneg_of_not_lexAny N hOB hc hf hq hs h4 h5
      (hole29_of_hole29R7 h.1.1.1.1.1.1).2.2.2.2.2.1⟩)

end Minimality.H29
