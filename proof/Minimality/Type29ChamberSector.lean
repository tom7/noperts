module

public import Minimality.Type29ChamberCover

@[expose] public section

/-! The 5−1 failure row removes one of the two sectors of the quad handover. -/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- The axis-4 coefficient of the Q view, scaled by s + t − 1. -/
noncomputable def chamberQAxis4 (N : NF29 x) : ℝ :=
  (1 - N.t) * N.P4 - N.s * N.P5

/-- Axis 5 is a positive combination of the Q view and the edge 1−5
when the Q view's axis-4 coefficient is nonnegative. -/
theorem chamberQ_axis5_identity (N : NF29 x) :
    N.P4 • (x 5 - x 6) = N.s • chamberQView N + chamberQAxis4 N • (x 5 - x 1) := by
  rw [show chamberQView N = -(N.P4 • (x 4 - x 1) - N.P5 • (x 5 - x 1)) by
    rw [chamberQView, crossingDirection015023 N]]
  dsimp [chamberQAxis4]
  nf29_vec N

theorem chamberQ_depth5_pos_of_not_lexAny (N : NF29 x) (hc : ChamberQCell N)
    (h4 : 0 ≤ chamberQAxis4 N) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    0 < ⟪chamberQView N, x 5 - x 6⟫ := by
  let v := chamberQView N
  have hv : v ≠ 0 := by
    intro he
    have hp : 0 < ⟪(s0x_fac29 N.facets).N 1, v⟫ := hc.1 1 (by decide)
    rw [he, inner_zero_right] at hp
    exact (lt_irrefl 0) hp
  have hedge : 0 ≤ ⟪v, x 5 - x 1⟫ := by
    rw [← real_inner_comm, inner_sub_left, sub_nonneg]
    exact (chamberQ_rows_of_not_lexAny N hc hn).2.1
  have hsum := add_pos_of_pos_of_nonneg (mul_pos N.hs (real_inner_self_pos.mpr hv))
    (mul_nonneg h4 hedge)
  have he := congrArg (fun z : ℝ³ => ⟪v, z⟫) (chamberQ_axis5_identity N)
  rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right] at he
  rw [← he, mul_pos_iff] at hsum
  have hP4 : 0 < N.P4 := by simpa [NF29.P4, mul_comm] using N.hF5
  exact hsum.elim And.right (fun h => (not_lt_of_ge hP4.le h.1).elim)

/-- Size reduction for the handover: only the negative axis-4 sector
can survive on the common shape subregion with a nonnegative axis-4 coefficient. -/
theorem chamber_residual_axis4 (N : NF29 x) (h : Hole29R13 x N)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (h21 : 1 < N.h2) (h02 : N.h0 ≤ N.h2) (hcell : ChamberQCell N)
    (hw : ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ chamberTransverse N = s • (x 4 - x 6) + t • (x 5 - x 6))
    (h4 : 0 ≤ chamberQAxis4 N) :
    ⟪chamberQView N, x 4 - x 6⟫ < 0 := by
  have h5 := chamberQ_depth5_pos_of_not_lexAny N hcell h4
    (hole29_of_hole29R7 h.1.1.1).2.2.2.2.2.1
  exact lt_of_not_ge fun h4' => h.2 hc hf ⟨h21, h02, hcell, hw, h4', h5.le, Or.inr h5⟩

/-- Record the forced positive depth on the quad chamber. -/
def Hole29R14 (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  Hole29R13 x N ∧ (ChamberQCell N → 0 ≤ chamberQAxis4 N →
    0 < ⟪chamberQView N, x 5 - x 6⟫)

theorem type29_rupert_or_holeR14 (N : NF29 x) (hK1 : K1_29 N) (hZ : ¬ Z29 x) (hOB : OB6 x) :
    IsRupert (univ.image x) ∨ Hole29R14 x N :=
  (type29_rupert_or_holeR13 N hK1 hZ hOB).imp id (fun h => ⟨h, fun hc h4 =>
    chamberQ_depth5_pos_of_not_lexAny N hc h4 (hole29_of_hole29R7 h.1.1.1).2.2.2.2.2.1⟩)

end Minimality.H29
