module

public import Minimality.Type29ChamberNegative
public import Minimality.Type29SparseSignReplay

@[expose] public section

/-! Reusable two-entry replay for the Type 29 axis-5 wall. -/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S
  Minimality.NF29 Minimality.LexCell

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- A sparse two-row certificate excludes the simultaneous axis-5 failure
and first-view failure on the `chamberQAxis5 = 0` wall.  The two coordinates
are `⟪x 4 - x 6, x 4 - x 6⟫` and `-⟪x 4 - x 6, x 5 - x 6⟫`. -/
theorem lexAny_of_axis5_wall_certificate (N : NF29 x) (hOB : OB6 x)
    (hc : GramCutoffCell N)
    (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (h02 : N.h0 < N.h2) (h5 : chamberQAxis5 N = 0)
    (htilt : N.P5 < N.D02) (w0 w1 : ℝ) (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1)
    (hd : w0 * (N.t - 1) + w1 * chamberFirst4 N < 0)
    (hm : w0 * N.t - w1 * chamberFirst5 N ≤ 0) :
    LexAny29 (s0x_fac29 N.facets) := by
  let e : ℝ³ := x 4 - x 6
  let f : ℝ³ := x 5 - x 6
  let coords : Fin 2 → ℝ := ![⟪e, e⟫, -⟪e, f⟫]
  let rows : Fin 2 → Fin 2 → ℝ :=
    ![![N.t - 1, N.t], ![chamberFirst4 N, -chamberFirst5 N]]
  let weights : Fin 2 → ℝ := ![w0, w1]
  have hX : 0 < ⟪e, e⟫ := real_inner_self_pos.mpr
    (sub_ne_zero.mpr fun hz => absurd (N.inj hz) (by decide))
  have hY : 0 ≤ -⟪e, f⟫ := neg_nonneg.mpr hOB.2.2
  by_contra hn
  have hquad := (chamberNegative_failure_of_axis5_eq N h02 h5 htilt hn).axis5_gram N h5
  have hfirst := chamberAxis5_first_gram_of_not_lexAny N hOB hc hf h02.le h5 hn
  have hrow0 : 0 ≤ (N.t - 1) * ⟪e, e⟫ + N.t * (-⟪e, f⟫) := by
    dsimp [e, f]
    linarith [hquad]
  have hrow1 : 0 ≤ chamberFirst4 N * ⟪e, e⟫ +
      (-chamberFirst5 N) * (-⟪e, f⟫) := by
    dsimp [e, f]
    nlinarith [hfirst]
  have hcontra : False := by
    apply Minimality.Type29SparseSignReplay.rows_infeasible_of_sparse_certificate
      rows weights coords (0 : Fin 2)
    · intro i
      fin_cases i <;> simp [weights] <;> assumption
    · intro i
      fin_cases i
      · simpa [rows, coords] using hrow0
      · simpa [rows, coords] using hrow1
    · intro j
      fin_cases j <;> simp [rows, weights] <;> linarith [hd, hm]
    · simp [rows, weights]
      exact hd
    · intro j
      fin_cases j
      · simp [coords]
      · simpa [coords] using hY
    · simpa [coords] using hX
  exact hcontra.elim

/-- For `0 < t ≤ 1` and `0 ≤ u5`, the comparison is necessary and
sufficient for a signed linear certificate using these two rows. -/
theorem axis5_wall_certificate_exists_iff {t u4 u5 : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hu5 : 0 ≤ u5) :
    (∃ w0 w1 : ℝ, 0 ≤ w0 ∧ 0 ≤ w1 ∧
      w0 * (t - 1) + w1 * u4 < 0 ∧ w0 * t - w1 * u5 ≤ 0) ↔
      t * u4 < (1 - t) * u5 := by
  constructor
  · rintro ⟨w0, w1, _, hw1, hd, hm⟩
    have hd' := mul_neg_of_pos_of_neg ht hd
    have hm' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hm
    have hid : t * (w0 * (t - 1) + w1 * u4) + (1 - t) * (w0 * t - w1 * u5) =
        w1 * (t * u4 - (1 - t) * u5) := by ring
    have hn := add_neg_of_neg_of_nonpos hd' hm'
    rw [hid] at hn
    by_contra! hc
    exact (not_lt_of_ge (mul_nonneg hw1 (sub_nonneg.mpr hc))) hn
  · intro hc
    refine ⟨u5, t, hu5, ht.le, ?_, ?_⟩
    · nlinarith only [hc]
    · rw [mul_comm u5 t, sub_self]

/-- On the axis wall, the first-view and quadrilateral failure bounds
are incompatible under a uniform shape comparison. -/
theorem lexAny_of_chamberAxis5WallCover (N : NF29 x) (hOB : OB6 x)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (h02 : N.h0 < N.h2) (h5 : chamberQAxis5 N = 0) (htilt : N.P5 < N.D02)
    (hU5 : 0 ≤ chamberFirst5 N)
    (hcmp : N.t * chamberFirst4 N < (1 - N.t) * chamberFirst5 N) :
    LexAny29 (s0x_fac29 N.facets) := by
  apply lexAny_of_axis5_wall_certificate N hOB hc hf h02 h5 htilt
    (chamberFirst5 N) N.t hU5 N.ht.le
  · nlinarith only [hcmp]
  · ring_nf
    exact le_rfl

end Minimality.H29

end
