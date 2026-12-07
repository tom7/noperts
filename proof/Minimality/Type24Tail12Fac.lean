/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24TailHinge
public import Minimality.Type24TailEmpty

@[expose] public section

/-!
# Tail choice `12` from `S0xFac` and `CbarIn` alone

Discharges `TailCert x 1 2` (note choice `12`) with the frame identity
`d0 (x4 - x6) = d4 (x0 - x6) + e0 (x6 - x2) + sg (x3 - x6)` (frame `Y`, `p = Y3 - Y2`),
where `d0 = d236(0)`, `d4 = d236(4)`, `e0 = d346(0)`, `sg = a4 + b4 + c4 - 1`.
The four coefficients are positive by `d236_pos`, `d346_pos`, `tail_r_pos` and `X2_pos`.
Pairing the identity with `p` and using the two `LexPos` rows gives a contradiction, so the
choice `12` never occurs.  Modelled on `c12_matrix_id` / `tailCert_12_of_signs`
(`Type24TailEmpty.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.T24.Tail12Fac

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
open Minimality.H21 Minimality.T24.M4 Minimality.T24.SAT Minimality.T24.TailCover Minimality.T24.TailCerts Minimality.T24.TailLabels

/-- Facet determinant `d236(0)` in frame coordinates. -/
def tD0 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det
/-- Facet determinant `d236(4)` in frame coordinates. -/
def tD4 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det
/-- Facet determinant `d346(0)` in frame coordinates. -/
def tE0 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det
/-- The coefficient `sg = a4 + b4 + c4 - 1`. -/
def tSG (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 4 0 + Y 4 1 + Y 4 2 - 1

/-- Exact `Sym3` identity behind choice `12` (sympy residual 0). -/
theorem c12b_matrix_id {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (a b : Fin 3) :
    tD0 (frameY x 1 0 2 6) * rowsL1_lex x 1 0 2 6 2 0 a b +
      (tE0 (frameY x 1 0 2 6) + tSG (frameY x 1 0 2 6)) * rowsL2_lex x 1 0 2 6 3 0 a b -
      tD4 (frameY x 1 0 2 6) * rowsL1_lex x 1 0 2 6 0 0 a b =
    tE0 (frameY x 1 0 2 6) * symOuter (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2)
        (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2) a b +
      tSG (frameY x 1 0 2 6) * symOuter (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3)
        (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3) a b := by
  have Y0 := frameY_0 hE
  have Y2 := frameY_2 hE
  have Y6 := frameY_6 hE
  simp only [tD0, tD4, tE0, tSG, rowsL1_lex, rowsL2_lex, symOuter, Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
  rw [Y0, Y2, Y6]
  fin_cases a <;> fin_cases b <;>
    (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num; ring)

private theorem x6_ne_x2_of_frameE_det_ne' {x : Fin 7 → ℝ³}
    (hE : (frameE x 1 0 2 6).det ≠ 0) : x 6 ≠ x 2 := by
  intro heq
  apply hE
  simp only [frameE, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, heq]
  ring

private theorem level0_nonpos_of_not_lexPosL'' {r : Fin 2 → ℝ} (h : ¬ LexPosL r) : r 0 ≤ 0 := by
  by_contra hlt
  push Not at hlt
  exact h ⟨0, fun l' hl' => absurd hl' (by simp), hlt⟩

private theorem level0_nonneg_of_lexPosL'' {r : Fin 2 → ℝ} (h : LexPosL r) : 0 ≤ r 0 := by
  obtain ⟨l, hl0, hlpos⟩ := h
  fin_cases l
  · exact hlpos.le
  · exact (hl0 0 (by decide)).ge

/-- **`tailCert_12_of_fac`:** `TailCert x 1 2` (note choice `12`) from `S0xFac` and `CbarIn`. -/
theorem tailCert_12_of_fac {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    TailCert x 1 2 := by
  intro hE _ hhold1 _ hfail1 hfail2
  have hA0 : 0 ≤ pairG (frameGram x 1 0 2 6) (rowsL1_lex x 1 0 2 6 0 0) :=
    level0_nonneg_of_lexPosL'' (hhold1 0 (by decide))
  have hA1 : pairG (frameGram x 1 0 2 6) (rowsL1_lex x 1 0 2 6 2 0) ≤ 0 :=
    level0_nonpos_of_not_lexPosL'' hfail1
  have hB2 : pairG (frameGram x 1 0 2 6) (rowsL2_lex x 1 0 2 6 3 0) ≤ 0 :=
    level0_nonpos_of_not_lexPosL'' hfail2
  have hid :
      tD0 (frameY x 1 0 2 6) * pairG (frameGram x 1 0 2 6) (rowsL1_lex x 1 0 2 6 2 0) +
        (tE0 (frameY x 1 0 2 6) + tSG (frameY x 1 0 2 6)) *
          pairG (frameGram x 1 0 2 6) (rowsL2_lex x 1 0 2 6 3 0) -
        tD4 (frameY x 1 0 2 6) * pairG (frameGram x 1 0 2 6) (rowsL1_lex x 1 0 2 6 0 0) =
      tE0 (frameY x 1 0 2 6) * pairG (frameGram x 1 0 2 6)
          (symOuter (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2)
            (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2)) +
        tSG (frameY x 1 0 2 6) * pairG (frameGram x 1 0 2 6)
          (symOuter (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3)
            (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3)) := by
    simp only [pairG, Fin.sum_univ_three]
    have h00 := c12b_matrix_id hE 0 0; have h01 := c12b_matrix_id hE 0 1
    have h02 := c12b_matrix_id hE 0 2
    have h10 := c12b_matrix_id hE 1 0; have h11 := c12b_matrix_id hE 1 1
    have h12 := c12b_matrix_id hE 1 2
    have h20 := c12b_matrix_id hE 2 0; have h21 := c12b_matrix_id hE 2 1
    have h22 := c12b_matrix_id hE 2 2
    linear_combination frameGram x 1 0 2 6 0 0 * h00 + frameGram x 1 0 2 6 0 1 * h01 +
      frameGram x 1 0 2 6 0 2 * h02 + frameGram x 1 0 2 6 1 0 * h10 +
      frameGram x 1 0 2 6 1 1 * h11 + frameGram x 1 0 2 6 1 2 * h12 +
      frameGram x 1 0 2 6 2 0 * h20 + frameGram x 1 0 2 6 2 1 * h21 +
      frameGram x 1 0 2 6 2 2 * h22
  have hne : x 6 - x 2 ≠ 0 := sub_ne_zero.mpr (x6_ne_x2_of_frameE_det_ne' hE)
  have hsq1 : 0 < pairG (frameGram x 1 0 2 6)
      (symOuter (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2) (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2)) := by
    rw [pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE 6 2 6 2,
      real_inner_self_eq_norm_sq]
    have := norm_pos_iff.mpr hne
    positivity
  have hsq2 : 0 ≤ pairG (frameGram x 1 0 2 6)
      (symOuter (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3) (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3)) := by
    rw [pairG_symOuter _ (frameGram_symm x 1 0 2 6), ← inner_frameGram x 1 0 2 6 hE 6 3 6 3,
      real_inner_self_eq_norm_sq]
    positivity
  have hd0 : 0 < tD0 (frameY x 1 0 2 6) := Minimality.T24.TailHinge.d236_pos F 0 (Or.inl rfl)
  have hd4 : 0 < tD4 (frameY x 1 0 2 6) :=
    Minimality.T24.TailHinge.d236_pos F 4 (Or.inr (Or.inr (Or.inl rfl)))
  have he0 : 0 < tE0 (frameY x 1 0 2 6) := Minimality.T24.TailHinge.d346_pos F 0 (Or.inl rfl)
  have hsg : 0 < tSG (frameY x 1 0 2 6) := by
    have h4 := frameY_eq_obl hE 4
    have hb4 : 0 < oblX2 x 4 := (type24OfFac F).X2_pos (v := 4) (by decide)
    have hr := Minimality.T24.TailEmpty.tail_r_pos F hC
    simp only [tSG]
    rw [h4]
    norm_num
    linarith
  have t1 : tD0 (frameY x 1 0 2 6) * pairG (frameGram x 1 0 2 6) (rowsL1_lex x 1 0 2 6 2 0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hd0.le hA1
  have t2 : (tE0 (frameY x 1 0 2 6) + tSG (frameY x 1 0 2 6)) *
      pairG (frameGram x 1 0 2 6) (rowsL2_lex x 1 0 2 6 3 0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hB2
  have t3 : 0 ≤ tD4 (frameY x 1 0 2 6) * pairG (frameGram x 1 0 2 6) (rowsL1_lex x 1 0 2 6 0 0) :=
    mul_nonneg hd4.le hA0
  have t4 : 0 < tE0 (frameY x 1 0 2 6) * pairG (frameGram x 1 0 2 6)
      (symOuter (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2) (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2)) :=
    mul_pos he0 hsq1
  have t5 : 0 ≤ tSG (frameY x 1 0 2 6) * pairG (frameGram x 1 0 2 6)
      (symOuter (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3) (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3)) :=
    mul_nonneg hsg.le hsq2
  exfalso
  linarith

end Minimality.T24.Tail12Fac
