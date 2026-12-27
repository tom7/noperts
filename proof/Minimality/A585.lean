module

public import MathlibSubset
public import Minimality.A584
public import Minimality.R16Lex

/-!
# Type 24: two facts from the face `346`

* `aqbp_pos`: `a q - b p > 0` for the vertices `3 = (p, q, r)` and `4 = (a, b, c)`.
* `nk_id`: `⟪N 8, x 2 - x 1⟫` in these coordinates.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.A585

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.Split
open Minimality.T24.Kenobi Minimality.Cell2LC Minimality.H24K.SAT Minimality.AxM Minimality.A584

variable {x : Fin 7 → ℝ³}

/-- `a q - b p > 0` for every type-24 facet structure (facet `346` at `x0`, facet `046` at `x3`). -/
theorem aqbp_pos (F : S0xFac 9 s0x_S24 x) : 0 < oblX0 x 4 * oblX2 x 3 - oblX2 x 4 * oblX0 x 3 := by
  have T := T24.M4.type24OfFac F
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hs : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have h0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have e3 := T24.M4.fac_eval F 8 3
  have e4 := T24.M4.fac_eval F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  have ev := T24.M4.fac_eval F 4 3
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev
  have f43 := F.neg 4 3 (by decide)
  have rel := T24.WallFoot126.f4_rel F
  have hw4 : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4; exact div_mul_cancel₀ _ hb.ne'
  set p := oblX0 x 3; set q := oblX2 x 3; set r := oblX6 x 3
  set a := oblX0 x 4; set b := oblX2 x 4; set c := oblX6 x 4
  set s := F.f 8 (x 1); set f0 := F.f 8 (x 0); set f2 := F.f 8 (x 2)
  have hm : 0 < -s := by linarith
  have E1 : p * (f0 - s) + q * (f2 - s) = (1 - r) * (-s) := by linear_combination -e3
  have E2 : a * (f0 - s) + b * (f2 - s) = (1 - c) * (-s) := by linear_combination -e4
  have hK : 0 < b * (1 - p - r) + q * (a + c - 1) := by
    have h1 : 0 < 1 - p - r + q * omega4 x := by
      have : F.f 4 (x 1) * (1 - p - r + q * omega4 x) < 0 := by
        have := ev; rw [rel] at *; linarith only [f43, ev]
      by_contra hcon; push Not at hcon; nlinarith only [F.neg 4 1 (by decide), this, hcon]
    have := mul_pos hb h1
    nlinarith only [this, hq, hw4]
  by_contra hcon; push Not at hcon
  have i0 : (a * q - b * p) * (f0 - s) = (-s) * (q * (1 - c) - b * (1 - r)) := by
    linear_combination q * E2 - b * E1
  have : (a * q - b * p) * ((-s) - (f0 - s)) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg hcon; linarith
  linarith only [mul_pos hm hK, i0, this, hm, hK]

/-- Facet `346` on the `x2 - x1` axis: `(a q - b p) n1 = w8 k` (`n1 = ⟪N8, x2 - x1⟫`, `k = -f8(x1)`). -/
theorem nk_id (F : S0xFac 9 s0x_S24 x) :
    (oblX0 x 4 * oblX2 x 3 - oblX2 x 4 * oblX0 x 3) * ⟪F.N 8, x 2 - x 1⟫ =
      -(oblX0 x 3 * (1 - oblX6 x 4) - oblX0 x 4 * (1 - oblX6 x 3)) * (-F.f 8 (x 1)) := by
  have e3 := R16Lex.fac_rep F 8 3
  have e4 := R16Lex.fac_rep F 8 4
  rw [F.inner_sub 8 3 1, F.inner_sub 8 6 1, F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.inner_sub 8 4 1, F.inner_sub 8 6 1, F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  linear_combination (-oblX0 x 4) * e3 + oblX0 x 3 * e4

/-- Common slice data for rows `#2`, `#3`. -/
theorem slice_data (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    0 < -F.f 8 (x 1) ∧ 0 < ⟪x 0 - x 1, x 0 - x 1⟫ ∧ 0 ≤ ⟪x 2 - x 1, x 2 - x 1⟫ ∧
      0 ≤ ⟪x 6 - x 1, x 6 - x 1⟫ ∧ ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 ∧ ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0 := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  exact ⟨neg_pos.2 (F.neg 8 1 (by decide)),
    real_inner_self_pos.mpr (sub_ne_zero.mpr (hx.ne (show (0 : Fin 7) ≠ 1 by decide))),
    real_inner_self_nonneg, real_inner_self_nonneg, hO.1, hO.2.1⟩

end Minimality.A585
