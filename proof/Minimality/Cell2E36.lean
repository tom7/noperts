module

public import Minimality.Cell2Tie

@[expose] public section

/-!
# c2e36: the edge-36 view `b = x6 - x3` on the Cell-2 tie slice

Facets `236`, `346` are edge-on at `b`; tilt `d1 = ±(x6 - x1)` (`d2 = 0`).  Facet signs at `b` are metric-free
(`<N_t, x6 - x3> = f_t(x6) - f_t(x3)`): `016, 046, 126` UP, `0345, 235` DOWN, `012` UP iff `r > 1`, `025` DOWN is a
shape hypothesis.
* Q2 (`z4 < z0` at `b`): `U = {012,016,046,126,236,346}`, rim `3-4-0-2`; `RobUni` needs only `z0 < z2` (`z0_lt_z2_b36`).
* Q1 (`z0 <= z4` at `b`, including the tie): `U = {012,016,046,126}`, rim `0-2-6-4`; `RobUni` needs `z0 < z2` and
  `z2 < z6 ∨ z4 < z6` (`E36Row4`, named residual).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
open Minimality.LexCell Minimality.H24K.SAT Minimality.C2E9 Minimality.C2CrownA

namespace Minimality.C2E36

variable {x : Fin 7 → ℝ³}

/-! ## `RobUni` on a 4-cycle -/

/-! ## Facet signs at `b = x6 - x3` (metric-free) -/

theorem nb_eq (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, x 6 - x 3⟫ = F.f t (x 6) - F.f t (x 3) := (F.hN t _ _).symm

/-! ## The depth row `z0 < z2` at `b` -/

theorem aux_e1 (e0 e2 : ℝ³) (w : ℝ) :
    ⟪e2 - e0, e0 + w • e2⟫ = (⟪e0, e2⟫ - ⟪e0, e0⟫) + w * (⟪e2, e2⟫ - ⟪e0, e2⟫) := by
  simp only [inner_add_right, inner_sub_left, real_inner_smul_right, real_inner_comm e0 e2]
  ring

theorem aux_e2 (e0 e2 e6 : ℝ³) (p q r w : ℝ) :
    ⟪(p • e0 + q • e2 + r • e6) - e0, e0 + w • e2⟫ =
      (p - 1) * (⟪e0, e0⟫ + w * ⟪e0, e2⟫) + q * (⟪e0, e2⟫ + w * ⟪e2, e2⟫) + r * (⟪e0, e6⟫ + w * ⟪e2, e6⟫) := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm e0 e2, real_inner_comm e0 e6, real_inner_comm e2 e6]
  ring

/-- `ω3 X0(3) = X2(3) + X6(3) - 1`. -/
theorem omega3_mul_X0 (F : S0xFac 9 s0x_S24 x) : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
  have T := T24.M4.type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  unfold omega3; field_simp

theorem g00_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := by
  have hne : x 0 - x 1 ≠ 0 := by
    intro h
    have h0 : x 0 = x 1 := sub_eq_zero.1 h
    have z := F.zero 3 0 (by decide)
    have n := F.neg 3 1 (by decide)
    rw [h0] at z; linarith
  exact real_inner_self_pos.2 hne

/-! ## Rims -/

/-! ## The two lex views -/

/-! ## Assembly -/

/-! ## The residual row `E36Row4` from six shape inequalities -/

/-! ## Two of the six shape inequalities are convexity facts -/

/-- Affine facet values in the frame at `x1`. -/
theorem f_rep (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    F.f t (x v) - F.f t (x 1) = oblX0 x v * (F.f t (x 0) - F.f t (x 1)) + oblX2 x v * (F.f t (x 2) - F.f t (x 1)) +
      oblX6 x v * (F.f t (x 6) - F.f t (x 1)) := by
  have e := congrArg (fun y => ⟪F.N t, y⟫) (Minimality.Cell2LC.hrep x F v)
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.hN, F.hN, F.hN, F.hN]; exact e

/-- `S5`: `X0(4) (X2(3) + X6(3) - 1) + X0(3) (1 - X2(4) - X6(4)) > 0` (facet `236` at `x4`). -/
theorem shapeS5 (F : S0xFac 9 s0x_S24 x) :
    0 < oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1) + oblX0 x 3 * (1 - oblX2 x 4 - oblX6 x 4) := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have e3 := f_rep F 7 3
  have e4 := f_rep F 7 4
  have h2 := F.zero 7 2 (by decide)
  have h3 := F.zero 7 3 (by decide)
  have h6 := F.zero 7 6 (by decide)
  have n1 := F.neg 7 1 (by decide)
  have n4 := F.neg 7 4 (by decide)
  rw [h3, h2, h6] at e3
  rw [h2, h6] at e4
  have key : oblX0 x 3 * F.f 7 (x 4) =
      F.f 7 (x 1) * (oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1) + oblX0 x 3 * (1 - oblX2 x 4 - oblX6 x 4)) := by
    linear_combination oblX0 x 3 * e4 - oblX0 x 4 * e3
  by_contra hn
  have h1 : 0 ≤ F.f 7 (x 1) *
      (oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1) + oblX0 x 3 * (1 - oblX2 x 4 - oblX6 x 4)) :=
    mul_nonneg_of_nonpos_of_nonpos n1.le (not_lt.1 hn)
  nlinarith

end Minimality.C2E36
