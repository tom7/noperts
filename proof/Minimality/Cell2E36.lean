module

public import Minimality.Cell2Tie

@[expose] public section

/-!
# Type 24: vertex `3` and the facet functions in oblique coordinates
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
open Minimality.LexCell Minimality.H24K.SAT Minimality.C2E9 Minimality.C2CrownA

namespace Minimality.C2E36

variable {x : Fin 7 → ℝ³}

/-! ## The depth row `z0 < z2` at `b` -/

/-- `ω3 X0(3) = X2(3) + X6(3) - 1`. -/
theorem omega3_mul_X0 (F : S0xFac 9 s0x_S24 x) : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
  have T := T24.M4.type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  unfold omega3; field_simp

/-! ## Two of the six shape inequalities are convexity facts -/

/-- Affine facet values in the frame at `x1`. -/
theorem f_rep (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    F.f t (x v) - F.f t (x 1) = oblX0 x v * (F.f t (x 0) - F.f t (x 1)) + oblX2 x v * (F.f t (x 2) - F.f t (x 1)) +
      oblX6 x v * (F.f t (x 6) - F.f t (x 1)) := by
  have e := congrArg (fun y => ⟪F.N t, y⟫) (Minimality.Cell2LC.hrep x F v)
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.hN, F.hN, F.hN, F.hN]; exact e

end Minimality.C2E36
