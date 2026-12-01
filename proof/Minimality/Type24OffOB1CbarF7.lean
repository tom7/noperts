module

public import Minimality.Type24OffOB1All23
public import Minimality.RDispatch24

/-!
# Type 24 off-`OB1`: `f7 x0 < f7 x1` on `CbarIn` (Carbon A119, 2026-12-01)

In the vertex-1 oblique frame, `f7 x0 - f7 x1 = omega3 * f7 x1` (facet 7 = `236`, `f7 x3 = 0`, `oblX0 x 3 > 0`);
so `CbarIn` gives `f7 x0 < f7 x1`, the S7 tie is impossible and `A115Cut` holds from `CbarIn` alone.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- Carbon A119 Q3 identity. -/
theorem f7_x0_sub_x1 (F : S0xFac 9 s0x_S24 x) :
    F.f 7 (x 0) - F.f 7 (x 1) = Minimality.omega3 x * F.f 7 (x 1) := by
  have ha3 : 0 < oblX0 x 3 := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have e3 := fac_eval F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
  have k : (F.f 7 (x 0) - F.f 7 (x 1) - Minimality.omega3 x * F.f 7 (x 1)) * oblX0 x 3 = 0 := by
    rw [Minimality.omega3, div_mul_eq_mul_div, mul_div_assoc]
    field_simp
    linear_combination -e3
  rcases mul_eq_zero.mp k with h | h
  · linarith
  · exact absurd h ha3.ne'

/-- On `CbarIn`, `f7 x0 < f7 x1`. -/
theorem f7_x0_lt_x1_of_cbarIn (F : S0xFac 9 s0x_S24 x) (h : CbarIn x) :
    F.f 7 (x 0) < F.f 7 (x 1) := by
  have := f7_x0_sub_x1 F
  have n1 := F.neg 7 1 (by decide)
  nlinarith [mul_pos h.1 (neg_pos.2 n1)]

/-- The S7 tie is impossible on `CbarIn`. -/
theorem s7_false_of_cbarIn (F : S0xFac 9 s0x_S24 x) (h : CbarIn x) :
    F.f 7 (x 0) ≠ F.f 7 (x 1) := (f7_x0_lt_x1_of_cbarIn F h).ne

/-- `A115Cut` holds from `CbarIn` alone. -/
theorem a115Cut_of_cbarIn {F : S0xFac 9 s0x_S24 x} (h : CbarIn x) : A115Cut F :=
  Or.inr (f7_x0_lt_x1_of_cbarIn F h)
end Minimality.T24.OSpec
