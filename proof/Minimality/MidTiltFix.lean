module

public import Minimality.MidQuad2
import Mathlib.Topology.GDelta.MetrizableSpace

@[expose] public section

/-!
# Middle piece at `g = 0`: the pentagon rim at view `32`

At `g = 0` (`⟪F.N 4, x 3 - x 2⟫ = 0`), with facet `E = 4 = {0, 4, 6}` turned up, the rim at view `32` is the pentagon
`cPent32 = ![0, 5, 2, 6, 4]`.
-/

set_option autoImplicit false

namespace Minimality.MidTiltFix

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.Frame Minimality.T24
  Minimality.T24.TailCerts Minimality.T24.SAT Minimality.T24.ResidueRows

/-! ### Part 1: Discharging `S1Tilt` and `S2Tilt` from `Facts` -/

/-! ### Part 2: Fixed (non-vacuous) `g = 0` leaf (`isRupert_mid_quad_g0_fixed`) -/

/-- Pentagon rim at view `32` (`u' = x 2 - x 3`) when `g = 0` and facet `E = 4 = {0,4,6}`
is turned UP (`0 < ⟪F.N 4, d32⟫`): `0, 5, 2, 6, 4`. -/
def cPent32 : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]

theorem inj_cPent32 : Function.Injective cPent32 := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-! #### 6-point cover check for `g = 0` (`23 quad` + `32 pent` + `C1` + `C2`) -/

end Minimality.MidTiltFix
