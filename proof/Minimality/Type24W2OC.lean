module

public import Minimality.Type24RayCT
public import Minimality.Type24WallFoot126

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt
  Minimality.T24.M4 Minimality.T24.WallFoot126

namespace Minimality.T24.Cell

/-! ## Pentagon: unimodal heights give a strict apex (ZMod 5) -/

section Pent

variable {X : ZMod 5 → ℝ³} {w : ℝ³} {ρ : ℝ}

end Pent

/-! ## The strict apex on the rim `0.4.6.2.5` -/

variable {x : Fin 7 → ℝ³}

/-! ## Heights over the projected edges at the views `capView x η 1 cc` (frame computation) -/

theorem w2oc_rep (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
  rw [(type24OfFac F).rep v]; abel

/-! ## The statement -/

end Minimality.T24.Cell
