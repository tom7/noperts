module

public import Minimality.Type24OffOB1SpineA5d
public import Minimality.Sym24Transport

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.CircleA

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.Sym
open Minimality.LexCell Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- The cycle `0 1 2 3 4`. -/
def cycA : ZMod 5 → Fin 7 := fun i => (![0, 1, 2, 3, 4] : Fin 5 → Fin 7) i

theorem cyc_inj : Function.Injective cycA := by decide

end Minimality.CircleA
