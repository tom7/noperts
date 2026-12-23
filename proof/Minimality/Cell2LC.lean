module

public import Minimality.Type24Kenobi
public import Minimality.M4Type24
public import Minimality.Type24HiddenCone

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Kenobi Minimality.T24.HC

namespace Minimality.Cell2LC

variable {x : Fin 7 → ℝ³}

theorem hrep (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hv := T.rep v
  rw [sub_eq_iff_eq_add, hv]; abel

