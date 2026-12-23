module

public import Minimality.Type29.ChamberCover

@[expose] public section

/-! The 5−1 failure row removes one of the two sectors of the quad handover. -/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- The axis-4 coefficient of the Q view, scaled by s + t − 1. -/
noncomputable def chamberQAxis4 (N : NF29 x) : ℝ :=
  (1 - N.t) * N.P4 - N.s * N.P5

end Minimality.H29
