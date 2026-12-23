module

public import Minimality.Type29.ChamberOtherFive

@[expose] public section

/-! The two adjacent five-rim views cover their common mixed-ray shape region,
including the exceptional axial-orthogonal metrics. -/

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- The shape region common to both five-rim tilts, with strict 2−1 depth
on the axial tie. -/
def ChamberFiveCover (N : NF29 x) : Prop :=
  ChamberQFiveCell N ∧ ChamberQOtherCell N ∧ ChamberAxialSigns N ∧
    chamberQAxis4 N ≤ 0 ∧ 0 < chamberQAxis5 N ∧ ChamberEdge21Signs N ∧
    ((P2_sp N.a2 N.b2 N.h2 N.s N.t < N.s ∧ chamberQAxis4 N < 0) ∨
      N.t < D234_sp N.a2 N.b2 N.h2 N.s N.t)

end Minimality.H29
