module

public import Minimality.Type29.ChamberCofactor

@[expose] public section

/-! An axial cancellation of the two-view rows, including the weak OB6 boundary. -/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- Negative of the transverse determinant of the 2−3 and 5−1 edges,
in the NF29 parametrization used by the axial cancellation. -/
def chamberAxialScale (N : NF29 x) : ℝ := -N.a2 - N.s * (N.h2 - 1)

noncomputable def chamberAxial23 (N : NF29 x) : ℝ :=
  (-N.dG) * (-N.a0 - N.s * N.h0)

noncomputable def chamberAxial3 (N : NF29 x) : ℝ :=
  chamberAxial23 N * (N.h2 - 1) - chamberAxialScale N * (-N.dG) * N.h0

noncomputable def chamberAxial51 (N : NF29 x) : ℝ :=
  chamberAxialScale N * ((N.a0 * (1 - N.h2) + N.a2 * N.h0) * N.b0 - N.a0 * N.b2) -
    chamberAxial23 N * N.b2 - chamberAxial3 N * N.t

/-- The axis-5 coefficient of the Q view, scaled by s + t − 1. -/
noncomputable def chamberQAxis5 (N : NF29 x) : ℝ :=
  (N.s - 1) * N.P5 + N.t * N.P4

/-- Shape signs of the axial cancellation, independent of the orientation
of the Q ray in the corner plane. -/
def ChamberAxialSigns (N : NF29 x) : Prop :=
  N.h0 ≤ N.h2 ∧ 0 < chamberAxialScale N ∧ 0 < chamberAxial23 N ∧
    0 < chamberAxial51 N ∧ 0 < chamberAxial3 N

end Minimality.H29
