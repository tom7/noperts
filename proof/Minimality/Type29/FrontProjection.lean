module

public import Minimality.Type29.FailureInterval

@[expose] public section

/-! A transverse comparison uniform in two of the corner metric directions. -/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- The 015 × 023 direction is a positive multiple of 1−0 plus a multiple
of the transverse edge 1−5 on the chamber where dG is negative. -/
theorem u015023_decomp (N : NF29 x) :
    N.u015_023 x = (-N.dG) • (x 0 - x 1) - N.D02 • (x 5 - x 1) := by
  dsimp [NF29.u015_023, NF29.dG, NF29.D02]
  nf29_vec N

end Minimality.H29
