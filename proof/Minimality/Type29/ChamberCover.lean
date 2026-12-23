module

public import Minimality.Type29.FrontProjection

@[expose] public section

/-! A two-view cover of a subregion of the 015 × 023 chamber. -/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S
open Minimality.LexCell

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- The oriented 012 × 1456 direction opposite to the first view's crossed-bounds direction. -/
noncomputable def chamberQView (N : NF29 x) : ℝ³ :=
  -(N.h0 • (x 2 - x 1) - N.h2 • (x 0 - x 1))

end Minimality.H29
