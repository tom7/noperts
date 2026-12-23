module

public import Minimality.Type29.ChamberCover

@[expose] public section

set_option autoImplicit false

open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.LexCell

namespace Minimality.H29

/-- The common quartet either has a strict front diagonal or both
alternating depth obstructions are excluded even at a coplanar crossing. -/
def ChamberQuartet1236 {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  let q := chamberQView N
  (FrontOf (x 2) (x 6) (x 1) (x 3) q ∨ FrontOf (x 1) (x 3) (x 2) (x 6) q) ∨
    ∀ tilt w, LexClause (x 2) (x 6) (x 1) (x 3) q tilt w ∧
      LexClause (x 1) (x 3) (x 2) (x 6) q tilt w

end Minimality.H29
