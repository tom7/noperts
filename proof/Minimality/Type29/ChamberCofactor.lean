module

public import Minimality.Type29.ChamberSector

@[expose] public section

/-! A shape-level three-row certificate for the two-view chamber. -/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

def chamberCornerVector (x : Fin 7 → ℝ³) (a : Fin 3 → ℝ) : ℝ³ :=
  a 0 • (x 3 - x 6) + a 1 • (x 4 - x 6) + a 2 • (x 5 - x 6)

/-- Coefficients of an inner product in the order 33, 44, 55, 34, 35, 45. -/
def chamberGramRow (a b : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![a 0 * b 0, a 1 * b 1, a 2 * b 2,
    a 0 * b 1 + a 1 * b 0, a 0 * b 2 + a 2 * b 0, a 1 * b 2 + a 2 * b 1]

end Minimality.H29
