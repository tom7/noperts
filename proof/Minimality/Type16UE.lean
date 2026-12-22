module

public import Minimality.ZModLemmas
public import Minimality.TwoRayCell

@[expose] public section

/-!
# U1: the quadrilateral screen cycle `(0,0), (1,0), (A,B), (0,1)` for EV1 (type-free)

`h16u_ev1_cyc4`: frame `(p, q, r, d)`; corners `d`, `d + p`, `fpoint (A,B,z5)`, `d + q`; every other point of `V`
is strictly inside the quadrilateral, or over the corner `Y 0` with `z < 0` (the other end of the viewed edge).
-/

set_option autoImplicit true
set_option linter.unusedVariables false
open scoped RealInnerProductSpace
open Finset Filter

namespace Minimality
namespace H16U
open TwoRay Type08Sp Type08Sp.C2

/-- The quadrilateral cycle. -/
def cyc4 (A B z : ℝ) : ZMod 4 → ℝ × ℝ × ℝ := fun i =>
  if i = 0 then (0, 0, 0) else if i = 1 then (1, 0, 0) else if i = 2 then (A, B, z) else (0, 1, 0)

end H16U
end Minimality
