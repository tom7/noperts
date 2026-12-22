module

public import Minimality.Type08S.C2K3C
public import Minimality.Type08S.P2RFinalJ

@[expose] public section

/-!
# V1: generic two-ray cell (type-free)

Frame `(p, q, r, d)` with `d = w`, `p = far_P - w`, `q = far_Q - w`, `r = u₀`.  Cycle `Y` of frame points, ccw in the
screen coordinates (first two), with `Y 0 = w = (0,0,0)`, `Y 1 = far_P = (1,0,0)`, `Y (-1) = far_Q = (0,1,0)`.
Depths `⟪·, r⟫` of the corners: distinct and cyclically unimodal.  Every other point of `V` is
* strictly inside the screen polygon, or
* a side point of ray P, `(s, 0, z)`, `0 < s < 1`, `z σP < 0` (inner side of P's plane), or
* a side point of ray Q, `(0, s, z)`, `0 < s < 1`, `z σQ < 0`.
Then `HasLexCellAt V r` (and `IsRupert V`).  The tilt is `v = (σQ (1 + λ/2), σP)` in frame screen coordinates.
-/

set_option autoImplicit true
set_option linter.unusedVariables false
open scoped RealInnerProductSpace
open Finset Filter

namespace Minimality
namespace TwoRay
open Type08Sp Type08Sp.C2

/-- Screen cross product of frame vectors. -/
def cross2 (e f : ℝ × ℝ × ℝ) : ℝ := e.1 * f.2.1 - e.2.1 * f.1

section
variable {k : ℕ} [NeZero k]

end

end TwoRay
end Minimality

