module

public import Minimality.Type16UE

@[expose] public section

/-!
# U1: the pentagon screen cycle `(0,0), (1,0), (A5,B5), (A2,B2), (0,1)` (type-free pieces)
-/

set_option autoImplicit true
set_option linter.unusedVariables false
open scoped RealInnerProductSpace
open Finset Filter

namespace Minimality
namespace H16U
open TwoRay Type08Sp Type08Sp.C2

/-- The pentagon cycle. -/
def cyc5 (A5 B5 z5 A2 B2 z2 : ℝ) : ZMod 5 → ℝ × ℝ × ℝ := fun i =>
  if i = 0 then (0, 0, 0) else if i = 1 then (1, 0, 0) else if i = 2 then (A5, B5, z5)
  else if i = 3 then (A2, B2, z2) else (0, 1, 0)

section
variable (A5 B5 z5 A2 B2 z2 : ℝ)
end

end H16U
end Minimality
