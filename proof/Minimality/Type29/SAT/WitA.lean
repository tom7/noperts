module

public import Minimality.Type29.SAT.WitRow
public import Minimality.Type29.SAT.Dec

@[expose] public section

/-!
# Type 29: witness rows, the row checker
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality Minimality.H21

namespace Minimality.H29.SAT

/-- A packed row is not a witness row, or its witness check passes. -/
def witD (chunks : List (List V)) (n : Nat) : Bool :=
  let r := decRow n
  r.1 != 19 || witOK r.2.1 (r.2.2.map (litOfC chunks))

end Minimality.H29.SAT
