module

public import Mathlib.Tactic
public import Minimality.SATRow
public import Minimality.Type24SAT.Geo.Ent2

@[expose] public section

/-!
# type 24, decoding of the packed rows (generic; the data modules are separate)
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.H29.SAT

namespace Minimality.H24.SAT

export SATRow (decRow lget)

end Minimality.H24.SAT
