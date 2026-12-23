module

public import Minimality.Type08SAT.Shape
public import Minimality.SATRow

@[expose] public section

/-!
# Type 08, decoding of the packed rows (generic; the data modules are separate)
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.H29.SAT

open Minimality.SignSAT
attribute [local instance] Minimality.H08.SAT.shape
namespace Minimality.H08.SAT

export SATRow (decRow lget)

end Minimality.H08.SAT
