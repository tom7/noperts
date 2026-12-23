module

public import Minimality.Type29.SAT.RowSound
public import Minimality.SATRow

@[expose] public section

/-!
# Type 29, decoding of the packed rows (generic; the data modules are separate)
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Minimality.H29.SAT

export SATRow (decRow lget)

end Minimality.H29.SAT
