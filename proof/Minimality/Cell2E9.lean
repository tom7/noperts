module

public import Minimality.Type24BeltCell
public import Minimality.E1Endpoint
public import Minimality.Q4Lex
public import Minimality.M4Sym24
public import Minimality.GenericCovector

@[expose] public section

/-!
# Type 24: the view `bE9` along `(x 0 - x 1) + ω₃ (x 2 - x 1)`
-/

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC

namespace Minimality.C2E9

variable {x : Fin 7 → ℝ³}

/-- the E9' vertex view `b' = (1, ω3, 0)` -/
noncomputable def bE9 (x : Fin 7 → ℝ³) : ℝ³ := capView x 1 (omega3 x) 0

end Minimality.C2E9
