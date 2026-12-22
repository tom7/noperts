import Minimality.Cell1E5T

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
open Minimality.Cell1E5T

namespace Minimality.Cell1E5T6

variable {x : Fin 7 → ℝ³}

def c6 : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]

end Minimality.Cell1E5T6
