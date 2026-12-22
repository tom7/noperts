import Minimality.Cell1E9EP
import Minimality.Cell1E5T6
import Minimality.HiddenCapFree

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T Minimality.Cell1E5T6 Minimality.Cell1E9EP

namespace Minimality.Cell1Lev

variable {x : Fin 7 → ℝ³}

/-- slope of the level-1-6 view: `u5 / G22 = capView (-1) 1 eps`. -/
noncomputable def eps (x : Fin 7 → ℝ³) : ℝ := (h12 x - h02 x) / G22 x
noncomputable def uV (x : Fin 7 → ℝ³) : ℝ³ := capView x (-1) 1 (eps x)

end Minimality.Cell1Lev
