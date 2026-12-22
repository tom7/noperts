import Minimality.Cell1E9EP3
import Minimality.Type24W63Radon
import Minimality.M4bType24

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.M4

namespace Minimality.DomSigns

variable {x : Fin 7 → ℝ³}

/-- `c e - b f > 0` (facet `0345` at `x 1`), i.e. `D45 > 0`. -/
theorem ce_bf_pos (F : S0xFac 9 s0x_S24 x) :
    0 < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5 := by
  have := T24.A7.d45_pos F
  unfold T24.A7.D45 at this; linarith

/-- `D3 < 0` (the `0345` denominator of Cell1E10T), `D3 = b f - c e`. -/
theorem D3_neg (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 4 * oblX6 x 5 - oblX6 x 4 * oblX2 x 5 < 0 := by
  have := ce_bf_pos F; linarith

/-! ### Plumbing: Cell1E9EP3.e9pep_fail5 without `hD8` -/

end Minimality.DomSigns
