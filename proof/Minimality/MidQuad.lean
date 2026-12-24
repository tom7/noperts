module

public import Minimality.TailEVT
import Mathlib.Topology.GDelta.MetrizableSpace

@[expose] public section

set_option autoImplicit false

/-!
# Middle piece: the rims of the edge view `23 / 32`

The 4-cycles `cQuad23 = ![0, 5, 3, 6]` (view `x 3 - x 2`) and `cQuad32 = ![0, 5, 2, 6]` (view `x 2 - x 3`), the facets
that are up at view `23`, and the two facet-sign lemmas.  The views themselves are in `MidTwoView`.
-/

namespace Minimality.MidQuad

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt

/-- Quad rim at view `23` (`u₀ = x 3 - x 2`): `0, 5, 3, 6`. -/
def cQuad23 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

/-- Quad rim at view `32` (`u₀ = x 2 - x 3`): `0, 5, 2, 6`. -/
def cQuad32 : ZMod 4 → Fin 7 := ![0, 5, 2, 6]

theorem inj_cQuad23 : Function.Injective cQuad23 := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

theorem inj_cQuad32 : Function.Injective cQuad32 := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-! ### Part A: Plain EV-Tilt instances for `cQuad23` and `cQuad32` -/

/-! ### Part B: Tilt-based `CellAt` wrapper, piercing contradiction, and quad rule -/

/-! ### Piercing contradiction & quad-rule case split -/

end Minimality.MidQuad

