module

public import Minimality.CornerFrame
import Mathlib.Topology.GDelta.MetrizableSpace

@[expose] public section

/-!
# Type 24: the coordinate `q` of vertex `3`
-/

set_option autoImplicit false

namespace Minimality.MidAssembly

open scoped RealInnerProductSpace Topology
open Finset Filter Topology Minimality Minimality.Frame

/-- `b3 = Y 3 1` in the frame `Y = frameY x 1 0 2 6`. -/
noncomputable def b3 (x : Fin 7 → ℝ³) : ℝ := frameY x 1 0 2 6 3 1

end Minimality.MidAssembly
