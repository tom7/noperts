module

public import Minimality.EdgeTiltBD
public import Minimality.EdgeViewLink
public import MathlibSubset
import Mathlib.Topology.GDelta.MetrizableSpace
public import Minimality.ResidueRows
public import Minimality.LexCell
public import Minimality.TailWire
public import Minimality.Type24CornerOpen

@[expose] public section

/-!
# Type 24: the coordinate `q` of vertex `3`
-/

set_option autoImplicit false

namespace Minimality.MidAssembly

open scoped RealInnerProductSpace Topology
open Finset Filter Topology Minimality Minimality.H21 Minimality.EdgeTilt Minimality.Frame
    Minimality.TailWire Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Corner

/-- `b3 = Y 3 1` in the frame `Y = frameY x 1 0 2 6`. -/
noncomputable def b3 (x : Fin 7 → ℝ³) : ℝ := frameY x 1 0 2 6 3 1

end Minimality.MidAssembly
