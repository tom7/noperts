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
# The middle region: definitions and facet signs

Middle = `b3 > 1` (facet B down at `u = x3 - x2`) and `g >= 0` (facet E up / edge-on at `u`).
-/

set_option autoImplicit false

namespace Minimality.MidAssembly

open scoped RealInnerProductSpace Topology
open Finset Filter Topology Minimality Minimality.H21 Minimality.EdgeTilt Minimality.Frame
    Minimality.TailWire Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Corner

/-- `b3 = Y 3 1` in the frame `Y = frameY x 1 0 2 6`. -/
noncomputable def b3 (x : Fin 7 → ℝ³) : ℝ := frameY x 1 0 2 6 3 1

/-- `g = det[Y4 - Y0, Y6 - Y0, Y3 - Y2]`. -/
noncomputable def gdet (x : Fin 7 → ℝ³) : ℝ :=
  (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0,
    frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
    frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det

end Minimality.MidAssembly
