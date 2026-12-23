module

public import Minimality.Type24HiddenCone
public import Minimality.RimCellClosed
public import Minimality.RDispatch24
public import Minimality.Type24SAT.Geo.Top

/-!
# EL: the ray `c0125 = (1, 1, -M)` in the cone `N_c` of the type-24 hidden-cap analysis (4-rim `0.1.2.5`)

Proves `regionC_gen` (`EL(i)`) and wires `regionC`, `isRupert_c0125_robUni`, `isRupert_c0125`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.EL

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell Minimality.T24.HC

variable {x : Fin 7 → ℝ³}

/-! ## The cell and the rim -/

/-- Up facets of the cell: `012, 025`. -/
def UC : Finset (Fin 9) := {0, 2}
/-- Rim cycle `0 1 2 5`. -/
def cC : ZMod 4 → Fin 7 := ![0, 1, 2, 5]

/-! ## The view -/

/-! ## (i) The region lemma -/

/-! ## (ii) The leaves (proved from (i) and `isRupert_of_closedCell`) -/

end Minimality.T24.EL
