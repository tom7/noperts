module

public import Minimality.Type24BeltCell
public import Minimality.EdgePlaneLevel
public import Minimality.EdgePlaneHidden
public import Minimality.Type24SplitFamily
public import Minimality.Type24LexEP

/-!
# The `w_C` leaf and the `T_0` family leaf (`FL1`–`FL3`)

* `FL2`, `FL1`, `FL3` (the `T_0` family leaf, `wc_edgePlaneAny`, `holeLeaf_not_wc`, ...): deleted
  (11-27 pass 2); the `w_C` leaf and `T_0` family are now cells of `Type24Cell` (`wcCert_cellCert`).
  What remains are the shared helpers used by the cell translations.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter
open scoped Topology
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.DeepC

namespace Minimality.T24.TwoCone

/-! ## FL2: `T_0` family leaf -/

/-! ## FL1: `w_C` leaf -/

/-- The 5-rim `[0, 5, 2, 3, 6]` for the `w_C` cell. -/
def wcRim : ZMod 5 → Fin 7 := ![0, 5, 2, 3, 6]

theorem wcRim_inj : Function.Injective wcRim := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

/-! ## FL3: Hole facts -/

/-! ## FM1: `π_24` twin of the `w_C` leaf -/

/-! ## FM2: Packaged two-cone residue -/

end Minimality.T24.TwoCone
