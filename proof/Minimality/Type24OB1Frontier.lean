module

public import Minimality.Type24OB1VE2
public import Minimality.Type24OB1UM
public import Minimality.Type24OB1EE4

/-!
# Type 24, OB1 side: the current frontier (2026-11-28)

One theorem collecting the newest reductions of the OB1 side of the type-24 hole:
* U side: `OB1UF4TieX`, `OB1UTieWR` (Type24OB1U3), and the off-shape sides `OB1UMLo` / `OB1UMHi` (Type24OB1UM,
  which give `OB1UMinusB1`, `OB1UMinusB2`);
* E/E pairs: `OB1EE3Rest`, `OB1EE4PShapePair`, `OB1EE3PMRim` (Type24OB1EE3 / EE4, which give `OB1EEOpenEmpty`);
* V/E pairs: `OB1VE0536` (Type24OB1VE2: the V side has the 0536.t4 closer; the old `OB1VEClose` is false).
All eight are [OPEN, SAMPLED]; see nopert229 notes/OB1-ASSEMBLY.md.
-/

@[expose] public section

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

/-- **The OB1 frontier:** `OpenOB1` from the eight open Props of 2026-11-28. -/
theorem frontier_openOB1 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hL : OB1UMLo) (hH : OB1UMHi)
    (hE : OB1EE3Rest) (hS : OB1EE4PShapePair) (hR : OB1EE3PMRim) (hZ : OB1VE0536) : OpenOB1 :=
  ve2_openOB1_of_parts0536 hT hW (um_minusB1 hL hH) (um_minusB2 hL hH) (ob1EEOpenEmpty_of_ee4 hE hS hR) hZ

end Minimality.T24.Cell
