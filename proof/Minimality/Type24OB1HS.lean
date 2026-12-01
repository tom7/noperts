module

public import Minimality.Type24CorePieces33
public import Minimality.Type24OB1UM
public import Minimality.Type24OB1EE8

/-!
# OB1 chains with `OB1UTieWR` discharged (Task HS, Hydrogen)

`hs_ob1UTieWR : OB1UTieWR` (Type24CorePieces33) plugged into the frontier chains.
-/

@[expose] public section

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

theorem hs_um_openOB1_of_parts (hT : OB1UF4TieX) (hL : OB1UMLo) (hH : OB1UMHi)
    (hEE : OB1EEOpenEmpty) (hVE : OB1VEClose) : OpenOB1 :=
  um_openOB1_of_parts hT hs_ob1UTieWR hL hH hEE hVE

theorem hs_ee8_frontier_openOB1 (hT : OB1UF4TieX) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hE : OB1EE8Rest) (hS : OB1EE7PSigma) (hR : OB1EE6PMRim) (hLs : OB1VE6Ls) (hVTl : OB1VE6Tail)
    (hVT : OB1VE4Tie) : OpenOB1 :=
  ee8_frontier_openOB1 hT hs_ob1UTieWR hM1 hM2 hE hS hR hLs hVTl hVT

end Minimality.T24.Cell
