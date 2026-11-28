module

public import Minimality.Type24OB1VE5

/-!
# Type 24, OB1 side: the frontier with the plain U-side Props (2026-11-28 evening)

The named-closer forms of the off-shape U sides failed one after another (`OB1UMLo` / `OB1UMHi`: 5 exact fresh
samples; `OB1UM4Hi`: Carbon A108 point `q108_u_no_6walls`, certified only by `B0.t0_10_20` and `Cp.t4_40_46`).  This
frontier therefore takes the parent Props `OB1UMinusB1` / `OB1UMinusB2` (Type24OB1U3; conclusion `OB1CloseWallsX`), which
hold on every sample [SAMPLED: 9579 + 182030 fresh exact off-shape U sides, all certified by a wall of
`OB1CloseWallsX`], together with the E/E Props of Type24OB1EE5 and the V/E Props of Type24OB1VE4.  All ten are [OPEN];
see nopert229 notes/OB1-ASSEMBLY.md.
-/

@[expose] public section

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

/-- **The OB1 frontier (2026-11-28 evening):** `OpenOB1` from ten open Props. -/
theorem frontier2_openOB1 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hE : OB1EE3Rest) (hS : OB1EE5PShapePair) (hR : OB1EE3PMRim) (hVF : OB1VE4Fac) (hVR : OB1VE4Rim)
    (hVT : OB1VE4Tie) : OpenOB1 :=
  ee5_openOB1_of_parts0536 hT hW hM1 hM2 (ob1EEOpenEmptyW_of_ee5 hE hS hR) (ve4_0536_of_parts hVF hVR hVT)

/-- **The OB1 frontier with `OB1VE5RimB2`** (Type24OB1VE5) in place of `OB1VE4Rim`: ten open Props. -/
theorem frontier3_openOB1 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hE : OB1EE3Rest) (hS : OB1EE5PShapePair) (hR : OB1EE3PMRim) (hVF : OB1VE4Fac) (hVB : OB1VE5RimB2)
    (hVT : OB1VE4Tie) : OpenOB1 :=
  frontier2_openOB1 hT hW hM1 hM2 hE hS hR hVF (ve5_rim_of_B2 hVB) hVT

end Minimality.T24.Cell
