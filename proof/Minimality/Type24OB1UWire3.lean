module

public import Minimality.Type24OB1UWire2
public import Minimality.Type24CorePieces29
public import Minimality.Type24CorePieces23

/-!
# Type 24 on `OB1`: `OB1UCross` is a theorem
(nopert229 notes/OB1-ASSEMBLY.md, sections OB1U2 and HO)

The `cell0164` cross tie never occurs under `OB1`, `c₃ < c₄`, `b₄ < b₃` and no `Crown_06` at `x₄ - x₃`: Hydrogen Task
HO (`ho_cross_close`, all nine pair combinations).  `b₄ < b₃` comes from `φ₃(u) > 0` (`b4_lt_b3_of_phi3u`).  So the
premise `C164CrossTie` of `OB1UCross` is never satisfied, and the `OB1` chain loses that hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

/-- `OB1UCross` holds (its cross-tie premise is empty). -/
theorem crw_ob1UCross : OB1UCross := by
  intro x F _ hO _ hR hS hnc hX
  exact absurd hX (ho_cross_close F hO hS.1 (b4_lt_b3_of_phi3u F hR.2.1) hnc)

/-- `OpenOB1` from the six remaining named parts. -/
theorem crw_openOB1_of_parts (hT : OB1UF4TieX) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hEE : OB1EEOpenEmpty) (hVE : OB1VEClose) : OpenOB1 :=
  f4w_openOB1_of_parts hT hW hM1 hM2 crw_ob1UCross hEE hVE

end Minimality.T24.Cell
