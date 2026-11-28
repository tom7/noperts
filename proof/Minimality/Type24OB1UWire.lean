module

public import Minimality.Type24OB1U
public import Minimality.Type24CorePieces23

/-!
# Type 24 on `OB1`: `OB1UB43` is a theorem
(nopert229 notes/OB1-ASSEMBLY.md, section OB1U)

`b₄ < b₃` on a U residue side follows from `φ₃(u) > 0` alone (Hydrogen Task HI, `b4_lt_b3_of_phi3u`, via the
identity `(b₃ c₄ - b₄ c₃) φ₃(u) + b₃ h₄ (-f₃(x₁)) = h₀ (b₃ - b₄) (-f₃(x₁))`; Carbon A100 Thm 1.1 states the same).
`CbarIn` and `C164EndShape` are not needed.  So the `OB1` chain loses the hypothesis `OB1UB43`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

/-- `OB1UB43` holds: `OB1URes` contains `φ₃(u) > 0`. -/
theorem ob1UB43_holds : OB1UB43 := fun _ F _ hR _ => b4_lt_b3_of_phi3u F hR.2.1

/-- The U-side reduction without `OB1UB43`. -/
theorem ob1OpenEmpty'_of_partsUW (hF : OB1UF4) (hW : OB1UTieW) (hM : OB1UMinus) (hT : OB1UTie)
    (hEE : OB1EEOpenEmpty) (hV : OB1VOpenEmpty) : OB1OpenEmpty' :=
  ob1OpenEmpty'_of_partsU ob1UB43_holds hF hW hM hT hEE hV

/-- `OpenOB1` from the six remaining named parts. -/
theorem openOB1_of_partsUW (hF : OB1UF4) (hW : OB1UTieW) (hM : OB1UMinus) (hT : OB1UTie)
    (hEE : OB1EEOpenEmpty) (hV : OB1VOpenEmpty) : OpenOB1 :=
  openOB1_of_partsU ob1UB43_holds hF hW hM hT hEE hV

end Minimality.T24.Cell
