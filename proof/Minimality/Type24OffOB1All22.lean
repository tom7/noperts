module

public import Minimality.Type24OffOB1All21
public import Minimality.Type24OffOB1B1TClassB

/-!
# Type 24 off-`OB1`: B1T `S3` class B as a residue cut (job B1T-CLASSB-LEAN)

nopert229 notes/B1TX2-SPEC.md section 15.  On the B1T `S3` corner with `f3 x6 < f3 x1` and the open-region
premises `1 ≤ oblX0 x 4`, `1 ≤ oblX0 x 5`, nine of the twelve letters of `B1TX2CLet` and all of `B1TX2CSep` are
derived (`Type24OffOB1B1TClassB`); only `B1TX2CLet'` (`t10`, `t13`, the foot of `3`) remains:

* `B1TClassBCut F`: on that corner, `¬ B1TX2CLet' F`; holds on the hole (`b1tClassBCut_of_hole`, via
  `¬ AnyFaceChord`: `b1tx2cb_viewC` gives a face chord otherwise);
* `Q45ResWAll22 F := Q45ResWAll21 F ∧ B1TClassBCut F`; `OpenSpecialAll22 ↔ OpenSpecialAll21`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **B1T class B cut**: on the B1T `S3` corner with `f3 x6 < f3 x1` in the open region
(`1 ≤ oblX0 x 4`, `1 ≤ oblX0 x 5`), the three named letters `B1TX2CLet'` fail. -/
def B1TClassBCut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ s t : ℝ, ResB1T x s → x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) →
    F.f 3 (x 2) = F.f 3 (x 6) → F.f 3 (x 6) < F.f 3 (x 1) → 1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
      ¬ B1TX2CLet' F

private theorem b1tClassBCut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : HoleFull x F) : B1TClassBCut F := by
  intro s t hR hd hS3 hC a4 a5 hL
  exact hF.1.2.2.1 ⟨5, b1tx2cb_viewC F hd hR.2.1 hR.2.2.2.1 hR.2.2.2.2 hS3 hL hC (cb_obl F 4 a4)
    (cb_obl F 5 a5)⟩

/-- The residue with the B1T class B cut. -/
def Q45ResWAll22 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWAll21 F ∧ B1TClassBCut F

theorem all22_q45_of_all21 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll21 F) (hF : HoleFull x F) :
    Q45ResWAll22 F :=
  ⟨h, b1tClassBCut_of_hole hF⟩

theorem all22_q45_to_all21 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll22 F) : Q45ResWAll21 F := h.1

end Minimality.T24.OSpec
