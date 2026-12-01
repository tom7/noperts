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

theorem b1tClassBCut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : HoleFull x F) : B1TClassBCut F := by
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

def OpenSpecialAll22 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll22 F → HoleFull x F → IsRupert (univ.image x)

theorem openSpecialAll22_iff_All21 : OpenSpecialAll22 ↔ OpenSpecialAll21 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all22_q45_of_all21 hr hF) hF
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all22_q45_to_all21 hr) hF

theorem openSpecialAll22_iff_R2U : OpenSpecialAll22 ↔ OpenSpecialR2U :=
  openSpecialAll22_iff_All21.trans openSpecialAll21_iff_R2U

theorem openSpecialQU_of_All22 (h : OpenSpecialAll22) : OpenSpecialQU :=
  openSpecialQU_of_All21 (openSpecialAll22_iff_All21.1 h)

theorem open24Rupert_of_split_All22 (h1 : OpenOB1) (h2 : OpenSpecialAll22) : Open24Rupert :=
  open24Rupert_of_split_All21 h1 (openSpecialAll22_iff_All21.1 h2)

end Minimality.T24.OSpec
