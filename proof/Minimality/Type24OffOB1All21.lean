module

public import Minimality.Type24OffOB1All20
public import Minimality.Type24OffOB1B1TClassA
public import Minimality.Type24OffOB1Spine4

/-!
# Type 24 off-`OB1`: B1T `S3` class A as a residue cut (job B1T-CLASSA-LEAN)

`b1tx2_s3_classA_not_open` (Type24OffOB1B1TClassA) holds for every `F`, so no hole is needed:

* `B1TClassACut F`: on the B1T corner (`ResB1T x s`, decomposition of `x 3`, `S3`) with `f3 x1 < f3 x6`, both
  `oblX0 x 4 < 1` and `oblX0 x 5 < 1`; proved for every `F` (`b1tClassACut`);
* `Q45ResWAll21 F := Q45ResWAll20 F ∧ B1TClassACut F ∧ B1TClassACut (sym24 F)`; `OpenSpecialAll21 ↔ OpenSpecialAll20`.

Under the premises of `OpenSpecialAll21` (`1 ≤ oblX0 x 4`) the class-A disjunct of `B1TS3Cut` (All15) is unreachable.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **B1T class A cut**: on the B1T `S3` corner with `f3 x1 < f3 x6`, `oblX0 x 4 < 1 ∧ oblX0 x 5 < 1`. -/
def B1TClassACut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ s t : ℝ, ResB1T x s → x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) →
    F.f 3 (x 2) = F.f 3 (x 6) → F.f 3 (x 1) < F.f 3 (x 6) → oblX0 x 4 < 1 ∧ oblX0 x 5 < 1

/-- [PROVED] **`B1TClassACut` holds for every `F`** (no hole needed). -/
theorem b1tClassACut (F : S0xFac 9 s0x_S24 x) : B1TClassACut F := by
  intro s t hR _ hS3 hlt
  have hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := sp4_c_pos F hR.2.2.2.1
  obtain ⟨h1, h2⟩ := hR.2.2.2.2
  have htie : ⟪x 2 - x 6, x 5 - x 0⟫ = 0 := by
    rw [inner_sub_left]; linarith
  exact b1tx2_s3_classA_not_open F hS3 hlt hc htie

/-- The residue with the B1T class A cut on both sides. -/
def Q45ResWAll21 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWAll20 F ∧ B1TClassACut F ∧ B1TClassACut (sym24 F)

theorem all21_q45_of_all20 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll20 F) : Q45ResWAll21 F :=
  ⟨h, b1tClassACut F, b1tClassACut (sym24 F)⟩

theorem all21_q45_to_all20 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll21 F) : Q45ResWAll20 F := h.1

def OpenSpecialAll21 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll21 F → HoleFull x F → IsRupert (univ.image x)

theorem openSpecialAll21_iff_All20 : OpenSpecialAll21 ↔ OpenSpecialAll20 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all21_q45_of_all20 hr) hF
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all21_q45_to_all20 hr) hF

theorem openSpecialAll21_iff_R2U : OpenSpecialAll21 ↔ OpenSpecialR2U :=
  openSpecialAll21_iff_All20.trans openSpecialAll20_iff_R2U

theorem openSpecialQU_of_All21 (h : OpenSpecialAll21) : OpenSpecialQU :=
  openSpecialQU_of_All20 (openSpecialAll21_iff_All20.1 h)

theorem open24Rupert_of_split_All21 (h1 : OpenOB1) (h2 : OpenSpecialAll21) : Open24Rupert :=
  open24Rupert_of_split_All20 h1 (openSpecialAll21_iff_All20.1 h2)

end Minimality.T24.OSpec
