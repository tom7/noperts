module

public import Minimality.Type24OffOB1All16

/-!
# Type 24 off-`OB1`: the `M025Let3` / `BBMLet` cut on both sides (GLw24 / GLw25 corners)

nopert229 notes/HOLE24-CENSUS-1130.md sections 8 / 8b: on the GLw25 / GLw24 corners every sampled residue point is closed by
`Off03Let`, `M025Let3` or `BBMLet` (0 of 2687 outside; `M025Let3` needed on 266, `BBMLet` on 1).  Both are premise-free
views (`m025_anyFaceChord3`, `bbm_anyFaceChord`), so `MBCut` holds on the hole on both sides; `OpenSpecialAll17 ↔ OpenSpecialAll16`.
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **The `025` / `BBM` letter cut**: neither `M025Let3` nor `BBMLet` holds (premise-free views). -/
def MBCut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := ¬ M025Let3 F ∧ ¬ BBMLet F

/-- [PROVED] **On the hole, `MBCut` holds on both sides** (`m025_anyFaceChord3`, `bbm_anyFaceChord`,
`anyFaceChord_of_sym`). -/
theorem mbCut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : HoleFull x F) : MBCut F ∧ MBCut (sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  refine ⟨⟨fun h => hA (m025_anyFaceChord3 F h), fun h => hA (bbm_anyFaceChord F h)⟩,
    fun h => hA (anyFaceChord_of_sym F (m025_anyFaceChord3 (sym24 F) h)),
    fun h => hA (anyFaceChord_of_sym F (bbm_anyFaceChord (sym24 F) h))⟩

/-- The residue with the `025` / `BBM` cut on both sides. -/
def Q45ResWAll17 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWAll16 F ∧ MBCut F ∧ MBCut (sym24 F)

theorem all17_q45_of_all16 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll16 F) (hF : HoleFull x F) :
    Q45ResWAll17 F :=
  ⟨h, (mbCut_of_hole hF).1, (mbCut_of_hole hF).2⟩

theorem all17_q45_to_all16 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll17 F) : Q45ResWAll16 F := h.1

def OpenSpecialAll17 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll17 F → HoleFull x F → IsRupert (univ.image x)

theorem openSpecialAll17_iff_All16 : OpenSpecialAll17 ↔ OpenSpecialAll16 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all17_q45_of_all16 hr hF) hF
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all17_q45_to_all16 hr) hF

theorem openSpecialAll17_iff_R2U : OpenSpecialAll17 ↔ OpenSpecialR2U :=
  openSpecialAll17_iff_All16.trans openSpecialAll16_iff_R2U

theorem openSpecialQU_of_All17 (h : OpenSpecialAll17) : OpenSpecialQU :=
  openSpecialQU_of_All16 (openSpecialAll17_iff_All16.1 h)

theorem open24Rupert_of_split_All17 (h1 : OpenOB1) (h2 : OpenSpecialAll17) : Open24Rupert :=
  open24Rupert_of_split_All16 h1 (openSpecialAll17_iff_All16.1 h2)

end Minimality.T24.OSpec
