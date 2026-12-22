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

end Minimality.T24.OSpec
