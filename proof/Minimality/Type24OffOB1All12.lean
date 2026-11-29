module

public import Minimality.Type24OffOB1R25z
public import Minimality.Type24OffOB1All11

/-!
# Type 24 off-`OB1`: the `R25z` cut as a conjunct of the residue (job OFFR25Z2)

nopert229 notes/RESMAP-OFFOB1.md sections OFFR25Z and OFFR25Z2.  `J64RightG10` adds `R25zCut` on both sides to
`J64RightG9`; on the hole the cut holds (`r25zCut_of_hole`), so the off-`OB1` Prop at `Q45ResWAll12` is equivalent
to the one at `Q45ResWAll11`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **`J64RightG9` with the `R25z` cut on both sides** (`F` and, through `π24`, `sym24 F`). -/
def J64RightG10 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64RightG9 F ∧ R25zCut F ∧ R25zCut (Sym.sym24 F)

/-- [PROVED] On the hole, `J64RightG9 ⊆ J64RightG10`. -/
theorem all12_rightG10_of {F : S0xFac 9 s0x_S24 x} (h : J64RightG9 F) (hF : HoleFull x F) : J64RightG10 F :=
  ⟨h, (r25zCut_of_hole hF).1, (r25zCut_of_hole hF).2⟩

/-- [PROVED] `J64RightG10 ⊆ J64RightG9`. -/
theorem all12_rightG9_of {F : S0xFac 9 s0x_S24 x} (h : J64RightG10 F) : J64RightG9 F := h.1

/-- [OPEN residue] **`Q45ResWAll11` with `J64RightG10` for `J64RightG9`**. -/
def Q45ResWAll12 (F : S0xFac 9 s0x_S24 x) : Prop :=
  NoWall45 x ∧ NoK0S3 F ∧ Q45ResWR33 F ∧ Q45ResWR34 F ∧ Q45ResWR24 F ∧
    (Q45ResWR31 F ∧ J64RightG10 F ∧ J64JL3 F ∧ J64JL3 (Sym.sym24 F)) ∧
    (Q45ResWR9 F ∧ K0S3TieRes F ∧ K0V61Res F ∧ K0E12GRes F)

/-- [PROVED] On the hole, `Q45ResWAll11 ⊆ Q45ResWAll12`. -/
theorem all12_q45_of_all11 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll11 F) (hF : HoleFull x F) :
    Q45ResWAll12 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, all12_rightG10_of hG hF, hJ, hJs⟩, hK⟩

/-- [PROVED] `Q45ResWAll12 ⊆ Q45ResWAll11` (no hypotheses). -/
theorem all12_q45_to_all11 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll12 F) : Q45ResWAll11 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, all12_rightG9_of hG, hJ, hJs⟩, hK⟩

/-- [OPEN] **The combined off-`OB1` Prop at `Q45ResWAll12`** (equivalent: `openSpecialAll12_iff_All11`). -/
def OpenSpecialAll12 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll12 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialAll12 ↔ OpenSpecialAll11`. -/
theorem openSpecialAll12_iff_All11 : OpenSpecialAll12 ↔ OpenSpecialAll11 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (all12_q45_of_all11 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (all12_q45_to_all11 hr) hF⟩

/-- [PROVED] `OpenSpecialAll12 ↔ OpenSpecialR2U`. -/
theorem openSpecialAll12_iff_R2U : OpenSpecialAll12 ↔ OpenSpecialR2U :=
  openSpecialAll12_iff_All11.trans openSpecialAll11_iff_R2U

/-- [PROVED] `OpenSpecialAll12 → OpenSpecialQU`. -/
theorem openSpecialQU_of_All12 (h : OpenSpecialAll12) : OpenSpecialQU :=
  openSpecialQU_of_All11 (openSpecialAll12_iff_All11.1 h)

/-- [PROVED] Generic + combined special (`OpenSpecialAll12`) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_All12 (h1 : OpenOB1) (h2 : OpenSpecialAll12) : Open24Rupert :=
  open24Rupert_of_split_All11 h1 (openSpecialAll12_iff_All11.1 h2)

end Minimality.T24.OSpec
