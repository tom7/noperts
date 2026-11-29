module

public import Minimality.Type24OffOB1Off03
public import Minimality.Type24OffOB1All12

/-!
# Type 24 off-`OB1`: the chord-`03` cut as a conjunct of the residue (job OFF03L)

nopert229 notes/OFFGLW-SPEC.md, notes/RESMAP-OFFOB1.md section OFF03L.  `Q45ResWAll13` adds `Off03Cut` on both
sides to `Q45ResWAll12` as a top-level conjunct (`Off03Cut` has only the four valley premises, so it is not nested
in the `J64GL` disjunction).  On the hole the cut holds (`off03Cut_of_hole`), so the off-`OB1` Prop at
`Q45ResWAll13` is equivalent to the one at `Q45ResWAll12`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- [OPEN residue] **`Q45ResWAll12` with the chord-`03` cut on both sides**. -/
def Q45ResWAll13 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWAll12 F ∧ Off03Cut F ∧ Off03Cut (Sym.sym24 F)

/-- [PROVED] On the hole, `Q45ResWAll12 ⊆ Q45ResWAll13`. -/
theorem all13_q45_of_all12 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll12 F) (hF : HoleFull x F) :
    Q45ResWAll13 F :=
  ⟨h, (off03Cut_of_hole hF).1, (off03Cut_of_hole hF).2⟩

/-- [PROVED] `Q45ResWAll13 ⊆ Q45ResWAll12` (no hypotheses). -/
theorem all13_q45_to_all12 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll13 F) : Q45ResWAll12 F := h.1

/-- [OPEN] **The combined off-`OB1` Prop at `Q45ResWAll13`** (equivalent: `openSpecialAll13_iff_All12`). -/
def OpenSpecialAll13 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll13 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialAll13 ↔ OpenSpecialAll12`. -/
theorem openSpecialAll13_iff_All12 : OpenSpecialAll13 ↔ OpenSpecialAll12 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (all13_q45_of_all12 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (all13_q45_to_all12 hr) hF⟩

/-- [PROVED] `OpenSpecialAll13 ↔ OpenSpecialR2U`. -/
theorem openSpecialAll13_iff_R2U : OpenSpecialAll13 ↔ OpenSpecialR2U :=
  openSpecialAll13_iff_All12.trans openSpecialAll12_iff_R2U

/-- [PROVED] `OpenSpecialAll13 → OpenSpecialQU`. -/
theorem openSpecialQU_of_All13 (h : OpenSpecialAll13) : OpenSpecialQU :=
  openSpecialQU_of_All12 (openSpecialAll13_iff_All12.1 h)

/-- [PROVED] Generic + combined special (`OpenSpecialAll13`) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_All13 (h1 : OpenOB1) (h2 : OpenSpecialAll13) : Open24Rupert :=
  open24Rupert_of_split_All12 h1 (openSpecialAll13_iff_All12.1 h2)

end Minimality.T24.OSpec
