module

public import Minimality.Type24OffOB1All27
public import Minimality.Type24OffOB1B1TLet4

/-!
# Type 24 off-`OB1`: the B1T X6 cut with three more letters derived (2026-12-01)

nopert229 notes/RISK-OFFOB1-1201.md (B1T TIE STRATA VS CBARIN).  `B1TCut4 F` (Type24OffOB1B1TLet4): on `B1T` with `X6`,
`K < 0`, `a4, a5 >= 1`, `B3`, `B4`, the letters `B1TLet4` (`B1TLet3` without `f3 x6 ≠ f3 x1`, the foot clause and
`<x1, sp4U> ≠ <x6, sp4U>`, all automatic there) fail.  It holds on the hole, on both sides (`b1tCut4_of_hole`).

* `Q45ResWAll28 F := Q45ResWAll27 F ∧ B1TCut4 F ∧ B1TCut4 (sym24 F)`; `OpenSpecialAll28 ↔ OpenSpecialAll27`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- The residue with the B1T X6 cut `B1TCut4` on both sides. -/
def Q45ResWAll28 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWAll27 F ∧ B1TCut4 F ∧ B1TCut4 (sym24 F)

theorem all28_q45_of_all27 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll27 F) (hF : HoleFull x F) :
    Q45ResWAll28 F :=
  ⟨h, (b1tCut4_of_hole hF).1, (b1tCut4_of_hole hF).2⟩

theorem all28_q45_to_all27 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll28 F) : Q45ResWAll27 F := h.1

def OpenSpecialAll28 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll28 F → HoleFull x F → IsRupert (univ.image x)

theorem openSpecialAll28_iff_All27 : OpenSpecialAll28 ↔ OpenSpecialAll27 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all28_q45_of_all27 hr hF) hF
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all28_q45_to_all27 hr) hF

theorem openSpecialAll28_iff_R2U : OpenSpecialAll28 ↔ OpenSpecialR2U :=
  openSpecialAll28_iff_All27.trans openSpecialAll27_iff_R2U

theorem openSpecialQU_of_All28 (h : OpenSpecialAll28) : OpenSpecialQU :=
  openSpecialQU_of_All27 (openSpecialAll28_iff_All27.1 h)

theorem open24Rupert_of_split_All28 (h1 : OpenOB1) (h2 : OpenSpecialAll28) : Open24Rupert :=
  open24Rupert_of_split_All27 h1 (openSpecialAll28_iff_All27.1 h2)

end Minimality.T24.OSpec
