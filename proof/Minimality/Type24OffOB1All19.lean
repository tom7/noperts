module

public import Minimality.Type24OffOB1All18
public import Minimality.Type24OffOB1R25bbA7w

/-!
# Type 24 off-`OB1`: the A7 arc view as a residue cut (R25bb, `Q < 0`)

`r25bbl_A7w_fcv` (Type24OffOB1R25bbA7w) gives `FaceChordView F 7` on the double right-angle double tie `R25bb`
(six literals) with `Q < 0`, one of the two depth letters `hA7` at the arc base, and the non-degeneracy letters
`h02 / h06 / h26 / hoff`.  So on the hole, `¬ A7wLet F` on both sides (mirror `sym24`, `anyFaceChord_of_sym`):

* `A7wLet F`: the conjunction of those hypotheses (the six R25bb equations, `hQ`, `hA7`, `h02`, `h06`, `h26`, `hoff`).
* `A7wCut F := ¬ A7wLet F`, `a7wCut_of_hole`.
* `Q45ResWAll19 F := Q45ResWAll18 F ∧ A7wCut F ∧ A7wCut (sym24 F)`; `OpenSpecialAll19 ↔ OpenSpecialAll18`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **The A7 arc letters**: the six R25bb equations, `Q < 0`, a depth letter of `z6` against `z0` or `z2` at the arc
base `r25bbl_uA7 x 0`, and the non-degeneracy letters of the chord `0 2 6`. -/
def A7wLet {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 ∧ ⟪x 6 - x 4, x 5 - x 0⟫ = 0 ∧ ⟪x 0 - x 4, x 3 - x 4⟫ = 0 ∧
  ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫ ∧ ⟪x 2 - x 5, x 4 - x 0⟫ = 0 ∧ ⟪x 0 - x 5, x 3 - x 5⟫ = 0 ∧
  ⟪x 3 - x 4, x 3 - x 5⟫ < 0 ∧
  (0 < ⟪x 6 - x 0, r25bbl_uA7 x 0⟫ ∨ 0 < ⟪x 6 - x 2, r25bbl_uA7 x 0⟫) ∧
  ¬(⟪x 0 - x 2, x 3 - x 2⟫ = 0 ∧ ⟪x 0 - x 2, x 6 - x 2⟫ = 0) ∧
  ¬(⟪x 0 - x 6, x 3 - x 2⟫ = 0 ∧ ⟪x 0 - x 6, x 6 - x 2⟫ = 0) ∧
  ¬(⟪x 2 - x 6, x 3 - x 2⟫ = 0 ∧ ⟪x 2 - x 6, x 6 - x 2⟫ = 0) ∧
  r25bbl_hoff F 7 6 2 0

/-- The A7 arc cut: the letters fail. -/
def A7wCut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := ¬ A7wLet F

theorem a7wLet_anyFaceChord (F : S0xFac 9 s0x_S24 x) (hL : A7wLet F) : Gen.AnyFaceChord F := by
  obtain ⟨h4, h5, hra, hb, he, hr5, hQ, hA7, h02, h06, h26, hoff⟩ := hL
  exact ⟨7, r25bbl_A7w_fcv F h4 h5 hra hb he hr5 hQ hA7 h02 h06 h26 hoff⟩

/-- [PROVED] **On the hole, `A7wCut` holds on both sides.** -/
theorem a7wCut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : HoleFull x F) : A7wCut F ∧ A7wCut (sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  exact ⟨fun h => hA (a7wLet_anyFaceChord F h),
    fun h => hA (anyFaceChord_of_sym F (a7wLet_anyFaceChord (sym24 F) h))⟩

/-- The residue with the A7 arc cut on both sides. -/
def Q45ResWAll19 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWAll18 F ∧ A7wCut F ∧ A7wCut (sym24 F)

theorem all19_q45_of_all18 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll18 F) (hF : HoleFull x F) :
    Q45ResWAll19 F :=
  ⟨h, (a7wCut_of_hole hF).1, (a7wCut_of_hole hF).2⟩

theorem all19_q45_to_all18 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll19 F) : Q45ResWAll18 F := h.1

def OpenSpecialAll19 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll19 F → HoleFull x F → IsRupert (univ.image x)

theorem openSpecialAll19_iff_All18 : OpenSpecialAll19 ↔ OpenSpecialAll18 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all19_q45_of_all18 hr hF) hF
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all19_q45_to_all18 hr) hF

theorem openSpecialAll19_iff_R2U : OpenSpecialAll19 ↔ OpenSpecialR2U :=
  openSpecialAll19_iff_All18.trans openSpecialAll18_iff_R2U

theorem openSpecialQU_of_All19 (h : OpenSpecialAll19) : OpenSpecialQU :=
  openSpecialQU_of_All18 (openSpecialAll19_iff_All18.1 h)

theorem open24Rupert_of_split_All19 (h1 : OpenOB1) (h2 : OpenSpecialAll19) : Open24Rupert :=
  open24Rupert_of_split_All18 h1 (openSpecialAll19_iff_All18.1 h2)

end Minimality.T24.OSpec
