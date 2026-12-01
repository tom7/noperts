module

public import Minimality.Type24OffOB1All19
public import Minimality.Type24OffOB1R25bbB6w

/-!
# Type 24 off-`OB1`: the B6 arc view as a residue cut (R25bb, `Q < 0`)

`r25bbl_b6w_fcv` (Type24OffOB1R25bbB6w) gives `FaceChordView F 6` on the double right-angle double tie `R25bb`
(six literals) with `Q < 0`, the t-range inequalities `hD hK hT1 hT3a hT3b`, the wedge inequalities `hW0 hW1 hW5`
and the non-degeneracy letters `h01 hf0 hf1`.  So on the hole, `¬ B6wLet F` on both sides (mirror `sym24`):

* `B6wLet F`: the conjunction of those hypotheses.
* `B6wCut F := ¬ B6wLet F`, `b6wCut_of_hole`.
* `Q45ResWAll20 F := Q45ResWAll19 F ∧ B6wCut F ∧ B6wCut (sym24 F)`; `OpenSpecialAll20 ↔ OpenSpecialAll19`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **The B6 arc letters**: the six R25bb equations, `Q < 0`, the t-range and wedge inequalities, and the
non-degeneracy letters (`z1 ≠ z0` not identically, `f6` non-ties). -/
def B6wLet {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 ∧ ⟪x 6 - x 4, x 5 - x 0⟫ = 0 ∧ ⟪x 0 - x 4, x 3 - x 4⟫ = 0 ∧
  ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫ ∧ ⟪x 2 - x 5, x 4 - x 0⟫ = 0 ∧ ⟪x 0 - x 5, x 3 - x 5⟫ = 0 ∧
  ⟪x 3 - x 4, x 3 - x 5⟫ < 0 ∧
  0 < ⟪x 2 - x 1, x 6 - x 4⟫ ∧
  ⟪x 1 - x 5, x 3 - x 5⟫ * ⟪x 2 - x 5, x 6 - x 4⟫ < ⟪x 3 - x 5, x 3 - x 5⟫ * ⟪x 2 - x 1, x 6 - x 4⟫ ∧
  ⟪x 1 - x 5, x 3 - x 5⟫ * ⟪F.N 0, x 6 - x 4⟫ + ⟪F.N 0, x 3 - x 5⟫ * ⟪x 2 - x 1, x 6 - x 4⟫ < 0 ∧
  -⟪F.N 1, x 3 - x 5⟫ * ⟪x 2 - x 5, x 6 - x 4⟫ < ⟪x 3 - x 5, x 3 - x 5⟫ * ⟪F.N 1, x 6 - x 4⟫ ∧
  -⟪F.N 5, x 3 - x 5⟫ * ⟪x 2 - x 5, x 6 - x 4⟫ < ⟪x 3 - x 5, x 3 - x 5⟫ * ⟪F.N 5, x 6 - x 4⟫ ∧
  ⟪F.N 0, x 3 - x 5⟫ < 0 ∧
  ⟪F.N 0, x 3 - x 5⟫ * ⟪F.N 1, x 6 - x 4⟫ < ⟪F.N 1, x 3 - x 5⟫ * ⟪F.N 0, x 6 - x 4⟫ ∧
  ⟪F.N 0, x 3 - x 5⟫ * ⟪F.N 5, x 6 - x 4⟫ < ⟪F.N 5, x 3 - x 5⟫ * ⟪F.N 0, x 6 - x 4⟫ ∧
  ¬(⟪x 1 - x 5, x 3 - x 5⟫ = 0 ∧ ⟪x 1 - x 5, x 6 - x 4⟫ = 0) ∧
  F.f 6 (x 4) ≠ F.f 6 (x 1) ∧ F.f 6 (x 0) ≠ F.f 6 (x 1)

/-- The B6 arc cut: the letters fail. -/
def B6wCut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := ¬ B6wLet F

theorem b6wLet_anyFaceChord (F : S0xFac 9 s0x_S24 x) (hL : B6wLet F) : Gen.AnyFaceChord F := by
  obtain ⟨h4, h5, hra, hb, he, hr5, hQ, hD, hK, hT1, hT3a, hT3b, hW0, hW1, hW5, h01, hf0, hf1⟩ := hL
  exact ⟨6, r25bbl_b6w_fcv F h4 h5 hra hb he hr5 hQ hD hK hT1 hT3a hT3b hW0 hW1 hW5 h01 hf0 hf1⟩

/-- [PROVED] **On the hole, `B6wCut` holds on both sides.** -/
theorem b6wCut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : HoleFull x F) : B6wCut F ∧ B6wCut (sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  exact ⟨fun h => hA (b6wLet_anyFaceChord F h),
    fun h => hA (anyFaceChord_of_sym F (b6wLet_anyFaceChord (sym24 F) h))⟩

/-- The residue with the B6 arc cut on both sides. -/
def Q45ResWAll20 (F : S0xFac 9 s0x_S24 x) : Prop := Q45ResWAll19 F ∧ B6wCut F ∧ B6wCut (sym24 F)

theorem all20_q45_of_all19 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll19 F) (hF : HoleFull x F) :
    Q45ResWAll20 F :=
  ⟨h, (b6wCut_of_hole hF).1, (b6wCut_of_hole hF).2⟩

theorem all20_q45_to_all19 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll20 F) : Q45ResWAll19 F := h.1

def OpenSpecialAll20 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll20 F → HoleFull x F → IsRupert (univ.image x)

theorem openSpecialAll20_iff_All19 : OpenSpecialAll20 ↔ OpenSpecialAll19 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all20_q45_of_all19 hr hF) hF
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    exact h x F hO h4 h5 b1 b2 b3 b4 (all20_q45_to_all19 hr) hF

theorem openSpecialAll20_iff_R2U : OpenSpecialAll20 ↔ OpenSpecialR2U :=
  openSpecialAll20_iff_All19.trans openSpecialAll19_iff_R2U

theorem openSpecialQU_of_All20 (h : OpenSpecialAll20) : OpenSpecialQU :=
  openSpecialQU_of_All19 (openSpecialAll20_iff_All19.1 h)

theorem open24Rupert_of_split_All20 (h1 : OpenOB1) (h2 : OpenSpecialAll20) : Open24Rupert :=
  open24Rupert_of_split_All19 h1 (openSpecialAll20_iff_All19.1 h2)

end Minimality.T24.OSpec
