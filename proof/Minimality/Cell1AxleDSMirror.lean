import Minimality.Cell1AxleDS
import Minimality.Cell1Mirror

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.Cell1Mirror Minimality.T24.Sym
open Minimality.Cell1AxleDS

namespace Minimality.Cell1AxleDSMirror

variable {x : Fin 7 → ℝ³}

/-- `¬ IsRupert` transports along `pi24`. -/
theorem notRupert_pi24 (hR : ¬ IsRupert (univ.image x)) : ¬ IsRupert (univ.image (x ∘ pi24)) :=
  fun h => hR (isRupert_of_comp_pi24 h)

/-- **`axleDS_fail`, pi24 mirror** (view `x4 - x0`, rim `4-6-1-2-5`, pair `6-1`, apex `5`), in the original
coordinates.  Mirror hypotheses `a = X0(4) < 1` and `t < 1` (written as `X2(3) X6(4) - X2(4) X6(3) < X6(4) X2(5) - X6(5) X2(4)`).
Orientation: the original theorem has no orientation hypothesis, so none here. -/
theorem axleDS_fail_M (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hR : ¬ IsRupert (univ.image x))
    (hd : oblX0 x 4 < 1)
    (hs1 : oblX2 x 3 * oblX6 x 4 - oblX2 x 4 * oblX6 x 3 < oblX6 x 4 * oblX2 x 5 - oblX6 x 5 * oblX2 x 4) :
    oblX2 x 5 * (1 - oblX0 x 4) ≤ oblX2 x 4 * (1 - oblX0 x 5) ∨
    oblX0 x 5 * oblX2 x 4 ≤ (1 - oblX0 x 4) * (1 - oblX2 x 5) ∨
    oblX2 x 4 * (oblX0 x 5 + oblX6 x 5) + (1 - oblX2 x 5) * (oblX0 x 4 + oblX6 x 4 - 1) = 0 ∨
    oblX6 x 5 * (1 - oblX0 x 4) = oblX6 x 4 * (1 - oblX0 x 5) ∨
    ⟪x 2 - x 1, x 4 - x 0⟫ ≤ 0 ∨ ⟪x 5 - x 2, x 4 - x 0⟫ ≤ 0 ∨ ⟪x 4 - x 5, x 4 - x 0⟫ ≤ 0 ∨
    ⟪x 6 - x 4, x 4 - x 0⟫ ≤ 0 ∨ ¬ FootOK (x ∘ pi24) := by
  have := axleDS_fail (x := x ∘ pi24) (sym24 F) (holeLeaf_pi24 h) (notRupert_pi24 hR)
    (by simpa only [oblX0_comp_pi24, pi24_5] using hd)
    (by simpa only [oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_3, pi24_4, pi24_5] using hs1)
  simpa only [oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_0, pi24_1, pi24_2, pi24_3, pi24_4,
    pi24_5, pi24_6, Function.comp_apply] using this

/-- `axleDS_fail'`, pi24 mirror: the foot row in closed form. -/
theorem axleDS_fail'_M (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hR : ¬ IsRupert (univ.image x))
    (hd : oblX0 x 4 < 1)
    (hs1 : oblX2 x 3 * oblX6 x 4 - oblX2 x 4 * oblX6 x 3 < oblX6 x 4 * oblX2 x 5 - oblX6 x 5 * oblX2 x 4) :
    oblX2 x 5 * (1 - oblX0 x 4) ≤ oblX2 x 4 * (1 - oblX0 x 5) ∨
    oblX0 x 5 * oblX2 x 4 ≤ (1 - oblX0 x 4) * (1 - oblX2 x 5) ∨
    oblX2 x 4 * (oblX0 x 5 + oblX6 x 5) + (1 - oblX2 x 5) * (oblX0 x 4 + oblX6 x 4 - 1) = 0 ∨
    oblX6 x 5 * (1 - oblX0 x 4) = oblX6 x 4 * (1 - oblX0 x 5) ∨
    ⟪x 2 - x 1, x 4 - x 0⟫ ≤ 0 ∨ ⟪x 5 - x 2, x 4 - x 0⟫ ≤ 0 ∨ ⟪x 4 - x 5, x 4 - x 0⟫ ≤ 0 ∨
    ⟪x 6 - x 4, x 4 - x 0⟫ ≤ 0 ∨
    ⟪x 5 - x 1, x 4 - x 0⟫ * ⟪x 6 - x 1, x 4 - x 0⟫ < ⟪x 5 - x 1, x 6 - x 1⟫ * ⟪x 4 - x 0, x 4 - x 0⟫ := by
  have := axleDS_fail' (x := x ∘ pi24) (sym24 F) (holeLeaf_pi24 h) (notRupert_pi24 hR)
    (by simpa only [oblX0_comp_pi24, pi24_5] using hd)
    (by simpa only [oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_3, pi24_4, pi24_5] using hs1)
  simpa only [oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_0, pi24_1, pi24_2, pi24_3, pi24_4,
    pi24_5, pi24_6, Function.comp_apply] using this

end Minimality.Cell1AxleDSMirror
