module

public import Minimality.Type24OB1VE8

/-!
# Type24OB1VE8T7

OB1 VE8 T7a: on a V side (b3 > 1, <N3, a2u> <= 0), h236 x 4 < h236 x 0 gives phi4(v3) > 0, a sign identity through Lemma M (HR-REVIEW-1201, OB1 VE8 T7 DERIVATION). CbarIn, prescribed in the spec, is not needed and was dropped. First step of ve8_t7_alone (workflow lean-tiered: Haiku 0/1, Sonnet proved; the run's leanverify used the wrong default namespace).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236
open Minimality.T24.TwoCone
theorem ve8_N4_v3_pos_alg (α α3 γ3 δ3 γ4 s t ω a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ)
    (hΔ : b4 * c5 - b5 * c4 ≠ 0)
    (ha : a3 = 1 + s * (a4 - 1) + t * (a5 - 1)) (hb : b3 = s * b4 + t * b5)
    (hc : c3 = s * c4 + t * c5) (hH : 1 + ω * a3 - b3 - c3 = 0)
    (hF4 : α3 * (1 - a4) + γ3 * b4 + δ3 * c4 = 0)
    (hF5 : α3 * (1 - a5) + γ3 * b5 + δ3 * c5 = 0)
    (hE4 : b4 * γ4 = α * (a4 + c4 - 1)) :
    b4 * ((-(α3 + γ3)) * (-α - γ4) - (δ3 - γ3) * (-α * (a3 + c3) + (b3 - 1) * γ4)) =
      -(α * a3 * (ω * (1 - a4) + b4 + c4) * (-(α3 + δ3))) := by
  have hγ : γ3 * (b4 * c5 - b5 * c4) = -α3 * (c5 * (1 - a4) - c4 * (1 - a5)) := by
    linear_combination c5 * hF4 - c4 * hF5
  have hδ : δ3 * (b4 * c5 - b5 * c4) = α3 * (b5 * (1 - a4) - b4 * (1 - a5)) := by
    linear_combination b4 * hF5 - b5 * hF4
  have hZ : (b4 * c5 - b5 * c4) * ((α3 + γ3) * b4 + (δ3 - γ3) * b4 * (a3 + c3)
      + ((α3 + γ3) - (δ3 - γ3) * (b3 - 1)) * (a4 + c4 - 1)
      - a3 * (ω * (1 - a4) + b4 + c4) * (α3 + δ3)) = 0 := by
    subst ha hb hc
    linear_combination
      (b4 - b4 * ((1 + s * (a4 - 1) + t * (a5 - 1)) + (s * c4 + t * c5))
        + (s * b4 + t * b5) * (a4 + c4 - 1)) * hγ
      + (b4 * ((1 + s * (a4 - 1) + t * (a5 - 1)) + (s * c4 + t * c5))
        - ((s * b4 + t * b5) - 1) * (a4 + c4 - 1)
        - (1 + s * (a4 - 1) + t * (a5 - 1)) * (ω * (1 - a4) + b4 + c4)) * hδ
      + (α3 * (-(1 - a4) * ((b4 * c5 - b5 * c4) + (b5 * (1 - a4) - b4 * (1 - a5))))) * hH
  have hW : (α3 + γ3) * b4 + (δ3 - γ3) * b4 * (a3 + c3)
      + ((α3 + γ3) - (δ3 - γ3) * (b3 - 1)) * (a4 + c4 - 1)
      - a3 * (ω * (1 - a4) + b4 + c4) * (α3 + δ3) = 0 := by
    rcases mul_eq_zero.mp hZ with h | h
    · exact absurd h hΔ
    · exact h
  linear_combination ((α3 + γ3) - (δ3 - γ3) * (b3 - 1)) * hE4 + α * hW

theorem ve8_N4_v3_pos (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) (h4 : h236 x 4 < h236 x 0) : 0 < ⟪F.N 4, a2v3 x F⟫ := by
  have T := type24OfFac F
  obtain ⟨s, t, -, -, -, hA, hB, hC'⟩ := Minimality.T24.A7.lemmaM_coords F
  have h3 := faceV3_N3_E1 F hb3 hN3
  have hD := faceV3_v3_mul F h3 (F.N 4)
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hom : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := div_mul_cancel₀ _ ha3.ne'
  have hΔ : oblX2 x 4 * oblX6 x 5 - oblX2 x 5 * oblX6 x 4 ≠ 0 := by
    have := Minimality.T24.A1.D45_pos F
    intro h
    linarith
  have hF4 : F.f 3 (x 1) * (1 - oblX0 x 4) + (F.f 3 (x 2) - F.f 3 (x 1)) * oblX2 x 4
      + (F.f 3 (x 6) - F.f 3 (x 1)) * oblX6 x 4 = 0 := by
    have e := fac_eval F 3 4
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e
    linear_combination (-1 : ℝ) * e
  have hF5 : F.f 3 (x 1) * (1 - oblX0 x 5) + (F.f 3 (x 2) - F.f 3 (x 1)) * oblX2 x 5
      + (F.f 3 (x 6) - F.f 3 (x 1)) * oblX6 x 5 = 0 := by
    have e := fac_eval F 3 5
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e
    linear_combination (-1 : ℝ) * e
  have hE4 : oblX2 x 4 * (F.f 4 (x 2) - F.f 4 (x 1))
      = F.f 4 (x 1) * (oblX0 x 4 + oblX6 x 4 - 1) := by
    have e := fac_eval F 4 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
    linear_combination (-1 : ℝ) * e
  have ha : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by
    linear_combination hA
  have hb : oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 := hB
  have hc : oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := hC'
  have hH : 1 + omega3 x * oblX0 x 3 - oblX2 x 3 - oblX6 x 3 = 0 := by
    linear_combination hom
  have P := ve8_N4_v3_pos_alg (F.f 4 (x 1)) (F.f 3 (x 1)) (F.f 3 (x 2) - F.f 3 (x 1))
    (F.f 3 (x 6) - F.f 3 (x 1)) (F.f 4 (x 2) - F.f 4 (x 1)) s t (omega3 x)
    (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) hΔ ha hb hc hH hF4 hF5 hE4
  have hp : ⟪F.N 3, x 3 - x 2⟫ = -F.f 3 (x 2) := by
    rw [← F.hN 3 (x 3) (x 2), F.zero 3 3 (by decide)]
    ring
  have hq : ⟪F.N 3, x 6 - x 2⟫ = F.f 3 (x 6) - F.f 3 (x 2) := (F.hN 3 (x 6) (x 2)).symm
  have hY1 : ⟪F.N 4, x 3 - x 2⟫ = -F.f 4 (x 1) * (oblX0 x 3 + oblX6 x 3)
      + (oblX2 x 3 - 1) * (F.f 4 (x 2) - F.f 4 (x 1)) := by
    rw [← F.hN 4 (x 3) (x 2)]
    have e := fac_eval F 4 3
    rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
    linear_combination e
  have hY2 : ⟪F.N 4, x 6 - x 2⟫ = -F.f 4 (x 1) - (F.f 4 (x 2) - F.f 4 (x 1)) := by
    rw [← F.hN 4 (x 6) (x 2), F.zero 4 6 (by decide)]
    ring
  rw [hp, hq, hY1, hY2] at hD
  have key : oblX2 x 4 * (-F.f 3 (x 6)) * ⟪F.N 4, a2v3 x F⟫
      = (-F.f 4 (x 1) * oblX0 x 3 * (omega3 x * (1 - oblX0 x 4) + oblX2 x 4 + oblX6 x 4))
        * (-F.f 3 (x 6)) := by
    linear_combination oblX2 x 4 * hD + P
  have hα : 0 < -F.f 4 (x 1) := by linarith [F.neg 4 1 (by decide)]
  have hDpos : 0 < -F.f 3 (x 6) := by linarith [F.neg 3 6 (by decide)]
  have hD4 : 0 < omega3 x * (1 - oblX0 x 4) + oblX2 x 4 + oblX6 x 4 := by
    have e : h236 x 0 - h236 x 4 = omega3 x * (1 - oblX0 x 4) + oblX2 x 4 + oblX6 x 4 := by
      unfold h236
      rw [T.oblX0_zero', Type24.oblX2_zero, Type24.oblX6_zero]
      ring
    linarith
  have hR : 0 < (-F.f 4 (x 1) * oblX0 x 3 * (omega3 x * (1 - oblX0 x 4) + oblX2 x 4 + oblX6 x 4))
      * (-F.f 3 (x 6)) :=
    mul_pos (mul_pos (mul_pos hα ha3) hD4) hDpos
  have h1 : 0 < (oblX2 x 4 * (-F.f 3 (x 6))) * ⟪F.N 4, a2v3 x F⟫ := by
    rw [key]
    exact hR
  exact pos_of_mul_pos_right h1 (mul_pos hb4 hDpos).le

end Minimality.T24.Cell
