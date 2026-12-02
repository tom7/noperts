module

public import Minimality.Type24OB1VE8T7F

/-!
# Type24OB1VE8T7G

OB1 VE8 T7c: the triangle 0 3 5 is non-degenerate (Lemma M, s > 0, and D45 > 0), hence the three apex heights at v3 are positive (ve8_v3_heights_w). (workflow lean-tiered: haiku 2/2; sonnet r1 PROVED -> 2/2; Haiku proved ve8_cross350_ne, ve8_v3_heights).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236
open Minimality.T24.TwoCone

-- END BASE

theorem ve8_cross350_ne_bil (w4 w5 : ℝ³) (s t : ℝ) :
    cross (s • w4 + (t - 1) • w5) (-w5) = -(s • cross w4 w5) := by
  unfold cross
  ext i
  fin_cases i <;> simp <;> ring

theorem ve8_cross350_ne_triple (a b c : ℝ³) (p4 q4 r4 p5 q5 r5 : ℝ) :
    ⟪cross (p4 • a + q4 • b + r4 • c) (p5 • a + q5 • b + r5 • c), a⟫
      = (q4 * r5 - r4 * q5) * vol3 a b c := by
  simp only [cross, vol3, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

theorem ve8_cross350_ne (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) :
    cross (x 3 - x 5) (x 0 - x 5) ≠ 0 := by
  have T := type24OfFac F
  obtain ⟨s, t, hs, -, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hD := Minimality.T24.A1.D45_pos F
  have hdet : det24 x ≠ 0 := T.det_ne
  have e4 : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1)
      + oblX6 x 4 • (x 6 - x 1) := by
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, T.rep 4]
    module
  have e5 : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1)
      + oblX6 x 5 • (x 6 - x 1) := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, T.rep 5]
    module
  have hbil : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hdec]
    module
  have hx : x 0 - x 5 = -(x 5 - x 0) := by abel
  have hcross : cross (x 3 - x 5) (x 0 - x 5) = -(s • cross (x 4 - x 0) (x 5 - x 0)) := by
    rw [hbil, hx]
    exact ve8_cross350_ne_bil _ _ _ _
  intro h
  rw [hcross, neg_eq_zero, smul_eq_zero] at h
  rcases h with h | h
  · exact hs.ne' h
  · have hin : ⟪cross (x 4 - x 0) (x 5 - x 0), x 0 - x 1⟫ = 0 := by
      rw [h]; simp
    rw [e4, e5, ve8_cross350_ne_triple] at hin
    have hv : vol3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := rfl
    rw [hv] at hin
    have hq : oblX2 x 4 * oblX6 x 5 - oblX6 x 4 * oblX2 x 5 ≠ 0 := by
      intro h0
      linarith
    rcases mul_eq_zero.mp hin with h1 | h1
    · exact hq (by linarith)
    · exact hdet h1

theorem ve8_v3_heights (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) :
    0 < ⟪cellRimScalar cell0536 2 0 3 1 x • cross (x 3 - x 6) (x 0 - x 5), a2v3 x F⟫ ∧
    0 < ⟪cellRimScalar cell0536 2 0 3 1 x • cross (x 5 - x 3) (x 6 - x 0), a2v3 x F⟫ ∧
    0 < ⟪cellRimScalar cell0536 2 0 3 1 x • cross (x 5 - x 0) (x 3 - x 6), a2v3 x F⟫ :=
  ve8_v3_heights_w x F hb3 hN3 (ve8_cross350_ne x F)

end Minimality.T24.Cell
