module

public import Minimality.FootView126
public import Minimality.G10Core1
public import Minimality.TriView146

/-!
# C1Pinch: branch #8 of `LC126Fail` pinches `mu126` (Carbon A577 Pillar 1)

Hypotheses are satisfiable: AltQuad126 (h 6) (h 4) (h 0) (h 5) with OB1 and a, d <= 1 holds at 8,820 exact
walker points of the Cell-1 census of 2026-12-16 (branch #8 of `LC126Fail` held at 11,109 of 11,115 Cell-1 M1
points; the pinch was checked there exactly).  No Lean instance.
-/

@[expose] public section

namespace Minimality.C1Pinch

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.TailCerts Minimality.TailK2Close
open Minimality.FootView126 Minimality.CoverOB1

private theorem yfpos (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) :
    0 < Yf x 4 1 + Yf x 4 2 ∧ 0 < Yf x 5 1 + Yf x 5 2 := by
  have hE := frameE_det_ne_of_fac F
  have T := Minimality.T24.M4.type24OfFac F
  have e41 : Yf x 4 1 = oblX2 x 4 := by simp [Yf, frameY_eq_obl hE 4]
  have e42 : Yf x 4 2 = oblX6 x 4 := by simp [Yf, frameY_eq_obl hE 4]
  have e51 : Yf x 5 1 = oblX2 x 5 := by simp [Yf, frameY_eq_obl hE 5]
  have e52 : Yf x 5 2 = oblX6 x 5 := by simp [Yf, frameY_eq_obl hE 5]
  have := T.X2_pos (v := 4) (by decide)
  have := T.X6_pos (v := 4) (by decide)
  have := T.X2_pos (v := 5) (by decide)
  have := T.X6_pos (v := 5) (by decide)
  constructor <;> linarith

theorem alt8_up {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (hAlt : AltQuad126 (h126 x 6) (h126 x 4) (h126 x 0) (h126 x 5))
    (hle : Yf x 4 0 ≤ 1 ∨ Yf x 5 0 ≤ 1) :
    1 < h126 x 4 ∧ 1 < h126 x 5 := by
  obtain ⟨hA, hB, hM, hmu⟩ := v126_pos_of_ob1 F hO
  have h02 := h126_260 F hM.ne'
  have e4 := h126_eq F hM.ne' 4
  have e5 := h126_eq F hM.ne' 5
  obtain ⟨p4, p5⟩ := yfpos x F
  rw [h02.2.1, h02.2.2] at hAlt
  rcases hAlt with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact ⟨h1, h4⟩
  · exfalso
    rcases hle with h | h
    · nlinarith [mul_nonneg hmu (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg hmu (sub_nonneg.2 h)]

theorem pinch8 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (hAlt : AltQuad126 (h126 x 6) (h126 x 4) (h126 x 0) (h126 x 5))
    (hle : Yf x 4 0 ≤ 1 ∨ Yf x 5 0 ≤ 1) :
    mu126 x * Yf x 4 0 < Yf x 4 1 + Yf x 4 2 - 1 ∧
      mu126 x * Yf x 5 0 < Yf x 5 1 + Yf x 5 2 - 1 := by
  obtain ⟨hA, hB, hM, hmu⟩ := v126_pos_of_ob1 F hO
  obtain ⟨u4, u5⟩ := alt8_up F hO hAlt hle
  rw [h126_eq F hM.ne'] at u4 u5
  constructor <;> linarith

/-- `mu126 * G11 ≥ -G01` and `mu126 * G22 ≥ -G02` under OB1. -/
theorem mu_lower {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    0 < Gm x 1 1 ∧ 0 < Gm x 2 2 ∧ -Gm x 0 1 ≤ mu126 x * Gm x 1 1 ∧
      -Gm x 0 2 ≤ mu126 x * Gm x 2 2 := by
  obtain ⟨hA, hB, hM, hmu⟩ := v126_pos_of_ob1 F hO
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h21 : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h61 : x 6 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hg11 : 0 < Gm x 1 1 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr h21
  have hg22 : 0 < Gm x 2 2 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr h61
  have hg01 : Gm x 0 1 ≤ 0 := by simpa [Gm, frameGram] using hO.1
  have hg02 : Gm x 0 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.1
  have hg12 : Gm x 1 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.2
  have hmu' : mu126 x * M00_126 x = A126 x * (-Gm x 0 1) + B126 x * (-Gm x 0 2) := by
    unfold mu126; field_simp
  refine ⟨hg11, hg22, ?_, ?_⟩
  · have key : -Gm x 0 1 * M00_126 x ≤ mu126 x * Gm x 1 1 * M00_126 x := by
      have : mu126 x * Gm x 1 1 * M00_126 x =
          (A126 x * (-Gm x 0 1) + B126 x * (-Gm x 0 2)) * Gm x 1 1 := by
        rw [mul_assoc, mul_comm (Gm x 1 1), ← mul_assoc, hmu']
      rw [this]
      unfold A126 B126 M00_126 at *
      nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 hg12) hB.le) (neg_nonneg.2 hg01),
        mul_nonneg (mul_nonneg hB.le (neg_nonneg.2 hg02)) hg11.le]
    exact le_of_mul_le_mul_right key hM
  · have key : -Gm x 0 2 * M00_126 x ≤ mu126 x * Gm x 2 2 * M00_126 x := by
      have : mu126 x * Gm x 2 2 * M00_126 x =
          (A126 x * (-Gm x 0 1) + B126 x * (-Gm x 0 2)) * Gm x 2 2 := by
        rw [mul_assoc, mul_comm (Gm x 2 2), ← mul_assoc, hmu']
      rw [this]
      unfold A126 B126 M00_126 at *
      nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 hg12) hA.le) (neg_nonneg.2 hg02),
        mul_nonneg (mul_nonneg hA.le (neg_nonneg.2 hg01)) hg22.le]
    exact le_of_mul_le_mul_right key hM

theorem lin8 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (hAlt : AltQuad126 (h126 x 6) (h126 x 4) (h126 x 0) (h126 x 5))
    (hle : Yf x 4 0 ≤ 1 ∨ Yf x 5 0 ≤ 1) :
    ((-Gm x 0 1) * Yf x 4 0 < (Yf x 4 1 + Yf x 4 2 - 1) * Gm x 1 1 ∧
      (-Gm x 0 1) * Yf x 5 0 < (Yf x 5 1 + Yf x 5 2 - 1) * Gm x 1 1) ∧
    ((-Gm x 0 2) * Yf x 4 0 < (Yf x 4 1 + Yf x 4 2 - 1) * Gm x 2 2 ∧
      (-Gm x 0 2) * Yf x 5 0 < (Yf x 5 1 + Yf x 5 2 - 1) * Gm x 2 2) := by
  obtain ⟨p4, p5⟩ := pinch8 F hO hAlt hle
  obtain ⟨g11, g22, l1, l2⟩ := mu_lower F hO
  have a4 : 0 ≤ Yf x 4 0 := (Minimality.TriView146.yf4_pos F).1.le
  have a5 : 0 ≤ Yf x 5 0 := by
    have := Minimality.T24.M4.type24OfFac F
    have hE := frameE_det_ne_of_fac F
    have e : Yf x 5 0 = oblX0 x 5 := by simp [Yf, frameY_eq_obl hE 5]
    rw [e]; exact (this.X0_pos (v := 5) (by decide)).le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · nlinarith [mul_le_mul_of_nonneg_right l1 a4, mul_lt_mul_of_pos_right p4 g11]
  · nlinarith [mul_le_mul_of_nonneg_right l1 a5, mul_lt_mul_of_pos_right p5 g11]
  · nlinarith [mul_le_mul_of_nonneg_right l2 a4, mul_lt_mul_of_pos_right p4 g22]
  · nlinarith [mul_le_mul_of_nonneg_right l2 a5, mul_lt_mul_of_pos_right p5 g22]

end Minimality.C1Pinch
