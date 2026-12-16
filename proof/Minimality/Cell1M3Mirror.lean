import Minimality.Cell1M3
import Minimality.Cell1Mirror

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T Minimality.Cell1E5T6 Minimality.Cell1E9EP Minimality.Cell1Lev Minimality.Cell1LevD
  Minimality.SideAWire Minimality.Cell1Mirror Minimality.T24.Sym

namespace Minimality.Cell1M3Mirror

variable {x : Fin 7 → ℝ³}

/-- mirrored cut row (`cutRow (x ∘ pi24) z`) in `x`'s accessors -/
noncomputable def cutRowM (x : Fin 7 → ℝ³) (z : ℝ) : ℝ :=
  -G00 x + (omega3 x - z) * G22 x + (omega3 x - 1 - z) * h02 x + z * h01 x - z * h12 x

theorem cutRow_pi24 (x : Fin 7 → ℝ³) (z : ℝ) : cutRow (x ∘ pi24) z = cutRowM x z := by
  simp only [cutRow, cutRowM, G00_pi24, G11_pi24, h01_pi24, h02_pi24, h12_pi24, omega3_comp_pi24]

theorem rows9pa_pi24 (h : Rows9a x) : Rows9pa (x ∘ pi24) := by
  obtain ⟨r1, r2, r3, r4⟩ := h
  simp only [Rows9pa, oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_4, pi24_5,
    G00_pi24, G11_pi24, h01_pi24, h02_pi24, h12_pi24, omega3_comp_pi24]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem rows9a_pi24 (h : Rows9pa x) : Rows9a (x ∘ pi24) := by
  obtain ⟨r1, r2, r3, r4⟩ := h
  simp only [Rows9a, oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_4, pi24_5,
    G00_pi24, G22_pi24, h01_pi24, h02_pi24, h12_pi24, omega3_comp_pi24]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **M3 closure, mirror (side B, level edge 1-2).**  Swaps `a<->d, b<->f, c<->e, q<->r,
`G11<->G22, h01<->h02`, `omega4<->omega5`. -/
theorem m3_close_M (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hM3 : h01 x < h12 x)
    (hM3' : h02 x ≤ h12 x)
    (h01n : 0 ≤ h01 x) (h02n : 0 ≤ h02 x) (hd : oblX0 x 4 ≤ 1) (ha : oblX0 x 5 ≤ 1)
    (hs : oblX0 x 4 < 1 ∨ 0 < h02 x ∨ 0 < h01 x) (hab : 1 ≤ oblX0 x 5 + oblX6 x 5)
    (h9pa : Rows9pa x) (h9a : Rows9a x)
    (harch : oblX2 x 4 * oblX0 x 3 ≤ oblX6 x 4 * (1 - oblX2 x 3))
    (h346 : oblX2 x 4 * (oblX0 x 5 * oblX6 x 3 - oblX6 x 5 * oblX0 x 3) ≤
      oblX6 x 4 * ((oblX0 x 3 + oblX6 x 3) * (1 - oblX2 x 5) -
        (oblX0 x 5 + oblX6 x 5) * (1 - oblX2 x 3)))
    (h235 : oblX0 x 3 * (1 - oblX6 x 4) - oblX0 x 4 * (1 - oblX6 x 3) ≤ 0 ∨
      oblX2 x 4 * (oblX0 x 3 * (1 - oblX6 x 4) - oblX0 x 4 * (1 - oblX6 x 3)) ≤
        oblX6 x 4 * (oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1) -
          oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1)))
    {z KA KB : ℝ} (hz : 0 ≤ z) (hcut : 0 ≤ cutRowM x z)
    (hKA : 0 < KA) (hKA1 : KA ≤ oblX2 x 5 * omega3 x)
    (hKA2 : KA ≤ oblX6 x 5 * (omega3 x * omega5 x + 1))
    (hKB : 0 < KB) (hKB1 : KB ≤ oblX6 x 4 * omega3 x)
    (hKB2 : KB ≤ oblX2 x 4 * (omega3 x * omega4 x + 1))
    (s3 : (oblX6 x 3 + oblX0 x 3 / 4) * ((oblX6 x 5 * omega3 x / KA) * (oblX2 x 4 * omega3 x / KB)) <
      (1 - oblX2 x 3) + oblX0 x 3 * z)
    (s5 : (oblX6 x 4 + oblX0 x 4 / 4) * ((oblX6 x 5 * omega3 x / KA) * (oblX2 x 4 * omega3 x / KB)) <
      oblX6 x 4 - oblX0 x 4 * (omega3 x - z)) : False := by
  have := Minimality.Cell1M3.m3_close (x := x ∘ pi24) (sym24 F) (holeLeaf_pi24 h)
    (by simpa only [h12_pi24, h02_pi24] using hM3)
    (by simpa only [h12_pi24, h01_pi24] using hM3')
    (by simpa only [h01_pi24] using h02n) (by simpa only [h02_pi24] using h01n)
    (by simpa only [oblX0_comp_pi24, pi24_5] using hd) (by simpa only [oblX0_comp_pi24, pi24_4] using ha)
    (by simpa only [oblX0_comp_pi24, pi24_5, h01_pi24, h02_pi24] using hs)
    (by simpa only [oblX0_comp_pi24, oblX2_comp_pi24, pi24_4, pi24_5] using hab)
    (rows9pa_pi24 h9a) (rows9a_pi24 h9pa)
    (by simpa only [oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_3, pi24_4, pi24_5] using harch)
    (by simpa only [oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_3, pi24_4, pi24_5] using h346)
    (by simpa only [oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_3, pi24_4, pi24_5] using h235)
    (z := z) (KA := KA) (KB := KB) hz (by rw [cutRow_pi24]; exact hcut)
    hKA (by simpa only [oblX2_comp_pi24, oblX6_comp_pi24, omega3_comp_pi24, pi24_4, pi24_5] using hKA1)
    (by simpa only [oblX2_comp_pi24, oblX6_comp_pi24, omega3_comp_pi24, omega4_comp_pi24, pi24_4, pi24_5] using hKA2)
    hKB (by simpa only [oblX2_comp_pi24, oblX6_comp_pi24, omega3_comp_pi24, pi24_4, pi24_5] using hKB1)
    (by simpa only [oblX2_comp_pi24, oblX6_comp_pi24, omega3_comp_pi24, omega5_comp_pi24, pi24_4, pi24_5] using hKB2)
    (by simpa only [oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, omega3_comp_pi24, pi24_3, pi24_4, pi24_5] using s3)
    (by simpa only [oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, omega3_comp_pi24, pi24_3, pi24_4, pi24_5] using s5)
  exact this

end Minimality.Cell1M3Mirror
