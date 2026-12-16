import Minimality.Cell1M3Mirror

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T Minimality.Cell1E5T6 Minimality.Cell1E9EP Minimality.Cell1Lev Minimality.Cell1LevD
  Minimality.SideAWire Minimality.Cell1Mirror Minimality.T24.Sym Minimality.Cell1M3 Minimality.Cell1M3Mirror

namespace Minimality.Cell1M3b

variable {x : Fin 7 → ℝ³}

/-- Pure real identity of A560: the arch row from `F1a' >= 0` and the h12-free bracket. -/
theorem arch_of_F1ap {a b c p r o3 g00 g11 g22 h01 h02 h12 : ℝ} (hc : 0 < c) (ho : 0 < o3)
    (hp : 0 < p)
    (F : 0 ≤ (a - 1) * g00 + b * o3 * g11 + ((1 - a) * o3 - b) * h01 - c * h02 - c * o3 * h12)
    (Br : 0 < p * (1 - a) * g00 - p * b * o3 * g11 + c * o3 * (1 - r) * g22
      + p * (b - (1 - a) * o3) * h01 + p * c * (o3 + 1) * h02) :
    0 < (1 - r) * g22 - p * (h12 - h02) := by
  have key : c * o3 * ((1 - r) * g22 - p * (h12 - h02)) =
      p * ((a - 1) * g00 + b * o3 * g11 + ((1 - a) * o3 - b) * h01 - c * h02 - c * o3 * h12)
      + (p * (1 - a) * g00 - p * b * o3 * g11 + c * o3 * (1 - r) * g22
      + p * (b - (1 - a) * o3) * h01 + p * c * (o3 + 1) * h02) := by ring
  have h1 : 0 < c * o3 * ((1 - r) * g22 - p * (h12 - h02)) := by
    rw [key]; nlinarith [mul_nonneg hp.le F]
  exact pos_of_mul_pos_right h1 (mul_pos hc ho).le

/-- the bracket of A560 as a function of `x` -/
noncomputable def archBr (x : Fin 7 → ℝ³) : ℝ :=
  oblX0 x 3 * (1 - oblX0 x 4) * G00 x - oblX0 x 3 * oblX2 x 4 * omega3 x * G11 x
    + oblX6 x 4 * omega3 x * (1 - oblX6 x 3) * G22 x
    + oblX0 x 3 * (oblX2 x 4 - (1 - oblX0 x 4) * omega3 x) * h01 x
    + oblX0 x 3 * oblX6 x 4 * (omega3 x + 1) * h02 x

/-- arch row from `F1a'` and the bracket, in `x` terms. -/
theorem arch_F1ap (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (h9pa : Rows9pa x)
    (hBr : 0 < archBr x) : 0 < (1 - oblX6 x 3) * G22 x - oblX0 x 3 * (h12 x - h02 x) := by
  have T := T24.M4.type24OfFac F
  obtain ⟨ho3, -, -, -⟩ := h.1
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  obtain ⟨-, F1p, -, -⟩ := h9pa
  exact arch_of_F1ap (g00 := G00 x) (g11 := G11 x) (h01 := h01 x) hc ho3 hp F1p hBr


/-- **Corollary.**  Under the shape hypotheses, `lev16_fail` leaves only `z3` and `z5`. -/
theorem lev16_fail_M3' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hM3 : h02 x < h12 x)
    (h01n : 0 ≤ h01 x) (h02n : 0 ≤ h02 x) (hd : oblX0 x 5 ≤ 1)
    (hs : oblX0 x 5 < 1 ∨ 0 < h01 x ∨ 0 < h02 x) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4)
    (h9pa : Rows9pa x) (h9a : Rows9a x)
    (harch : oblX6 x 5 * oblX0 x 3 ≤ oblX2 x 5 * (1 - oblX6 x 3) ∨ 0 < archBr x)
    (h346 : oblX6 x 5 * (oblX0 x 4 * oblX2 x 3 - oblX2 x 4 * oblX0 x 3) ≤
      oblX2 x 5 * ((oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) -
        (oblX0 x 4 + oblX2 x 4) * (1 - oblX6 x 3)))
    (h235 : oblX0 x 3 * (1 - oblX2 x 5) - oblX0 x 5 * (1 - oblX2 x 3) ≤ 0 ∨
      oblX6 x 5 * (oblX0 x 3 * (1 - oblX2 x 5) - oblX0 x 5 * (1 - oblX2 x 3)) ≤
        oblX2 x 5 * (oblX6 x 3 * (oblX0 x 5 + oblX2 x 5 - 1) -
          oblX6 x 5 * (oblX0 x 3 + oblX2 x 3 - 1))) :
    zrow x (oblX0 x 3) (oblX2 x 3) ≤ 0 ∨ zrow x (oblX0 x 5) (oblX2 x 5) ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hz3, hz5⟩ := hcon
  have hC : T24.CbarIn x := h.1
  have hε := eps_pos F hM3
  have r5 := row5 F hC h01n h02n hd hs h9a
  have hE := eps_lt F r5
  have r2 := row2 F h01n h02n hM3
  have ar : 0 < (1 - oblX6 x 3) * G22 x - oblX0 x 3 * (h12 x - h02 x) := by
    rcases harch with hh | hh
    · exact arch F r5 hh
    · exact arch_F1ap F h h9pa hh
  have k3 := n3 F hC hε hE
  have k4 := n4 F hE hab
  have k6 := n6 F hε hE h235
  have k8 := n8 F hE h346
  rcases lev16_fail F h hM3 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> linarith


/-- **M3 closure.**  `lev16_fail_M3`'s hypotheses plus `h01 <= h12`, `a <= 1`, `0 <= z`,
the cut, two floors `KA`, `KB`, and the two strict shape inequalities give `False`. -/
theorem m3_close' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hM3 : h02 x < h12 x)
    (hM3' : h01 x ≤ h12 x)
    (h01n : 0 ≤ h01 x) (h02n : 0 ≤ h02 x) (hd : oblX0 x 5 ≤ 1) (ha : oblX0 x 4 ≤ 1)
    (hs : oblX0 x 5 < 1 ∨ 0 < h01 x ∨ 0 < h02 x) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4)
    (h9pa : Rows9pa x) (h9a : Rows9a x)
    (harch : oblX6 x 5 * oblX0 x 3 ≤ oblX2 x 5 * (1 - oblX6 x 3) ∨ 0 < archBr x)
    (h346 : oblX6 x 5 * (oblX0 x 4 * oblX2 x 3 - oblX2 x 4 * oblX0 x 3) ≤
      oblX2 x 5 * ((oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) -
        (oblX0 x 4 + oblX2 x 4) * (1 - oblX6 x 3)))
    (h235 : oblX0 x 3 * (1 - oblX2 x 5) - oblX0 x 5 * (1 - oblX2 x 3) ≤ 0 ∨
      oblX6 x 5 * (oblX0 x 3 * (1 - oblX2 x 5) - oblX0 x 5 * (1 - oblX2 x 3)) ≤
        oblX2 x 5 * (oblX6 x 3 * (oblX0 x 5 + oblX2 x 5 - 1) -
          oblX6 x 5 * (oblX0 x 3 + oblX2 x 3 - 1)))
    {z KA KB : ℝ} (hz : 0 ≤ z) (hcut : 0 ≤ cutRow x z)
    (hKA : 0 < KA) (hKA1 : KA ≤ oblX6 x 4 * omega3 x)
    (hKA2 : KA ≤ oblX2 x 4 * (omega3 x * omega4 x + 1))
    (hKB : 0 < KB) (hKB1 : KB ≤ oblX2 x 5 * omega3 x)
    (hKB2 : KB ≤ oblX6 x 5 * (omega3 x * omega5 x + 1))
    (s3 : (oblX2 x 3 + oblX0 x 3 / 4 ) * ((oblX2 x 4 * omega3 x / KA) * (oblX6 x 5 * omega3 x / KB)) <
      (1 - oblX6 x 3) + oblX0 x 3 * z)
    (s5 : (oblX2 x 5 + oblX0 x 5 / 4) * ((oblX2 x 4 * omega3 x / KA) * (oblX6 x 5 * omega3 x / KB)) <
      oblX2 x 5 - oblX0 x 5 * (omega3 x - z)) : False := by
  have T := T24.M4.type24OfFac F
  have hC : T24.CbarIn x := h.1
  obtain ⟨ho3, ho4, ho5, -⟩ := hC
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hd0 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have he : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hg00 := G00_pos F
  have hg11 := G11_pos' F
  have hg22 := G22_pos F
  have ho3r : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have ho4r : oblX2 x 4 * omega4 x = oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4; field_simp
  have ho5r : oblX6 x 5 * omega5 x = oblX0 x 5 + oblX2 x 5 - 1 := by
    unfold omega5; field_simp
  obtain ⟨-, F1p, -, -⟩ := id h9pa
  obtain ⟨-, F1b, -, -⟩ := id h9a
  have S1 := step1 (g00 := G00 x) (gA := G11 x) (hA := h01 x) (hB := h02 x) (h12 := h12 x)
    hc hg00.le ha h01n h02n hM3' ho4r hKA1 hKA2 (by linarith [F1p])
  have S2 := step1 (g00 := G00 x) (gA := G22 x) (hA := h02 x) (hB := h01 x) (h12 := h12 x)
    (a := oblX0 x 5) (b := oblX6 x 5) (c := oblX2 x 5) (o4 := omega5 x)
    he hg00.le hd h02n h01n hM3.le ho5r hKB1 hKB2 (by linarith [F1b])
  have rA0 : 0 ≤ oblX2 x 4 * omega3 x / KA := by positivity
  have rB0 : 0 ≤ oblX6 x 5 * omega3 x / KB := by positivity
  have R1 : h12 x ≤ (oblX2 x 4 * omega3 x / KA) * G11 x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hKA]; linarith [S1]
  have R2 : h12 x ≤ (oblX6 x 5 * omega3 x / KB) * G22 x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hKB]; linarith [S2]
  have cut := cut_M3 hz hM3.le hcut
  have A3 : oblX2 x 3 - oblX0 x 3 * (omega3 x - z) = (1 - oblX6 x 3) + oblX0 x 3 * z := by
    linear_combination (-1) * ho3r
  have R0 : 0 ≤ (oblX2 x 4 * omega3 x / KA) * (oblX6 x 5 * omega3 x / KB) := mul_nonneg rA0 rB0
  have c3 : 0 ≤ (oblX2 x 3 + oblX0 x 3 / 4) * ((oblX2 x 4 * omega3 x / KA) * (oblX6 x 5 * omega3 x / KB)) :=
    mul_nonneg (by positivity) R0
  have c5 : 0 ≤ (oblX2 x 5 + oblX0 x 5 / 4) * ((oblX2 x 4 * omega3 x / KA) * (oblX6 x 5 * omega3 x / KB)) :=
    mul_nonneg (by positivity) R0
  have B3 := step3 (X := oblX0 x 3) (Y := oblX2 x 3) hg11 hg22 h01n h02n hM3 hp.le hq.le
    (by rw [A3]; linarith) rA0 R1 R2 cut
  have B5 := step3 (X := oblX0 x 5) (Y := oblX2 x 5) hg11 hg22 h01n h02n hM3 hd0.le he.le
    (by linarith) rA0 R1 R2 cut
  rw [A3] at B3
  have P3 : 0 < zrow x (oblX0 x 3) (oblX2 x 3) := by
    unfold zrow
    have := mul_pos hg11 hg22
    linarith [mul_pos this (sub_pos.2 s3)]
  have P5 : 0 < zrow x (oblX0 x 5) (oblX2 x 5) := by
    unfold zrow
    have := mul_pos hg11 hg22
    linarith [mul_pos this (sub_pos.2 s5)]
  rcases lev16_fail_M3' F h hM3 h01n h02n hd hs hab h9pa h9a harch h346 h235 with h1 | h1 <;> linarith


/-- mirrored bracket (`archBr (x ∘ pi24)` in `x`'s accessors) -/
noncomputable def archBrM (x : Fin 7 → ℝ³) : ℝ :=
  oblX0 x 3 * (1 - oblX0 x 5) * G00 x - oblX0 x 3 * oblX6 x 5 * omega3 x * G22 x
    + oblX2 x 5 * omega3 x * (1 - oblX2 x 3) * G11 x
    + oblX0 x 3 * (oblX6 x 5 - (1 - oblX0 x 5) * omega3 x) * h02 x
    + oblX0 x 3 * oblX2 x 5 * (omega3 x + 1) * h01 x

theorem archBr_pi24 (x : Fin 7 → ℝ³) : archBr (x ∘ pi24) = archBrM x := by
  simp only [archBr, archBrM, oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_3, pi24_4,
    G00_pi24, G11_pi24, G22_pi24, h01_pi24, h02_pi24, omega3_comp_pi24]

/-- **M3 closure, mirror (side B, level edge 1-2).**  Swaps `a<->d, b<->f, c<->e, q<->r,
`G11<->G22, h01<->h02`, `omega4<->omega5`. -/
theorem m3_close_M' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hM3 : h01 x < h12 x)
    (hM3' : h02 x ≤ h12 x)
    (h01n : 0 ≤ h01 x) (h02n : 0 ≤ h02 x) (hd : oblX0 x 4 ≤ 1) (ha : oblX0 x 5 ≤ 1)
    (hs : oblX0 x 4 < 1 ∨ 0 < h02 x ∨ 0 < h01 x) (hab : 1 ≤ oblX0 x 5 + oblX6 x 5)
    (h9pa : Rows9pa x) (h9a : Rows9a x)
    (harch : oblX2 x 4 * oblX0 x 3 ≤ oblX6 x 4 * (1 - oblX2 x 3) ∨ 0 < archBrM x)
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
  have := Minimality.Cell1M3b.m3_close' (x := x ∘ pi24) (sym24 F) (holeLeaf_pi24 h)
    (by simpa only [h12_pi24, h02_pi24] using hM3)
    (by simpa only [h12_pi24, h01_pi24] using hM3')
    (by simpa only [h01_pi24] using h02n) (by simpa only [h02_pi24] using h01n)
    (by simpa only [oblX0_comp_pi24, pi24_5] using hd) (by simpa only [oblX0_comp_pi24, pi24_4] using ha)
    (by simpa only [oblX0_comp_pi24, pi24_5, h01_pi24, h02_pi24] using hs)
    (by simpa only [oblX0_comp_pi24, oblX2_comp_pi24, pi24_4, pi24_5] using hab)
    (rows9pa_pi24 h9a) (rows9a_pi24 h9pa)
    (by rcases harch with hh | hh
        · left; simpa only [oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_3, pi24_4, pi24_5] using hh
        · right; rw [archBr_pi24]; exact hh)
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


end Minimality.Cell1M3b
