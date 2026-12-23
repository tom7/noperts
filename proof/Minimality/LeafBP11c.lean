module

public import Minimality.LeafBUV
public import Minimality.LeafBP7
public import Minimality.LeafBB2
public import Minimality.LeafBP4c
public import Minimality.EdgeOrbitMirror
public import Minimality.A103e

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
  Minimality.C2E36 Minimality.A66

variable {x : Fin 7 → ℝ³}

/-- Part 11c (A139 sec. 1): `U > 0`, `Dg4 > 0`, `Ng2 > P` contradicts `¬OrientA`. -/
theorem part11c_proof : Part11c_Open := by
  intro x F s t h hU hD4 hNP
  obtain ⟨hL, -, -, -, hVq⟩ := h
  have hCR := hL.cr
  have hq := hL.q1
  have hr := hL.r1
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3', hwi, hrow1, hj, hi', -⟩ := A81.ingredients F hCR hq hr
  have hY : 0 < Gm x 2 2 := (A590.gram_facts F hCR.1).2.2.1
  have hgY := A103e.det02_103f F
  have Tt := M4.type24OfFac F
  have hd : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
  have he : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hb : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have hYj : 0 < Gm x 2 2 + -Gm x 0 2 := by linarith only [hi', i0]
  have hgj : 0 < Gm x 0 0 + -Gm x 0 2 := by linarith only [g00, j0]
  -- the cap
  have hcap := cap5v hCR hq
  have hL0 : 0 ≤ oblX2 x 5 * ((Gm x 2 2 - Gm x 0 2) * (-Gm x 0 1) + (Gm x 0 0 - Gm x 0 2) * (-Gm x 1 2)) :=
    mul_nonneg he.le (add_nonneg (mul_nonneg (by linarith only [hi', i0]) i0) (mul_nonneg (by linarith only [g00, j0]) k0))
  have hdet : 0 < Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2 := hgY
  have hfb : 0 ≤ oblX6 x 5 - (1 - oblX0 x 5) := by
    by_contra hn; push Not at hn
    linarith only [mul_pos (neg_pos.2 hn) hdet, hL0, hcap]
  obtain ⟨hDk, -⟩ := B2.cap_pair (g := Gm x 0 0) (Y := Gm x 2 2) (i := -Gm x 0 1) (j := -Gm x 0 2)
    (k := -Gm x 1 2) (e := oblX2 x 5) (f := oblX6 x 5) (β := 1 - oblX0 x 5) g00 hY (by linarith only [hgY])
    i0 j0 k0 he (by linarith only [hcap])
  -- frame expressions
  obtain ⟨c00, c01, c02, c11, c12, c22⟩ := A81.gm_in x
  have hn5 : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, coord_eq F 5]; module
  have hB1 : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have hC1 : x 6 - x 1 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) := by module
  have zD : ⟪x 6 - x 1, x 5 - x 0⟫ = oblX6 x 5 * Gm x 2 2 + (1 - oblX0 x 5) * (-Gm x 0 2) -
      oblX2 x 5 * (-Gm x 1 2) := by
    rw [hn5]; nth_rewrite 1 [hC1]
    rw [inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]; ring
  -- facet 3 slopes
  have hκ : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith only [F.neg 3 1 (by decide)]
  have hAB : 0 < ⟪F.N 3, x 0 - x 1⟫ - ⟪F.N 3, x 2 - x 1⟫ := by
    rw [F.inner_sub, F.inner_sub, F.zero 3 0 (by decide)]; linarith only [F.neg 3 2 (by decide)]
  have hUA : Uq F * ⟪F.N 3, x 0 - x 1⟫ = ⟪F.N 3, x 2 - x 1⟫ := div_mul_cancel₀ _ hκ.ne'
  have hVA : Vq F * ⟪F.N 3, x 0 - x 1⟫ = ⟪F.N 3, x 6 - x 1⟫ := div_mul_cancel₀ _ hκ.ne'
  have hU1 : Uq F < 1 := by
    by_contra hn; push Not at hn
    linarith only [mul_nonneg (sub_nonneg.2 hn) hκ.le, hAB, hUA]
  have E4 := P4c.n3_frame_eqs F 4 (by decide)
  have E5 := P4c.n3_frame_eqs F 5 (by decide)
  have e4 : oblX0 x 4 + oblX2 x 4 * Uq F + oblX6 x 4 * Vq F = 1 := by
    apply mul_right_cancel₀ hκ.ne'; linear_combination E4 + oblX2 x 4 * hUA + oblX6 x 4 * hVA
  have e5 : oblX0 x 5 + oblX2 x 5 * Uq F + oblX6 x 5 * Vq F = 1 := by
    apply mul_right_cancel₀ hκ.ne'; linear_combination E5 + oblX2 x 5 * hUA + oblX6 x 5 * hVA
  have hβ : 0 < 1 - oblX0 x 5 := by
    linarith only [mul_pos hU he, mul_nonneg hVq hf.le, e5]
  have hα : 0 < 1 - oblX0 x 4 := by
    linarith only [mul_pos hU hb, mul_nonneg hVq hc.le, e4]
  have hW : (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4 =
      -(Uq F * (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5)) := by
    linear_combination (-oblX6 x 5) * e4 + oblX6 x 4 * e5
  have DW := P4c.DW_pos F
  have hΔ : 0 < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5 := by
    by_contra hn; push Not at hn
    linarith only [mul_nonneg (sub_nonneg.2 hU1.le) (neg_nonneg.2 hn), hW, DW]
  have hVV : 0 < EdgeOrbit.VV x := by
    unfold EdgeOrbit.VV
    linarith only [mul_pos hU hΔ, hW]
  -- depth rows
  have zD : ⟪x 6 - x 1, x 5 - x 0⟫ = oblX6 x 5 * Gm x 2 2 + (1 - oblX0 x 5) * (-Gm x 0 2) -
      oblX2 x 5 * (-Gm x 1 2) := by
    rw [hn5]; nth_rewrite 1 [hC1]
    rw [inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]; ring
  have hDpos : 0 < ⟪x 6 - x 1, x 5 - x 0⟫ := by
    rw [zD]
    linarith only [mul_pos hβ hYj, hDk]
  have hν := A46b.nu_pos F hCR hq hr hL.res (HB.hB_of_core hCR hq hr).2
  have hsplit : x 2 - x 1 = (x 6 - x 1) + (x 2 - x 6) := by abel
  have hE : 0 < ⟪x 2 - x 1, x 5 - x 0⟫ := by
    rw [hsplit, inner_add_left, ← real_inner_comm (x 2 - x 6) (x 5 - x 0)]; linarith only [hDpos, hν]
  have r1 : ⟪x 1, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫ := by
    have := inner_sub_left (𝕜 := ℝ) (x 2) (x 1) (x 5 - x 0); linarith only [hE, this]
  have r2 : ⟪x 1, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫ := by
    have := inner_sub_left (𝕜 := ℝ) (x 6) (x 1) (x 5 - x 0); linarith only [hDpos, this]
  have r3 : ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫ := by
    have := inner_sub_left (𝕜 := ℝ) (x 4) (x 6) (x 5 - x 0); unfold Dg4 at hD4; linarith only [hD4, this]
  have r4 : ⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ := by
    have h1 := inner_sub_left (𝕜 := ℝ) (x 5) (x 0) (x 5 - x 0)
    have h2 := inner_sub_left (𝕜 := ℝ) (x 4) (x 0) (x 5 - x 0)
    unfold Ng2 Pg at hNP; linarith only [h1, h2, hNP]
  exact hL.oA ⟨hL.s1, by linarith only [hβ], hVV, by linarith only [hVV, hfb], r1, r2, r3, Or.inl r4⟩

end Minimality.LeafB
