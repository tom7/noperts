import Minimality.Cell1E9EP4

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T Minimality.Cell1E9EP Minimality.Cell1E9EP2 Minimality.Cell1E9EP3 Minimality.Cell1Dual
  Minimality.Cell1E9EP4

namespace Minimality.Cell1DualM1

variable {x : Fin 7 → ℝ³}

/-! `Cell1Dual.dual_*` with `hM3 : h02 < h12` dropped: `Dd x > 0` already gives the second disjunct
of `e9pep_fail5_M1` (`h02 - h12 < G11 + h01` is `0 < Dd`). -/

theorem dual_gen' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) (hq : oblX2 x 3 < 1) (hr3 : oblX6 x 3 < 1)
    (hc : oblX6 x 4 ≤ 1)
    (hF025 : 0 < (omega5 x + 1) * F1a x - (1 + omega3 x) * Dd x)
    (hF046 : 0 < (omega3 x * omega4 x - 1) * Dd x - (omega4 x + 1) * F1a x)
    {a0 a1 a2 b01 b02 b12 : ℝ} (ha2 : 0 < a2)
    (hL : 0 ≤ Lg a0 a1 a2 b01 b02 b12 (G00 x) (G11 x) (G22 x) (h01 x) (h02 x) (h12 x))
    (hR : 0 < Rg a0 a1 a2 b01 b02 b12 (omega3 x) (Zs x) (G00 x) (h01 x) (h02 x) (h12 x))
    (hs4 : 0 < (oblX0 x 4 + oblX2 x 4 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 4 * ⟪x 6 - x 1, Wb x⟫)
    (hs5 : 0 < (oblX0 x 5 + oblX2 x 5 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 5 * ⟪x 6 - x 1, Wb x⟫)
    (h25 : |crB x 6 4 5| < |crB x 6 4 2|) : False := by
  have T := T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have r1 : 0 < crow x 6 4 0 := by rw [crow046_fac x hb]; exact mul_pos hb hF046
  have r2 : crow x 0 2 5 < 0 := by
    rw [crow025_fac x hf]; nlinarith [mul_pos hf hF025]
  obtain ⟨hz0, hz1⟩ := zs_lt F h hD h9pa r1
  have hF := F1a_pos_of_T5 F h hD r2
  have hZpos : 0 < Zs x := div_pos hF hD
  have hz2 : ⟪x 2 - x 1, Wb x⟫ = ⟪x 0 - x 1, Wb x⟫ := by
    have := (z20 hD).1
    rw [Wt_zero, inner_sub_left] at this
    rw [inner_sub_left, inner_sub_left]; linarith
  have h06 : 0 < Z06g (omega3 x) (Zs x) (G00 x) (G11 x) (G22 x) (h01 x) (h02 x) (h12 x) :=
    master_cor hL ha2 hZpos hz1 hR (z20_zero hD)
  have hu06 : x 0 - x 6 = (1:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (-1:ℝ) • (x 6 - x 1) := by module
  rw [← z06_G hu06, inner_sub_left] at h06
  rcases e9pep_fail5_M1 F h hD h9pa (Or.inr (by unfold Dd at hD; linarith)) hq hr3 hc r1 r2 with k | k | k | k
  · have := step4 F (Wb x) 4 hz2; linarith
  · have := step4 F (Wb x) 5 hz2; linarith
  · linarith
  · linarith

/-- **dual_52'**: view-C failure row `E2'_52 >= 0`, i.e. `<x5 - x2, x4 - x0> <= 0`, with `A559`'s
`alpha`s. -/
theorem dual_52' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) (hq : oblX2 x 3 < 1) (hr3 : oblX6 x 3 < 1)
    (hc : oblX6 x 4 ≤ 1)
    (hF025 : 0 < (omega5 x + 1) * F1a x - (1 + omega3 x) * Dd x)
    (hF046 : 0 < (omega3 x * omega4 x - 1) * Dd x - (omega4 x + 1) * F1a x)
    (hE : ⟪x 5 - x 2, x 4 - x 0⟫ ≤ 0)
    (hR : 0 < Rg (oblX0 x 5 * (1 - oblX0 x 4)) ((1 - oblX2 x 5) * oblX2 x 4) (oblX6 x 4 * oblX6 x 5)
      ((1 - oblX2 x 5) * (1 - oblX0 x 4) + oblX0 x 5 * oblX2 x 4)
      (oblX0 x 5 * oblX6 x 4 - oblX6 x 5 * (1 - oblX0 x 4))
      (oblX2 x 4 * oblX6 x 5 - (1 - oblX2 x 5) * oblX6 x 4)
      (omega3 x) (Zs x) (G00 x) (h01 x) (h02 x) (h12 x))
    (hs4 : 0 < (oblX0 x 4 + oblX2 x 4 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 4 * ⟪x 6 - x 1, Wb x⟫)
    (hs5 : 0 < (oblX0 x 5 + oblX2 x 5 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 5 * ⟪x 6 - x 1, Wb x⟫)
    (h25 : |crB x 6 4 5| < |crB x 6 4 2|) : False := by
  have T := T24.M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hv : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; module
  have hu : x 2 - x 5 = (-oblX0 x 5) • (x 0 - x 1) + (1 - oblX2 x 5) • (x 2 - x 1) + (-oblX6 x 5) • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have e := axle_L hu hv
  have hL : 0 ≤ Lg (oblX0 x 5 * (1 - oblX0 x 4)) ((1 - oblX2 x 5) * oblX2 x 4) (oblX6 x 4 * oblX6 x 5)
      ((1 - oblX2 x 5) * (1 - oblX0 x 4) + oblX0 x 5 * oblX2 x 4)
      (oblX0 x 5 * oblX6 x 4 - oblX6 x 5 * (1 - oblX0 x 4))
      (oblX2 x 4 * oblX6 x 5 - (1 - oblX2 x 5) * oblX6 x 4)
      (G00 x) (G11 x) (G22 x) (h01 x) (h02 x) (h12 x) := by
    have e' : ⟪x 2 - x 5, x 4 - x 0⟫ = -⟪x 5 - x 2, x 4 - x 0⟫ := by
      rw [← neg_sub, inner_neg_left]
    have : Lg (oblX0 x 5 * (1 - oblX0 x 4)) ((1 - oblX2 x 5) * oblX2 x 4) (oblX6 x 4 * oblX6 x 5)
      ((1 - oblX2 x 5) * (1 - oblX0 x 4) + oblX0 x 5 * oblX2 x 4)
      (oblX0 x 5 * oblX6 x 4 - oblX6 x 5 * (1 - oblX0 x 4))
      (oblX2 x 4 * oblX6 x 5 - (1 - oblX2 x 5) * oblX6 x 4)
      (G00 x) (G11 x) (G22 x) (h01 x) (h02 x) (h12 x) = ⟪x 2 - x 5, x 4 - x 0⟫ := by
      rw [e]; unfold Lg; ring
    rw [this, e']; linarith
  exact dual_gen' F h hD h9pa hq hr3 hc hF025 hF046 (mul_pos hc4 hf) hL hR hs4 hs5 h25

/-- common shape of the three instantiations: `L = <x i - x j, x4 - x0>` with explicit coordinates. -/
theorem dual_inst' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) (hq : oblX2 x 3 < 1) (hr3 : oblX6 x 3 < 1)
    (hc : oblX6 x 4 ≤ 1)
    (hF025 : 0 < (omega5 x + 1) * F1a x - (1 + omega3 x) * Dd x)
    (hF046 : 0 < (omega3 x * omega4 x - 1) * Dd x - (omega4 x + 1) * F1a x)
    {i j : Fin 7} {u0 u1 u2 a0 a1 a2 b01 b02 b12 : ℝ}
    (hu : x i - x j = u0 • (x 0 - x 1) + u1 • (x 2 - x 1) + u2 • (x 6 - x 1))
    (ha0 : a0 = u0 * (oblX0 x 4 - 1)) (ha1 : a1 = u1 * oblX2 x 4) (ha2' : a2 = -(u2 * oblX6 x 4))
    (hb01 : b01 = -(u0 * oblX2 x 4 + u1 * (oblX0 x 4 - 1)))
    (hb02 : b02 = -(u0 * oblX6 x 4 + u2 * (oblX0 x 4 - 1)))
    (hb12 : b12 = -(u1 * oblX6 x 4 + u2 * oblX2 x 4))
    (ha2 : 0 < a2) (hE : 0 ≤ ⟪x i - x j, x 4 - x 0⟫)
    (hR : 0 < Rg a0 a1 a2 b01 b02 b12 (omega3 x) (Zs x) (G00 x) (h01 x) (h02 x) (h12 x))
    (hs4 : 0 < (oblX0 x 4 + oblX2 x 4 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 4 * ⟪x 6 - x 1, Wb x⟫)
    (hs5 : 0 < (oblX0 x 5 + oblX2 x 5 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 5 * ⟪x 6 - x 1, Wb x⟫)
    (h25 : |crB x 6 4 5| < |crB x 6 4 2|) : False := by
  have T := T24.M4.type24OfFac F
  have hv : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; module
  have e := axle_L hu hv
  subst ha0 ha1 ha2' hb01 hb02 hb12
  exact dual_gen' F h hD h9pa hq hr3 hc hF025 hF046 ha2 (by rw [← e]; exact hE) hR hs4 hs5 h25

/-- **dual_65'** (guard `f < 1`): `E2'_65 >= 0`, i.e. `<x6 - x5, x4 - x0> <= 0`. -/
theorem dual_65' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) (hq : oblX2 x 3 < 1) (hr3 : oblX6 x 3 < 1)
    (hc : oblX6 x 4 ≤ 1)
    (hF025 : 0 < (omega5 x + 1) * F1a x - (1 + omega3 x) * Dd x)
    (hF046 : 0 < (omega3 x * omega4 x - 1) * Dd x - (omega4 x + 1) * F1a x)
    (hf1 : oblX6 x 5 < 1)
    (hE : ⟪x 6 - x 5, x 4 - x 0⟫ ≤ 0)
    (hR : 0 < Rg (-(oblX0 x 5 * (1 - oblX0 x 4))) (oblX2 x 5 * oblX2 x 4)
      ((1 - oblX6 x 5) * oblX6 x 4)
      (oblX2 x 5 * (1 - oblX0 x 4) - oblX0 x 5 * oblX2 x 4)
      (-(1 - oblX6 x 5) * (1 - oblX0 x 4) - oblX0 x 5 * oblX6 x 4)
      ((1 - oblX6 x 5) * oblX2 x 4 - oblX6 x 4 * oblX2 x 5)
      (omega3 x) (Zs x) (G00 x) (h01 x) (h02 x) (h12 x))
    (hs4 : 0 < (oblX0 x 4 + oblX2 x 4 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 4 * ⟪x 6 - x 1, Wb x⟫)
    (hs5 : 0 < (oblX0 x 5 + oblX2 x 5 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 5 * ⟪x 6 - x 1, Wb x⟫)
    (h25 : |crB x 6 4 5| < |crB x 6 4 2|) : False := by
  have T := T24.M4.type24OfFac F
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hu : x 5 - x 6 = (oblX0 x 5) • (x 0 - x 1) + (oblX2 x 5) • (x 2 - x 1) + (oblX6 x 5 - 1) • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have hE' : 0 ≤ ⟪x 5 - x 6, x 4 - x 0⟫ := by
    have : ⟪x 5 - x 6, x 4 - x 0⟫ = -⟪x 6 - x 5, x 4 - x 0⟫ := by rw [← neg_sub, inner_neg_left]
    linarith
  exact dual_inst' F h hD h9pa hq hr3 hc hF025 hF046 hu
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (mul_pos (sub_pos.2 hf1) hc4) hE' hR hs4 hs5 h25

/-- **dual_45'** (guard `f < c`): `E2'_45 >= 0`, i.e. `<x4 - x5, x4 - x0> <= 0`. -/
theorem dual_45' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hD : 0 < Dd x)
    (h9pa : 0 ≤ F1a x) (hq : oblX2 x 3 < 1) (hr3 : oblX6 x 3 < 1)
    (hc : oblX6 x 4 ≤ 1)
    (hF025 : 0 < (omega5 x + 1) * F1a x - (1 + omega3 x) * Dd x)
    (hF046 : 0 < (omega3 x * omega4 x - 1) * Dd x - (omega4 x + 1) * F1a x)
    (hcf : oblX6 x 5 < oblX6 x 4)
    (hE : ⟪x 4 - x 5, x 4 - x 0⟫ ≤ 0)
    (hR : 0 < Rg ((oblX0 x 4 - oblX0 x 5) * (1 - oblX0 x 4)) ((oblX2 x 5 - oblX2 x 4) * oblX2 x 4)
      ((oblX6 x 4 - oblX6 x 5) * oblX6 x 4)
      ((oblX2 x 5 - oblX2 x 4) * (1 - oblX0 x 4) + (oblX0 x 4 - oblX0 x 5) * oblX2 x 4)
      (-(oblX6 x 4 - oblX6 x 5) * (1 - oblX0 x 4) + (oblX0 x 4 - oblX0 x 5) * oblX6 x 4)
      ((oblX6 x 4 - oblX6 x 5) * oblX2 x 4 - (oblX2 x 5 - oblX2 x 4) * oblX6 x 4)
      (omega3 x) (Zs x) (G00 x) (h01 x) (h02 x) (h12 x))
    (hs4 : 0 < (oblX0 x 4 + oblX2 x 4 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 4 * ⟪x 6 - x 1, Wb x⟫)
    (hs5 : 0 < (oblX0 x 5 + oblX2 x 5 - 1) * ⟪x 0 - x 1, Wb x⟫ + oblX6 x 5 * ⟪x 6 - x 1, Wb x⟫)
    (h25 : |crB x 6 4 5| < |crB x 6 4 2|) : False := by
  have T := T24.M4.type24OfFac F
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hu : x 5 - x 4 = (oblX0 x 5 - oblX0 x 4) • (x 0 - x 1) + (oblX2 x 5 - oblX2 x 4) • (x 2 - x 1)
      + (oblX6 x 5 - oblX6 x 4) • (x 6 - x 1) := by
    rw [T.rep 5, T.rep 4]; module
  have hE' : 0 ≤ ⟪x 5 - x 4, x 4 - x 0⟫ := by
    have : ⟪x 5 - x 4, x 4 - x 0⟫ = -⟪x 4 - x 5, x 4 - x 0⟫ := by rw [← neg_sub, inner_neg_left]
    linarith
  exact dual_inst' F h hD h9pa hq hr3 hc hF025 hF046 hu
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (mul_pos (sub_pos.2 hcf) hc4) hE' hR hs4 hs5 h25

end Minimality.Cell1DualM1
