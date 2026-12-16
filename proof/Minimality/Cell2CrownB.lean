module

public import Minimality.Cell2E9
public import Minimality.Cell1VV03

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC

namespace Minimality.C2E9

variable {x : Fin 7 → ℝ³}

/-- Depth relation at any view `w`: `<x v - x1, w>` in the frame `x0,x2,x6` at `x1`. -/
theorem depth_rel (F : S0xFac 9 s0x_S24 x) (w : ℝ³) (v : Fin 7) :
    ⟪x v, w⟫ - ⟪x 1, w⟫ = oblX0 x v * (⟪x 0, w⟫ - ⟪x 1, w⟫) +
      oblX2 x v * (⟪x 2, w⟫ - ⟪x 1, w⟫) + oblX6 x v * (⟪x 6, w⟫ - ⟪x 1, w⟫) := by
  have e : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    rw [(Minimality.T24.M4.type24OfFac F).rep v]; abel
  rw [← inner_sub_left, e]
  simp only [inner_add_left, real_inner_smul_left, inner_sub_left]

/-- The 3-row Farkas identity (pure algebra; `z3, z4` are the frame-relative depths). -/
theorem crownB_identity (p q r a b c z0 z2 z3 z4 z6 : ℝ)
    (h3 : z3 = p * z0 + q * z2 + r * z6) (h4 : z4 = a * z0 + b * z2 + c * z6) :
    (c * q - b * r) * (z2 - z3) + (c * (1 - q) + b * r) * (z4 - z3) +
      (r * (1 - b) - c * (1 - q)) * (z4 - z0) = (r * (a + b - 1) - c * (p + q - 1)) * z0 := by
  subst h3 h4; ring

/-- `v0 * M = (c q - b r) * K` from quad coplanarity. -/
theorem algM (p q r a b c d e f : ℝ)
    (Cop : (c * e - b * f) * (1 - p) = q * ((1 - d) * c - (1 - a) * f) + r * ((1 - a) * e - (1 - d) * b)) :
    (c * e - b * f) * (r * (a + b - 1) - c * (p + q - 1)) =
      (c * q - b * r) * (f * (a + b - 1) - c * (d + e - 1)) := by
  first
  | linear_combination (-c) * Cop
  | linear_combination c * Cop

/-- `K = f (a + b - 1) - c (d + e - 1) < 0` (facet `025` strict at `x4`). -/
theorem K_neg (F : S0xFac 9 s0x_S24 x) :
    oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - 1) - oblX6 x 4 * (oblX0 x 5 + oblX2 x 5 - 1) < 0 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have h0 := F.zero 2 0 (by decide); have h2 := F.zero 2 2 (by decide); have h5 := F.zero 2 5 (by decide)
  have h1 := F.neg 2 1 (by decide); have h4 := F.neg 2 4 (by decide)
  have R4 := Minimality.VV03.f_rel F 2 4; have R5 := Minimality.VV03.f_rel F 2 5
  rw [h0, h2] at R4 R5; rw [h5] at R5
  have key : oblX6 x 5 * F.f 2 (x 4) =
      -(F.f 2 (x 1)) * (oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - 1) - oblX6 x 4 * (oblX0 x 5 + oblX2 x 5 - 1)) := by
    linear_combination (oblX6 x 5) * R4 - (oblX6 x 4) * R5
  nlinarith [mul_neg_of_pos_of_neg hf h4]

/-- **Crown (B) is impossible** when `z0 > 0` (relative to `x1`), `q < 1`, `c <= r`. -/
theorem crownB_false (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 < 1)
    (hcr : oblX6 x 4 ≤ oblX6 x 3) (hz0 : 0 < ⟪x 0, bE9 x⟫ - ⟪x 1, bE9 x⟫) :
    ¬ (⟪x 0, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 0, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫ ∧
      ⟪x 3, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 3, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫) := by
  rintro ⟨-, h04, h32, h34⟩
  have T := Minimality.T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hr : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hv := Minimality.VV03.v0_pos F
  have ht := Minimality.VV03.t_pos F
  have hcop := Minimality.VV03.cop F
  unfold Minimality.VV03.v0 at hv
  unfold Minimality.VV03.v0 Minimality.VV03.vy at hcop
  have hK := K_neg F
  have hM : oblX6 x 3 * (oblX0 x 4 + oblX2 x 4 - 1) - oblX6 x 4 * (oblX0 x 3 + oblX2 x 3 - 1) < 0 := by
    have e := algM _ _ _ _ _ _ _ _ _ hcop
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hv.le hn, mul_neg_of_pos_of_neg ht hK]
  have d3 := depth_rel F (bE9 x) 3
  have d4 := depth_rel F (bE9 x) 4
  have id := crownB_identity (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (⟪x 0, bE9 x⟫ - ⟪x 1, bE9 x⟫) (⟪x 2, bE9 x⟫ - ⟪x 1, bE9 x⟫) (⟪x 3, bE9 x⟫ - ⟪x 1, bE9 x⟫)
    (⟪x 4, bE9 x⟫ - ⟪x 1, bE9 x⟫) (⟪x 6, bE9 x⟫ - ⟪x 1, bE9 x⟫) d3 d4
  have y3 : 0 < oblX6 x 4 * oblX2 x 3 - oblX2 x 4 * oblX6 x 3 := ht
  have y4 : 0 < oblX6 x 4 * (1 - oblX2 x 3) + oblX2 x 4 * oblX6 x 3 := by
    nlinarith [mul_pos hc (sub_pos.2 hq), mul_pos hb hr]
  have y9 : 0 < oblX6 x 3 * (1 - oblX2 x 4) - oblX6 x 4 * (1 - oblX2 x 3) := by nlinarith
  have s1 := mul_nonneg y3.le (sub_nonneg.2 h32)
  have s2 := mul_nonneg y4.le (sub_nonneg.2 h34)
  have s3 := mul_nonneg y9.le (sub_nonneg.2 h04)
  have s4 := mul_neg_of_neg_of_pos hM hz0
  nlinarith

/-- **Cell 2, crown (A).**  Crown (B) is excluded, so the 4-rim depths at `b'` form crown (A). -/
theorem cell2_crownA (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (hr : 1 < oblX6 x 3)
    (k3 : 0 < ⟪F.N 3, bE9 x⟫) (hq : oblX2 x 3 < 1) (hcr : oblX6 x 4 ≤ oblX6 x 3)
    (hz0 : 0 < ⟪x 0, bE9 x⟫ - ⟪x 1, bE9 x⟫) :
    ⟪x 2, bE9 x⟫ ≤ ⟪x 0, bE9 x⟫ ∧ ⟪x 2, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫ ∧
      ⟪x 4, bE9 x⟫ ≤ ⟪x 0, bE9 x⟫ ∧ ⟪x 4, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫ := by
  rcases e9p0234_fail_r F hL hr k3 with h | h
  · exact h
  · exact absurd h (crownB_false F hq hcr hz0)

end Minimality.C2E9
