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

end Minimality.C2E9
