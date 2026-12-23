module

public import Minimality.Cell2CrownB
public import Minimality.Oct9Gale

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC

namespace Minimality.C2E9

variable {x : Fin 7 → ℝ³}

/-- Gram entries of the frame `x0 - x1, x2 - x1, x6 - x1` (`h = -inner`). -/
noncomputable def cG00 (x : Fin 7 → ℝ³) : ℝ := ⟪x 0 - x 1, x 0 - x 1⟫
noncomputable def cG11 (x : Fin 7 → ℝ³) : ℝ := ⟪x 2 - x 1, x 2 - x 1⟫
noncomputable def ch01 (x : Fin 7 → ℝ³) : ℝ := -⟪x 0 - x 1, x 2 - x 1⟫
noncomputable def ch02 (x : Fin 7 → ℝ³) : ℝ := -⟪x 0 - x 1, x 6 - x 1⟫
noncomputable def ch12 (x : Fin 7 → ℝ³) : ℝ := -⟪x 2 - x 1, x 6 - x 1⟫

/-! ### Frame depths at `b' = bE9 x` in Gram form -/

theorem bE9_z0 (x : Fin 7 → ℝ³) :
    ⟪x 0, bE9 x⟫ - ⟪x 1, bE9 x⟫ = cG00 x - omega3 x * ch01 x := by
  rw [← inner_sub_left]
  simp only [bE9, capView, cG00, ch01, inner_add_right, real_inner_smul_right]
  simp

theorem bE9_z2 (x : Fin 7 → ℝ³) :
    ⟪x 2, bE9 x⟫ - ⟪x 1, bE9 x⟫ = omega3 x * cG11 x - ch01 x := by
  rw [← inner_sub_left]
  simp only [bE9, capView, cG11, ch01, inner_add_right, real_inner_smul_right]
  simp
  rw [real_inner_comm (x 2 - x 1) (x 0 - x 1)]
  ring

theorem bE9_z6 (x : Fin 7 → ℝ³) :
    ⟪x 6, bE9 x⟫ - ⟪x 1, bE9 x⟫ = -(ch02 x + omega3 x * ch12 x) := by
  rw [← inner_sub_left]
  simp only [bE9, capView, ch02, ch12, inner_add_right, real_inner_smul_right]
  simp
  rw [real_inner_comm (x 6 - x 1) (x 0 - x 1), real_inner_comm (x 6 - x 1) (x 2 - x 1)]
  ring

theorem c2_G00_pos (F : S0xFac 9 s0x_S24 x) : 0 < cG00 x := by
  have hdet := det3_e026_ne F
  have h0 : 0 ≤ cG00 x := real_inner_self_nonneg
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    have : x 0 - x 1 = 0 := inner_self_eq_zero.1 h.symm
    apply hdet
    exact det3_eq_zero_of_lin (α := 1) (β := 0) (γ := 0) (by rw [this]; simp) (by simp)

/-- strict Gram positivity of the frame vectors `x0 - x1, x2 - x1` (from `det ≠ 0`). -/
theorem c2_gram_pos (F : S0xFac 9 s0x_S24 x) : 0 < cG00 x * cG11 x - ch01 x ^ 2 := by
  have hdet := det3_e026_ne F
  set u := x 0 - x 1 with hu
  set v := x 2 - x 1 with hv
  set w := x 6 - x 1 with hw
  have hG : 0 < cG00 x := c2_G00_pos F
  have hC : ch01 x ^ 2 ≤ cG00 x * cG11 x := by
    have := real_inner_mul_inner_self_le u v
    have e : ch01 x ^ 2 = ⟪u, v⟫ * ⟪u, v⟫ := by simp [ch01]; ring
    rw [e]; simpa [cG00, cG11] using this
  by_contra hn
  have h0 : cG00 x * cG11 x - ch01 x ^ 2 = 0 := by linarith
  have hww : ⟪cG00 x • v - ⟪u, v⟫ • u, cG00 x • v - ⟪u, v⟫ • u⟫ = 0 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    have e1 : ⟪u, u⟫ = cG00 x := rfl
    have e2 : ⟪v, v⟫ = cG11 x := rfl
    have e3 : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm _ _
    have e4 : ch01 x ^ 2 = ⟪u, v⟫ * ⟪u, v⟫ := by simp [ch01]; ring
    rw [e1, e2, e3]
    nlinarith [e4]
  have hz : cG00 x • v - ⟪u, v⟫ • u = 0 := inner_self_eq_zero.1 hww
  apply hdet
  have hv' : v = (⟪u, v⟫ / cG00 x) • u := by
    have : cG00 x • v = ⟪u, v⟫ • u := sub_eq_zero.1 hz
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hG.ne', one_smul]
  exact det3_eq_zero_of_lin (α := ⟪u, v⟫ / cG00 x) (β := -1) (γ := 0) (by rw [← hv']; simp) (by simp)

/-! ### Pure algebra -/

/-- (1b) the 2-row identity. -/
private theorem identity_1b (p q r a b c z0 z2 z3 z4 z6 : ℝ)
    (h3 : z3 = p * z0 + q * z2 + r * z6) (h4 : z4 = a * z0 + b * z2 + c * z6) :
    (q - b) * (z2 - z3) + (1 - q) * (z4 - z3) =
      (a * (1 - q) - p * (1 - b)) * z0 + (c * (1 - q) - r * (1 - b)) * z6 := by
  subst h3 h4; ring

/-- (2.0) the PD identity. -/
private theorem identity_20 (o3 g00 g11 ch01 z0 z2 : ℝ) (h0 : z0 = g00 - o3 * ch01)
    (h2 : z2 = o3 * g11 - ch01) :
    g00 * z2 + ch01 * z0 = o3 * (g00 * g11 - ch01 ^ 2) := by
  subst h0 h2; ring

/-! ### Geometric statements -/

/-- (1b) crown (B) is impossible when `y9 <= 0`, `q > b`, `p (1-b) > a (1-q)`, `z0 > 0`
and OB1 (`z6 <= 0`, i.e. `ch02, ch12 >= 0`, `ω3 >= 0`). -/
theorem crownB_false_1b (F : S0xFac 9 s0x_S24 x)
    (hy : oblX6 x 3 * (1 - oblX2 x 4) - oblX6 x 4 * (1 - oblX2 x 3) ≤ 0)
    (hqb : oblX2 x 4 < oblX2 x 3) (hq : oblX2 x 3 < 1)
    (hpa : oblX0 x 4 * (1 - oblX2 x 3) < oblX0 x 3 * (1 - oblX2 x 4))
    (hz0 : 0 < ⟪x 0, bE9 x⟫ - ⟪x 1, bE9 x⟫)
    (hz6 : ⟪x 6, bE9 x⟫ - ⟪x 1, bE9 x⟫ ≤ 0) :
    ¬ (⟪x 0, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 0, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫ ∧
      ⟪x 3, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 3, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫) := by
  rintro ⟨-, -, h32, h34⟩
  have d3 := depth_rel F (bE9 x) 3
  have d4 := depth_rel F (bE9 x) 4
  have id := identity_1b (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (⟪x 0, bE9 x⟫ - ⟪x 1, bE9 x⟫) (⟪x 2, bE9 x⟫ - ⟪x 1, bE9 x⟫) (⟪x 3, bE9 x⟫ - ⟪x 1, bE9 x⟫)
    (⟪x 4, bE9 x⟫ - ⟪x 1, bE9 x⟫) (⟪x 6, bE9 x⟫ - ⟪x 1, bE9 x⟫) d3 d4
  have s1 := mul_nonneg (sub_nonneg.2 hqb.le) (sub_nonneg.2 h32)
  have s2 := mul_nonneg (sub_nonneg.2 hq.le) (sub_nonneg.2 h34)
  have s3 := mul_pos (sub_pos.2 hpa) hz0
  have s4 := mul_nonneg (neg_nonneg.2 hy) (neg_nonneg.2 hz6)
  nlinarith

/-- (2.0) on `z0 <= 0`, crown (A) is impossible: `z2 > 0 >= z0`. -/
theorem crownA_false_of_z0_nonpos (F : S0xFac 9 s0x_S24 x) (ho : 0 < omega3 x)
    (hz0 : ⟪x 0, bE9 x⟫ - ⟪x 1, bE9 x⟫ ≤ 0) : ¬ (⟪x 2, bE9 x⟫ ≤ ⟪x 0, bE9 x⟫) := by
  intro h
  have e0 := bE9_z0 x
  have e2 := bE9_z2 x
  have hC := c2_gram_pos F
  have hg : 0 < cG00 x := c2_G00_pos F
  have id := identity_20 (omega3 x) (cG00 x) (cG11 x) (ch01 x) _ _ e0 e2
  have hh : 0 < ch01 x := by nlinarith
  nlinarith [mul_pos ho hC, mul_nonneg hh.le (neg_nonneg.2 hz0)]

end Minimality.C2E9
