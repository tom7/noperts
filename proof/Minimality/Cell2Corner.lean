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

/-! ### Frame depths at `b' = bE9 x` in Gram form -/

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
    nlinarith only [hG, hC, hn, e4]
  have hz : cG00 x • v - ⟪u, v⟫ • u = 0 := inner_self_eq_zero.1 hww
  apply hdet
  have hv' : v = (⟪u, v⟫ / cG00 x) • u := by
    have : cG00 x • v = ⟪u, v⟫ • u := sub_eq_zero.1 hz
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hG.ne', one_smul]
  exact det3_eq_zero_of_lin (α := ⟪u, v⟫ / cG00 x) (β := -1) (γ := 0) (by rw [← hv']; simp) (by simp)

end Minimality.C2E9
