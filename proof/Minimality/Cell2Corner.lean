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
theorem identity_1b (p q r a b c z0 z2 z3 z4 z6 : ℝ)
    (h3 : z3 = p * z0 + q * z2 + r * z6) (h4 : z4 = a * z0 + b * z2 + c * z6) :
    (q - b) * (z2 - z3) + (1 - q) * (z4 - z3) =
      (a * (1 - q) - p * (1 - b)) * z0 + (c * (1 - q) - r * (1 - b)) * z6 := by
  subst h3 h4; ring

/-- (2.0) the PD identity. -/
theorem identity_20 (o3 g00 g11 ch01 z0 z2 : ℝ) (h0 : z0 = g00 - o3 * ch01)
    (h2 : z2 = o3 * g11 - ch01) :
    g00 * z2 + ch01 * z0 = o3 * (g00 * g11 - ch01 ^ 2) := by
  subst h0 h2; ring

/-- (2a) the algebraic core. -/
theorem core_2a (p q r a b o3 g00 g11 ch01 z0 z2 z3 z4 : ℝ)
    (hp : 0 < p) (ho : o3 * p = q + r - 1) (ho3 : 0 < o3) (hg : 0 < g00)
    (hC : 0 < g00 * g11 - ch01 ^ 2) (h0 : z0 = g00 - o3 * ch01) (h2 : z2 = o3 * g11 - ch01)
    (hz : z0 ≤ 0) (hqb : b < q) (hpa : (p - a) * (r - 1) ≤ a * q - b * p)
    (h3 : z3 = p * z0 + q * z2) (h4 : z4 = a * z0 + b * z2) (h34 : z3 ≤ z4) : False := by
  have key : g00 * (z4 - z3) =
      ((a - p) * g00 + (q - b) * ch01) * z0 - (q - b) * o3 * (g00 * g11 - ch01 ^ 2) := by
    subst h3 h4 h0 h2; ring
  have hh : g00 ≤ o3 * ch01 := by linarith
  have hK : 0 ≤ (a - p) * g00 + (q - b) * ch01 := by
    have s1 : 0 ≤ g00 * (a * q - b * p - (p - a) * (r - 1)) := mul_nonneg hg.le (by linarith)
    have s2 : 0 ≤ (q - b) * (o3 * ch01 - g00) := mul_nonneg (by linarith) (by linarith)
    have e : p * (o3 * ((a - p) * g00 + (q - b) * ch01)) =
        g00 * (a * q - b * p - (p - a) * (r - 1)) + p * (q - b) * (o3 * ch01 - g00) := by
      have : p * o3 = q + r - 1 := by linarith
      linear_combination (g00 * (a - p) - 0) * this
    have s3 : 0 ≤ p * (o3 * ((a - p) * g00 + (q - b) * ch01)) := by
      rw [e]; nlinarith [mul_nonneg hp.le s2]
    by_contra hn; push Not at hn
    nlinarith [mul_pos hp ho3, mul_neg_of_pos_of_neg (mul_pos hp ho3) hn]
  have s4 := mul_nonpos_of_nonneg_of_nonpos hK hz
  have s5 : 0 < (q - b) * o3 * (g00 * g11 - ch01 ^ 2) :=
    mul_pos (mul_pos (by linarith) ho3) hC
  nlinarith [mul_nonneg hg.le (sub_nonneg.2 h34)]

/-! ### Geometric statements -/

/-- (1a) crown (B) is impossible when `z0 > 0`, `q < 1` and `y9 := r(1-b) - c(1-q) >= 0`. -/
theorem crownB_false_y9 (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 < 1)
    (hy : 0 ≤ oblX6 x 3 * (1 - oblX2 x 4) - oblX6 x 4 * (1 - oblX2 x 3))
    (hz0 : 0 < ⟪x 0, bE9 x⟫ - ⟪x 1, bE9 x⟫) :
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
  have s1 := mul_nonneg y3.le (sub_nonneg.2 h32)
  have s2 := mul_nonneg y4.le (sub_nonneg.2 h34)
  have s3 := mul_nonneg hy (sub_nonneg.2 h04)
  have s4 := mul_neg_of_neg_of_pos hM hz0
  nlinarith

/-- the old statement (`c <= r`) as a corollary of the `y9` form. -/
theorem crownB_false_of_y9 (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 < 1)
    (hcr : oblX6 x 4 ≤ oblX6 x 3) (hz0 : 0 < ⟪x 0, bE9 x⟫ - ⟪x 1, bE9 x⟫) :
    ¬ (⟪x 0, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 0, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫ ∧
      ⟪x 3, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 3, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hr : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have ht := Minimality.VV03.t_pos F
  have y9 : 0 ≤ oblX6 x 3 * (1 - oblX2 x 4) - oblX6 x 4 * (1 - oblX2 x 3) := by
    nlinarith [mul_pos hb hr, mul_pos hc (sub_pos.2 hq)]
  exact crownB_false_y9 F hq y9 hz0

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

/-- (2a) on the measure-zero slice `ch02 = ch12 = 0` (so `z6 = 0`): crown (B) is impossible
for `z0 <= 0`, `q > b`, `(p-a)(r-1) <= a q - b p`. -/
theorem crownB_false_2a (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3)
    (h02z : ch02 x = 0) (h12z : ch12 x = 0)
    (hz0 : ⟪x 0, bE9 x⟫ - ⟪x 1, bE9 x⟫ ≤ 0) (hqb : oblX2 x 4 < oblX2 x 3)
    (hpa : (oblX0 x 3 - oblX0 x 4) * (oblX6 x 3 - 1) ≤ oblX0 x 4 * oblX2 x 3 - oblX2 x 4 * oblX0 x 3) :
    ¬ (⟪x 0, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 0, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫ ∧
      ⟪x 3, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 3, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫) := by
  rintro ⟨-, -, -, h34⟩
  have T := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have ho := omega3_pos_of_r F hr
  have hw : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have d3 := depth_rel F (bE9 x) 3
  have d4 := depth_rel F (bE9 x) 4
  have e6 := bE9_z6 x
  rw [h02z, h12z] at e6
  have hg : 0 < cG00 x := c2_G00_pos F
  refine core_2a (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (omega3 x) (cG00 x)
    (cG11 x) (ch01 x) (⟪x 0, bE9 x⟫ - ⟪x 1, bE9 x⟫) (⟪x 2, bE9 x⟫ - ⟪x 1, bE9 x⟫) (⟪x 3, bE9 x⟫ - ⟪x 1, bE9 x⟫) (⟪x 4, bE9 x⟫ - ⟪x 1, bE9 x⟫) hp hw ho hg (c2_gram_pos F) (bE9_z0 x) (bE9_z2 x) hz0 hqb hpa ?_ ?_ ?_
  · rw [d3]; rw [show ⟪x 6, bE9 x⟫ - ⟪x 1, bE9 x⟫ = 0 by linarith]; ring
  · rw [d4]; rw [show ⟪x 6, bE9 x⟫ - ⟪x 1, bE9 x⟫ = 0 by linarith]; ring
  · linarith

/-- The assembled Cell-2 statement at `b'` (Hole24 context, `r > 1`, `k3`, `q < 1`, OB1):
on the branch `y9 >= 0 ∨ (q > b ∧ p (1-b) > a (1-q))`, `z0 > z1` gives crown (A);
`z0 <= z1` gives crown (B) (and crown (A) is impossible). -/
theorem cell2_corner (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (hr : 1 < oblX6 x 3)
    (k3 : 0 < ⟪F.N 3, bE9 x⟫) (hq : oblX2 x 3 < 1) (hO2 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0) (hO3 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (hbr : 0 ≤ oblX6 x 3 * (1 - oblX2 x 4) - oblX6 x 4 * (1 - oblX2 x 3) ∨
      (oblX2 x 4 < oblX2 x 3 ∧ oblX0 x 4 * (1 - oblX2 x 3) < oblX0 x 3 * (1 - oblX2 x 4))) :
    (0 < ⟪x 0, bE9 x⟫ - ⟪x 1, bE9 x⟫ →
      (⟪x 2, bE9 x⟫ ≤ ⟪x 0, bE9 x⟫ ∧ ⟪x 2, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫ ∧
        ⟪x 4, bE9 x⟫ ≤ ⟪x 0, bE9 x⟫ ∧ ⟪x 4, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫)) ∧
    (⟪x 0, bE9 x⟫ - ⟪x 1, bE9 x⟫ ≤ 0 →
      (⟪x 0, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 0, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫ ∧
        ⟪x 3, bE9 x⟫ ≤ ⟪x 2, bE9 x⟫ ∧ ⟪x 3, bE9 x⟫ ≤ ⟪x 4, bE9 x⟫)) := by
  have ho := omega3_pos_of_r F hr
  have hz6 : ⟪x 6, bE9 x⟫ - ⟪x 1, bE9 x⟫ ≤ 0 := by
    rw [bE9_z6]
    have a1 : 0 ≤ ch02 x := by have := hO2; simp only [ch02]; linarith
    have a2 : 0 ≤ ch12 x := by have := hO3; simp only [ch12]; linarith
    nlinarith [mul_nonneg ho.le a2]
  rcases e9p0234_fail_r F hL hr k3 with hA | hB
  · refine ⟨fun _ => hA, fun hz => (crownA_false_of_z0_nonpos F ho hz hA.1).elim⟩
  · refine ⟨fun hz => absurd hB ?_, fun _ => hB⟩
    rcases hbr with hy | ⟨hqb, hpa⟩
    · exact crownB_false_y9 F hq hy hz
    · by_cases hy : 0 ≤ oblX6 x 3 * (1 - oblX2 x 4) - oblX6 x 4 * (1 - oblX2 x 3)
      · exact crownB_false_y9 F hq hy hz
      · exact crownB_false_1b F (by linarith) hqb hq hpa hz hz6

end Minimality.C2E9
