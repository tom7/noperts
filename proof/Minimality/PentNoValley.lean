module

public import Minimality.RuleDF4

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.PentNoValley

open scoped RealInnerProductSpace
open Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT

/-- Carbon A448 core (pure real algebra). -/
theorem novalley_core {g00 g11 g01 g02 g12 v0 v1 v2 : ℝ}
    (hG : g01 ^ 2 < g00 * g11) (h00 : 0 < g00)
    (h02 : g02 ≤ 0) (h12 : g12 ≤ 0)
    (hv0 : v0 < 0) (hv1 : v1 < 0) (hv2 : 0 ≤ v2) :
    g00 * v0 + g01 * v1 + g02 * v2 < 0 ∨ g01 * v0 + g11 * v1 + g12 * v2 < 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have a1 : g00 * (-v0) ≤ (-g01) * (-v1) := by nlinarith [mul_nonpos_of_nonpos_of_nonneg h02 hv2]
  have a2 : g11 * (-v1) ≤ (-g01) * (-v0) := by nlinarith [mul_nonpos_of_nonpos_of_nonneg h12 hv2]
  have p0 : 0 < -v0 := by linarith
  have p1 : 0 < -v1 := by linarith
  have m := mul_le_mul a1 a2 (by nlinarith) (by nlinarith)
  have hp : 0 < (-v0) * (-v1) := mul_pos p0 p1
  nlinarith [mul_lt_mul_of_pos_right hG hp]

theorem strict_cs {u w n : ℝ³} (hu : u ≠ 0) (hw : w ≠ 0) (hnw : ⟪n, w⟫ = 0) (hnu : ⟪n, u⟫ ≠ 0) :
    ⟪u, w⟫ ^ 2 < ⟪u, u⟫ * ⟪w, w⟫ := by
  have p0 : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  have hle := real_inner_mul_inner_self_le u w
  refine lt_of_le_of_ne (by nlinarith) ?_
  intro heq
  have hww : ⟪w, u⟫ = ⟪u, w⟫ := real_inner_comm _ _
  have hs : ⟪⟪u, u⟫ • w - ⟪u, w⟫ • u, ⟪u, u⟫ • w - ⟪u, w⟫ • u⟫ = 0 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hww]
    nlinarith
  have hz := inner_self_eq_zero.1 hs
  have e := congrArg (fun z => ⟪n, z⟫) hz
  simp only [inner_sub_right, real_inner_smul_right, inner_zero_right, hnw] at e
  have g0 : ⟪u, w⟫ = 0 := by
    rcases mul_eq_zero.1 (show ⟪u, w⟫ * ⟪n, u⟫ = 0 by linarith) with h | h
    · exact h
    · exact absurd h hnu
  rw [g0] at hz
  simp only [zero_smul, sub_zero, smul_eq_zero] at hz
  rcases hz with h | h
  · exact p0.ne' h
  · exact hw h

/-- Wrapper: OB1 (`g01, g02, g12 ≤ 0` among edges at vertex 1) plus facet signs 126 up, 016 up, 012 down
at `v = a (x0-x1) + b (x2-x1) + c (x6-x1)` give `z0 < z1 ∨ z2 < z1`. -/
theorem novalley_view {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (a b c : ℝ)
    (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (hF : 0 < ⟪F.N 5, a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1)⟫)
    (hB : 0 < ⟪F.N 1, a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1)⟫)
    (hA : ⟪F.N 0, a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1)⟫ ≤ 0) :
    ⟪x 0, a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1)⟫ <
        ⟪x 1, a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1)⟫ ∨
      ⟪x 2, a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1)⟫ <
        ⟪x 1, a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1)⟫ := by
  set v := a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1) with hv
  have n5 := F.neg 5 0 (by decide)
  have n1 := F.neg 1 2 (by decide)
  have n0 := F.neg 0 6 (by decide)
  simp only [hv, inner_add_right, real_inner_smul_right] at hF hB hA
  rw [F.inner_sub, F.inner_sub, F.inner_sub, F.zero 5 1 (by decide), F.zero 5 2 (by decide),
    F.zero 5 6 (by decide)] at hF
  rw [F.inner_sub, F.inner_sub, F.inner_sub, F.zero 1 1 (by decide), F.zero 1 0 (by decide),
    F.zero 1 6 (by decide)] at hB
  rw [F.inner_sub, F.inner_sub, F.inner_sub, F.zero 0 1 (by decide), F.zero 0 0 (by decide),
    F.zero 0 2 (by decide)] at hA
  have ha : a < 0 := by nlinarith
  have hb : b < 0 := by nlinarith
  have hc : 0 ≤ c := by nlinarith
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hG : ⟪x 0 - x 1, x 2 - x 1⟫ ^ 2 < ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 2 - x 1, x 2 - x 1⟫ := by
    refine strict_cs (n := F.N 5) (sub_ne_zero.2 (hinj.ne (by decide))) (sub_ne_zero.2 (hinj.ne (by decide))) ?_ ?_
    · rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide)]; ring
    · rw [F.inner_sub, F.zero 5 1 (by decide)]; intro h; linarith
  have p0 : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))
  have key := novalley_core hG p0 h02 h12 ha hb hc
  have e0 : ⟪x 0 - x 1, v⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ * a + ⟪x 0 - x 1, x 2 - x 1⟫ * b
      + ⟪x 0 - x 1, x 6 - x 1⟫ * c := by
    simp only [hv, inner_add_right, real_inner_smul_right]; ring
  have e2 : ⟪x 2 - x 1, v⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ * a + ⟪x 2 - x 1, x 2 - x 1⟫ * b
      + ⟪x 2 - x 1, x 6 - x 1⟫ * c := by
    simp only [hv, inner_add_right, real_inner_smul_right, real_inner_comm (x 0 - x 1) (x 2 - x 1)]; ring
  rw [inner_sub_left] at e0 e2
  rcases key with k | k
  · left; linarith
  · right; linarith

end Minimality.PentNoValley
