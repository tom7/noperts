module

public import Minimality.FootView012

namespace Minimality.FootView012b

open scoped RealInnerProductSpace
open Finset Matrix Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24.SAT Minimality.T24.Stmt
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym
open Minimality.TailK2Close Minimality.MidAssembly
open Minimality.GenQuad
open Minimality.RimCell Minimality.CoverOB1 Minimality.TailR0Cells Minimality.Frame
open Minimality.FootView012

/-! ### `h012` and positivity -/

/-- `0 < Gm 1 1 - Gm 0 1`, `0 < Gm 0 0 - Gm 0 1`, `0 < Gm 0 0 * Gm 1 1 - Gm 0 1 ^ 2`,
and `0 ≤ (A*(-Gm 0 2) + B*(-Gm 1 2)) / M22` from `OB1 x` and `S0xFac`. -/
public theorem v012_pos_of_ob1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    0 < Gm x 1 1 - Gm x 0 1 ∧ 0 < Gm x 0 0 - Gm x 0 1 ∧
    0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ∧
    0 ≤ ((Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2)) /
          (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h21 : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hg00 : 0 < Gm x 0 0 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr h01
  have hg11 : 0 < Gm x 1 1 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr h21
  have hg01 : Gm x 0 1 ≤ 0 := by simpa [Gm, frameGram] using hO.1
  have hg02 : Gm x 0 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.1
  have hg12 : Gm x 1 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.2
  have hA : 0 < Gm x 1 1 - Gm x 0 1 := by linarith
  have hB : 0 < Gm x 0 0 - Gm x 0 1 := by linarith
  have hM22 : 0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := by
    have hli : ¬ ∃ c : ℝ, x 2 - x 1 = c • (x 0 - x 1) := by
      rintro ⟨c, hc⟩
      have h10 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
        rw [F.inner_sub, F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self]
      have h12 : ⟪F.N 1, x 2 - x 1⟫ < 0 := by
        rw [F.inner_sub, F.zero 1 1 (by decide), sub_zero]; exact F.neg 1 2 (by decide)
      rw [hc, real_inner_smul_right, h10, mul_zero] at h12
      exact lt_irrefl 0 h12
    let u := x 0 - x 1
    let v := x 2 - x 1
    let w := ⟪u, u⟫ • v - ⟪u, v⟫ • u
    have hw : w ≠ 0 := by
      intro h0
      apply hli
      refine ⟨⟪u, v⟫ / ⟪u, u⟫, ?_⟩
      have h1 : ⟪u, u⟫ • v = ⟪u, v⟫ • u := sub_eq_zero.mp h0
      have hne : ⟪u, u⟫ ≠ 0 := (real_inner_self_pos.mpr h01).ne'
      have h2 := congrArg (fun z : ℝ³ => (⟪u, u⟫⁻¹) • z) h1
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
      simpa [div_eq_inv_mul] using h2
    have hww : 0 < ⟪w, w⟫ := real_inner_self_pos.mpr hw
    have hid : ⟪w, w⟫ = ⟪u, u⟫ * (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2) := by
      simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm u v]
      ring
    have hpos : 0 < ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := by
      rw [hid] at hww
      exact (mul_pos_iff_of_pos_left hg00).mp hww
    change 0 < ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 at hpos
    change 0 < ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2
    exact hpos
  have hmu : 0 ≤ ((Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2)) /
        (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) :=
    div_nonneg (add_nonneg (mul_nonneg hA.le (by linarith)) (mul_nonneg hB.le (by linarith))) hM22.le
  exact ⟨hA, hB, hM22, hmu⟩

/-- `h012 x 0 = 1`, `h012 x 2 = 1`, and `h012 x 6 = -mu012 x`. -/
public theorem h012_026 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : M22_012 x ≠ 0) :
    h012 x 0 = 1 ∧ h012 x 2 = 1 ∧ h012 x 6 = -mu012 x := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hY0 : Yf x 0 = ![1, 0, 0] := Minimality.T24.TailCerts.frameY_0 hE
  have hY2 : Yf x 2 = ![0, 1, 0] := Minimality.T24.TailCerts.frameY_2 hE
  have hY6 : Yf x 6 = ![0, 0, 1] := Minimality.T24.TailCerts.frameY_6 hE
  refine ⟨?_, ?_, ?_⟩
  · rw [h012_eq F hM 0, hY0]; simp
  · rw [h012_eq F hM 2, hY2]; simp
  · rw [h012_eq F hM 6, hY6]; simp

end Minimality.FootView012b
