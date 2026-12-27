module

public import Minimality.FootView012c

/-!
# Type 24: Gram data of the view `V126` along the altitude of the face `126`
-/

@[expose] public section

namespace Minimality.FootView126

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym Minimality.T24.Z0
open Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.Frame Minimality.RimCell
open Minimality.TailK2Close Minimality.TailR0Cells Minimality.FootView012
open Minimality.CoverOB1 Minimality.FootView012b

/-! ### 1. `M00_126`, `mu126`, `h126` -/

noncomputable def A126 (x : Fin 7 → ℝ³) : ℝ := Gm x 2 2 - Gm x 1 2
noncomputable def B126 (x : Fin 7 → ℝ³) : ℝ := Gm x 1 1 - Gm x 1 2
noncomputable def M00_126 (x : Fin 7 → ℝ³) : ℝ := Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2
noncomputable def mu126 (x : Fin 7 → ℝ³) : ℝ :=
  (A126 x * (-Gm x 0 1) + B126 x * (-Gm x 0 2)) / M00_126 x

theorem v126_pos_of_ob1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    0 < A126 x ∧ 0 < B126 x ∧ 0 < M00_126 x ∧ 0 ≤ mu126 x := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h21 : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h61 : x 6 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hg11 : 0 < Gm x 1 1 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr h21
  have hg22 : 0 < Gm x 2 2 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr h61
  have hg01 : Gm x 0 1 ≤ 0 := by simpa [Gm, frameGram] using hO.1
  have hg02 : Gm x 0 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.1
  have hg12 : Gm x 1 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.2
  have hA : 0 < A126 x := by unfold A126; linarith
  have hB : 0 < B126 x := by unfold B126; linarith
  have hM00 : 0 < M00_126 x := by
    have hli : ¬ ∃ c : ℝ, x 6 - x 1 = c • (x 2 - x 1) := by
      rintro ⟨c, hc⟩
      have hdet : (frameE x 1 0 2 6).det =
          Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := frame_det x 1 0 2 6
      apply frameE_det_ne_of_fac F
      rw [hdet, hc]
      simp only [Minimality.Split.det3, PiLp.smul_apply, smul_eq_mul]
      ring
    let u := x 2 - x 1
    let v := x 6 - x 1
    let w := ⟪u, u⟫ • v - ⟪u, v⟫ • u
    have hw : w ≠ 0 := by
      intro h0
      apply hli
      refine ⟨⟪u, v⟫ / ⟪u, u⟫, ?_⟩
      have h1 : ⟪u, u⟫ • v = ⟪u, v⟫ • u := sub_eq_zero.mp h0
      have hne : ⟪u, u⟫ ≠ 0 := (real_inner_self_pos.mpr h21).ne'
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
      exact (mul_pos_iff_of_pos_left (real_inner_self_pos.mpr h21)).mp hww
    simpa [M00_126, Gm, frameGram, u, v] using hpos
  have hmu : 0 ≤ mu126 x := by
    unfold mu126
    exact div_nonneg (by nlinarith) hM00.le
  exact ⟨hA, hB, hM00, hmu⟩

end Minimality.FootView126
