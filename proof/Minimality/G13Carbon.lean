module

public import Minimality.G13ViewA2
public import Minimality.ChainTails13
public import Minimality.ChainTails12
public import Minimality.FootView012f

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13Carbon: formalization of Carbon A347 / A348 / A349 (type-24 piece G13)
-/

namespace Minimality.G13Carbon

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.CircleViews2 Minimality.ChainTails14 Minimality.ChainTails15
  Minimality.ChainTails16 Minimality.EdgeOrient24 Minimality.ViewA Minimality.G13ViewA
  Minimality.G13ViewA2 Minimality.ChainTails12 Minimality.ChainTails13 Minimality.ChainTails3

/-! ### 0. Private helpers copied from ChainTails13 -/

private theorem f_expand' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) - F.f t (x 1) =
      Yf x i 0 * (F.f t (x 0) - F.f t (x 1)) +
      Yf x i 1 * (F.f t (x 2) - F.f t (x 1)) +
      Yf x i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have hE := frameE_det_ne_of_fac F
  have hi := frame_eq x 1 0 2 6 hE i
  have hx : x i - x 1 =
      Yf x i 0 • (x 0 - x 1) + Yf x i 1 • (x 2 - x 1) + Yf x i 2 • (x 6 - x 1) := by
    have h1 := congrArg (· - x 1) hi
    simp only [add_sub_cancel_left] at h1
    rw [h1]
    ext k
    simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Yf]
    ring
  rw [← F.inner_sub t i 1, hx, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub t 0 1, F.inner_sub t 2 1, F.inner_sub t 6 1]

private theorem p3_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

private theorem omega3_mul_p {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    omega3 x * Yf x 3 0 = Yf x 3 1 + Yf x 3 2 - 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  have hp := (p3_pos F).ne'
  have ho3 : omega3 x = (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by simp [omega3, Yf, hob]
  rw [ho3]; field_simp


private theorem f7_01 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    F.f 7 (x 0) - F.f 7 (x 1) = -omega3 x * (-F.f 7 (x 1)) := by
  have h3 := f_expand' F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at h3
  apply mul_left_cancel₀ (p3_pos F).ne'
  linear_combination -h3 + (-F.f 7 (x 1)) * omega3_mul_p F


private theorem f4_21 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    F.f 4 (x 2) - F.f 4 (x 1) = -omega4 x * (-F.f 4 (x 1)) := by
  have h4 := f_expand' F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h4
  have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
  apply mul_left_cancel₀ (ViewA.b4_pos F).ne'
  linear_combination -h4 + (-F.f 4 (x 1)) * ho4

private theorem n7_v012_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, V012 x⟫ =
      (-F.f 7 (x 1)) * ((Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1)) := by
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub 7 0 1, F.inner_sub 7 2 1, f7_01 F, F.zero 7 2 (by decide)]
  ring

private theorem n4_v012_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 4, V012 x⟫ =
      (-F.f 4 (x 1)) * ((Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1)) := by
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub 4 0 1, F.inner_sub 4 2 1, f4_21 F, F.zero 4 0 (by decide)]
  ring

private theorem yf_st_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    Yf x 3 0 = s * Yf x 4 0 + t * Yf x 5 0 + (1 - s - t) ∧
    Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 ∧
    Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
  have hE := frameE_det_ne_of_fac F
  have hY0 : Yf x 0 = ![1, 0, 0] := frameY_0 hE
  have hy3 : Yf x 3 = s • (Yf x 4 - Yf x 0) + t • (Yf x 5 - Yf x 0) + Yf x 0 := by
    have hsub : x 3 - x 1 = s • ((x 4 - x 1) - (x 0 - x 1)) + t • ((x 5 - x 1) - (x 0 - x 1)) + (x 0 - x 1) := by
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      have := congrArg (· + (x 0 - x 1)) hx3
      simpa [sub_add_sub_cancel'] using this
    ext k
    have hlin : (frameE x 1 0 2 6)⁻¹.mulVec (WithLp.ofLp (x 3 - x 1)) k =
        ((frameE x 1 0 2 6)⁻¹.mulVec (WithLp.ofLp (s • ((x 4 - x 1) - (x 0 - x 1)) +
          t • ((x 5 - x 1) - (x 0 - x 1)) + (x 0 - x 1)))) k := by
      rw [hsub]
    simp only [Yf, frameY, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at hlin ⊢
    exact hlin
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun hy3 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hY0, Matrix.cons_val_zero] at this
    linarith
  · have := congrFun hy3 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hY0, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.head_cons] at this
    linarith
  · have := congrFun hy3 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hY0, Matrix.cons_val_two,
      Matrix.cons_val_one, Matrix.tail_cons, Matrix.head_cons] at this
    linarith


/-- Steps 1-2 of `a341_g1_c_gt_one` (heights not used): `c <= 1`, `N4.V > 0`, `N8.V < 0`, `b <= q` give `r < c`. -/
theorem a341_r_lt_c {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hbq : Yf x 4 1 ≤ Yf x 3 1) (hO : OB1 x)
    (hf4 : 0 < ⟪F.N 4, V012 x⟫) (hf8 : ⟪F.N 8, V012 x⟫ < 0)
    (hc_le : Yf x 4 2 ≤ 1) :
    Yf x 3 2 < Yf x 4 2 := by
  obtain ⟨_hA, hB, hM22, hmu⟩ := v012_pos_of_ob1 F hO
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM22
  have hMne : M22_012 x ≠ 0 := hMpos.ne'
  have hmu_nn : 0 ≤ mu012 x := by rw [mu012_eq]; exact hmu
  have hb_pos : 0 < Yf x 4 1 := ViewA.b4_pos F
  have hr_pos : 0 < Yf x 3 2 := by
    have hE := frameE_det_ne_of_fac F
    have hob := frameY_eq_obl hE 3
    rw [show Yf x 3 2 = oblX6 x 3 by simp [Yf, hob]]
    exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 3) (by decide)
  -- Step 1: `b * (1 - r) > q * (1 - c)` from `hf4`, `hf8`, `c <= 1`, and `F.f 4 (x 3) < 0`
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hAB_pos : 0 < (Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1) := by
    rw [n4_v012_eq F] at hf4
    exact pos_of_mul_pos_right hf4 hk4.le
  have hV_decomp : V012 x = (Gm x 0 0 - Gm x 0 1) • ViewA.uViewA x +
      ((Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1)) • (x 0 - x 1) := by
    rw [V012_eq, ViewA.uViewA]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h80 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have h83 : F.f 8 (x 3) = 0 := F.zero 8 3 (by decide)
  have h84 : F.f 8 (x 4) = 0 := F.zero 8 4 (by decide)
  have h86 : F.f 8 (x 6) = 0 := F.zero 8 6 (by decide)
  have he83 := f_expand' F 8 3
  have he84 := f_expand' F 8 4
  rw [h83, h86] at he83
  rw [h84, h86] at he84
  have hN8_uA : Yf x 4 1 * ⟪F.N 8, ViewA.uViewA x⟫ = (Yf x 4 2 - 1) * F.f 8 (x 0) := by
    rw [ViewA.uA_inner F 8]
    have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
    linear_combination (F.f 8 (x 0) - F.f 8 (x 1)) * ho4 - he84
  have hu0_neg : F.f 8 (x 0) - F.f 8 (x 1) < 0 := by
    have hmul : Yf x 4 1 * ⟪F.N 8, V012 x⟫ =
        (Gm x 0 0 - Gm x 0 1) * ((Yf x 4 2 - 1) * F.f 8 (x 0)) +
        ((Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1)) *
          (Yf x 4 1 * (F.f 8 (x 0) - F.f 8 (x 1))) := by
      rw [hV_decomp, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub 8 0 1]
      linear_combination (Gm x 0 0 - Gm x 0 1) * hN8_uA
    have hneg : Yf x 4 1 * ⟪F.N 8, V012 x⟫ < 0 := mul_neg_of_pos_of_neg hb_pos hf8
    have hnn : 0 ≤ (Gm x 0 0 - Gm x 0 1) * ((Yf x 4 2 - 1) * F.f 8 (x 0)) :=
      mul_nonneg hB.le (mul_nonneg_of_nonpos_of_nonpos (by linarith) h80.le)
    have hterm : ((Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1)) *
        (Yf x 4 1 * (F.f 8 (x 0) - F.f 8 (x 1))) < 0 := by linarith
    have hprod : Yf x 4 1 * (F.f 8 (x 0) - F.f 8 (x 1)) < 0 :=
      (mul_neg_iff.mp hterm).resolve_right (fun ⟨h, _⟩ => by linarith) |>.2
    exact (mul_neg_iff.mp hprod).resolve_right (fun ⟨h, _⟩ => by linarith) |>.2
  have h43_neg : Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1 <
      Yf x 3 1 * (Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 2 - 1) := by
    have h43 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    have he43 := f_expand' F 4 3
    have h40 : F.f 4 (x 0) = 0 := F.zero 4 0 (by decide)
    have h46 : F.f 4 (x 6) = 0 := F.zero 4 6 (by decide)
    rw [h40, h46] at he43
    have h42 : F.f 4 (x 2) - F.f 4 (x 1) = -omega4 x * (-F.f 4 (x 1)) := by
      have he44 := f_expand' F 4 4
      rw [F.zero 4 4 (by decide), h40, h46] at he44
      have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
      apply mul_left_cancel₀ hb_pos.ne'
      linear_combination -he44 + (-F.f 4 (x 1)) * ho4
    rw [h42] at he43
    have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
    have hmul : Yf x 4 1 * F.f 4 (x 3) =
        (-F.f 4 (x 1)) * (Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) -
          Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1)) := by
      linear_combination Yf x 4 1 * he43 - Yf x 3 1 * (-F.f 4 (x 1)) * ho4
    have hneg : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) - Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) < 0 := by
      have hprod : (-F.f 4 (x 1)) * (Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) -
          Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1)) < 0 := by
        rw [← hmul]; exact mul_neg_of_pos_of_neg hb_pos h43
      exact (mul_neg_iff.mp hprod).resolve_right (fun ⟨h, _⟩ => by linarith) |>.2
    linarith
  have hrel : (Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1) * (F.f 8 (x 0) - F.f 8 (x 1)) =
      (Yf x 3 1 * (Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 2 - 1)) * (-F.f 8 (x 1)) := by
    linear_combination -Yf x 4 1 * he83 + Yf x 3 1 * he84
  have hk8 : 0 < -F.f 8 (x 1) := neg_pos.mpr (F.neg 8 1 (by decide))
  have hstep1 : 0 < Yf x 3 1 * (Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 2 - 1) := by
    by_contra hle
    push Not at hle
    have h1 : (Yf x 3 1 * (Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 2 - 1)) * (-F.f 8 (x 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hk8.le
    rw [← hrel] at h1
    have h2 : 0 ≤ Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1 :=
      nonneg_of_mul_nonpos_left h1 hu0_neg
    linarith
  -- Step 2: `c - r > 0`
  have hcr : 0 < Yf x 4 2 - Yf x 3 2 := by
    have : Yf x 4 1 * (1 - Yf x 3 2) > Yf x 3 1 * (1 - Yf x 4 2) := by linarith
    have : Yf x 3 1 * (1 - Yf x 4 2) ≥ Yf x 4 1 * (1 - Yf x 4 2) :=
      mul_le_mul_of_nonneg_right hbq (by linarith)
    nlinarith
  linarith

private theorem x6_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v = 3 ∨ v = 4 ∨ v = 5) :
    0 < Yf x v 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE v
  rw [show Yf x v 2 = oblX6 x v by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := v) (by rcases hv with rfl | rfl | rfl <;> decide)

private theorem x2_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v = 3 ∨ v = 4 ∨ v = 5) :
    0 < Yf x v 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE v
  rw [show Yf x v 1 = oblX2 x v by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X2_pos (v := v) (by rcases hv with rfl | rfl | rfl <;> decide)

private theorem x0_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v = 3 ∨ v = 4 ∨ v = 5) :
    0 < Yf x v 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE v
  rw [show Yf x v 0 = oblX0 x v by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := v) (by rcases hv with rfl | rfl | rfl <;> decide)

/-! ### 1. A349 -/

theorem lpa_x4_x5 {x : Fin 7 → ℝ³} {s t : ℝ} (ht : 0 < t) (hst : 1 < s + t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h43 : LPA x (x 4 - x 3)) (h40 : LPA x (x 4 - x 0)) : LPA x (x 4 - x 5) := by
  have h3 := sub_eq_iff_eq_add'.mp hx3
  have e : t • (x 4 - x 5) = (x 4 - x 3) + (s + t - 1) • (x 4 - x 0) := by
    rw [h3]; module
  have h : LPA x (t • (x 4 - x 5)) := by
    rw [e]; exact LPv_add h43 (LPv_smul (by linarith) h40)
  have := LPv_smul (inv_pos.mpr ht) h
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

/-- **A349 (lex form).**  `z0 < z2`, decomposition, `1 < s + t`, `t > 0`; vertex 4 is not a local max of
`z4 > z5, z4 > z0, z4 > z3` (at least one fails), and `z5 > z2 ∨ z5 > z3` fails not both. -/
theorem a349_noTwoMax5 {x : Fin 7 → ℝ³} {s t : ℝ} (ht : 0 < t) (hst : 1 < s + t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h02 : LPA x (x 2 - x 0))
    (hA : ¬ LPA x (x 4 - x 5) ∨ ¬ LPA x (x 4 - x 0) ∨ ¬ LPA x (x 4 - x 3))
    (hB : ¬ LPA x (x 2 - x 5) ∨ ¬ LPA x (x 3 - x 5)) : G13NoTwoMax5 x := by
  have n0 : ¬ (LPA x (x 0 - x 4) ∧ LPA x (x 0 - x 2)) := fun h =>
    LPv_not_neg h02 (by rw [show -(x 2 - x 0) = x 0 - x 2 by abel]; exact h.2)
  have n4 : ¬ (LPA x (x 4 - x 3) ∧ LPA x (x 4 - x 0)) := fun h => by
    rcases hA with hA | hA | hA
    · exact hA (lpa_x4_x5 ht hst hx3 h.1 h.2)
    · exact hA h.2
    · exact hA h.1
  have n13 : ¬ (LPA x (x 2 - x 5) ∧ LPA x (x 3 - x 5)) := fun h => by
    rcases hB with hB | hB
    · exact hB h.1
    · exact hB h.2
  have t5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have c0 : (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) 0 = 0 := rfl
  have c1 : (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) 1 = 2 := rfl
  have c2 : (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) 2 = 5 := rfl
  have c3 : (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) 3 = 3 := rfl
  have c4 : (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) 4 = 4 := rfl
  have e0 : (0 : ZMod 5) - 1 = 4 := by decide
  have e1 : (1 : ZMod 5) - 1 = 0 := by decide
  have e2 : (2 : ZMod 5) - 1 = 1 := by decide
  have e3 : (3 : ZMod 5) - 1 = 2 := by decide
  have e4 : (4 : ZMod 5) - 1 = 3 := by decide
  have f0 : (0 : ZMod 5) + 1 = 1 := by decide
  have f1 : (1 : ZMod 5) + 1 = 2 := by decide
  have f2 : (2 : ZMod 5) + 1 = 3 := by decide
  have f3 : (3 : ZMod 5) + 1 = 4 := by decide
  have f4 : (4 : ZMod 5) + 1 = 0 := by decide
  intro i j hi hj
  rcases t5 i with rfl | rfl | rfl | rfl | rfl <;> rcases t5 j with rfl | rfl | rfl | rfl | rfl <;>
    simp only [c0, c1, c2, c3, c4, e0, e1, e2, e3, e4, f0, f1, f2, f3, f4] at hi hj ⊢ <;>
    first
    | decide
    | exact (n0 hi).elim | exact (n0 hj).elim
    | exact (n4 hi).elim | exact (n4 hj).elim
    | exact (n13 ⟨hi.2, hj.1⟩).elim | exact (n13 ⟨hj.2, hi.1⟩).elim

/-- **A349 (level-0 strict form).**  With strict level-0 inequalities the hypotheses of A349 give the lex
hypotheses.  (The weak form `z4 ≤ z5 ∨ ...` as written in A349 is NOT enough: a level-0 tie `z4 = z5` is
compatible with `LPA (x 4 - x 5)`, so the weak hypotheses only give `G13NoTwoMax5` modulo ties.) -/
theorem a349_noTwoMax5_strict {x : Fin 7 → ℝ³} {s t : ℝ} (ht : 0 < t) (hst : 1 < s + t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h02 : LPA x (x 2 - x 0))
    (hA : zA x 4 < zA x 5 ∨ zA x 4 < zA x 0 ∨ zA x 4 < zA x 3)
    (hB : zA x 2 < zA x 5 ∨ zA x 3 < zA x 5) : G13NoTwoMax5 x := by
  have key : ∀ i j : Fin 7, zA x i < zA x j → ¬ LPA x (x i - x j) := by
    intro i j h hl
    have := LPv_nonneg hl
    unfold zA at h
    rw [inner_sub_left] at this
    linarith
  refine a349_noTwoMax5 ht hst hx3 h02 ?_ ?_
  · rcases hA with h | h | h
    · exact Or.inl (key _ _ h)
    · exact Or.inr (Or.inl (key _ _ h))
    · exact Or.inr (Or.inr (key _ _ h))
  · rcases hB with h | h
    · exact Or.inl (fun hl => by
        have := LPv_nonneg hl; unfold zA at h; rw [inner_sub_left] at this; linarith)
    · exact Or.inr (fun hl => by
        have := LPv_nonneg hl; unfold zA at h; rw [inner_sub_left] at this; linarith)

/-! ### 2. A347 -/

/-- `K := f (a + b - 1) - c (d + e - 1) < 0` (`= f * n_2.(x4 - x0) / (-f_2(x1))`). -/
theorem a347_K_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) - Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1) < 0 ∧
    (-F.f 2 (x 1)) * (Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) - Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1)) =
      Yf x 5 2 * F.f 2 (x 4) := by
  have h24 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have h20 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
  have h22 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
  have h25 : F.f 2 (x 5) = 0 := F.zero 2 5 (by decide)
  have he4 := f_expand' F 2 4
  have he5 := f_expand' F 2 5
  rw [h20, h22] at he4
  rw [h25, h20, h22] at he5
  have hf5 : 0 < Yf x 5 2 := x6_pos F 5 (by simp)
  have hcomb : Yf x 5 2 * (F.f 2 (x 4) - F.f 2 (x 1)) =
      (-F.f 2 (x 1)) * (Yf x 5 2 * (Yf x 4 0 + Yf x 4 1) - Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1)) := by
    linear_combination Yf x 5 2 * he4 - Yf x 4 2 * he5
  have hmul : (-F.f 2 (x 1)) * (Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) - Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1)) =
      Yf x 5 2 * F.f 2 (x 4) := by
    linarith
  refine ⟨?_, hmul⟩
  have hk2 : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  have hprod : (-F.f 2 (x 1)) * (Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) - Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1)) < 0 := by
    rw [hmul]; exact mul_neg_of_pos_of_neg hf5 h24
  exact (mul_neg_iff.mp hprod).resolve_right (fun ⟨h, _⟩ => by linarith) |>.2

/-- **A347 [ID-H54]** (exact form): `f * (h5 - h4) = -K + f * (c - f) * (mu - o5)`,
`K = f (a + b - 1) - c (d + e - 1)` (`K < 0`, `a347_K_neg`; `K = f * n_2.(x4-x0) / (-f_2 x1)`, so
`-K` is `-n_2.(x4 - x0)` up to the positive normalization of `n_2`). -/
theorem a347_id_h54 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : M22_012 x ≠ 0) :
    Yf x 5 2 * (h012 x 5 - h012 x 4) =
      -(Yf x 5 2 * (Yf x 4 0 + Yf x 4 1 - 1) - Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1)) +
        Yf x 5 2 * (Yf x 4 2 - Yf x 5 2) * (mu012 x - omega5 x) := by
  have hf := x6_pos F 5 (by simp)
  have ho5 : omega5 x = (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by
    have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
    have hob5 := Minimality.T24.TailCerts.frameY_eq_obl hE 5
    simp [omega5, Yf, hob5]
  rw [h012_eq F hM 5, h012_eq F hM 4, ho5]
  field_simp
  ring

/-- `h5 < 1 ↔ o5 < mu` (given `f > 0`): `h5 - 1 = f (o5 - mu)`. -/
theorem a347_h5_lt_one_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : M22_012 x ≠ 0) :
    h012 x 5 < 1 ↔ omega5 x < mu012 x := by
  have hf := x6_pos F 5 (by simp)
  have ho5 : omega5 x = (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by
    have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
    have hob5 := Minimality.T24.TailCerts.frameY_eq_obl hE 5
    simp [omega5, Yf, hob5]
  rw [h012_eq F hM 5, ho5, div_lt_iff₀ hf]
  constructor <;> intro h <;> nlinarith

/-- **A347 corollary:** `h5 < h4 ∧ c ≥ f ∧ mu ≥ o5 → False`; hence `h5 < h4 ∧ h5 < 1 → c < f`. -/
theorem a347_cor {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : M22_012 x ≠ 0)
    (h51 : h012 x 5 < 1) (h54 : h012 x 5 < h012 x 4) : Yf x 4 2 < Yf x 5 2 := by
  have hf := x6_pos F 5 (by simp)
  have hid := a347_id_h54 F hM
  have hK := (a347_K_neg F).1
  have hmo : 0 < mu012 x - omega5 x := by linarith [(a347_h5_lt_one_iff F hM).mp h51]
  by_contra hcf
  push Not at hcf
  have : 0 ≤ Yf x 5 2 * (Yf x 4 2 - Yf x 5 2) * (mu012 x - omega5 x) :=
    mul_nonneg (mul_nonneg hf.le (by linarith)) hmo.le
  nlinarith [mul_pos hf (sub_pos.mpr h54)]

/-! ### 3. A348 section 2: m3 (disjunct 7 of `LC012Fail`) -/

/-- The residual of the m3 chain: the two `S5_num ≥ 0` (`h5 ≥ 1`) subcases of A348 section 2
(Quad 1 branch 1 and Quad 5 branch 2 of m3 with `1 ≤ h3`). -/
def M3S5Resid (x : Fin 7 → ℝ³) : Prop :=
  1 ≤ h012 x 3 ∧ h012 x 3 < h012 x 5 ∧ h012 x 3 < h012 x 4

/-- Pure-real core of the m3 chain. -/
theorem m3_pure {a b c d e f s t mu h2 h3 h4 h5 h6 : ℝ}
    (hh4 : h4 = a + b - c * mu) (hh5 : h5 = d + e - f * mu) (hh2 : h2 = 1) (hh6 : h6 = -mu)
    (hmu : 0 ≤ mu) (hf : 0 < f) (hab : 0 < a + b) (hs : 0 < s) (hst : 1 < s + t)
    (hL : h3 - 1 = s * (h4 - 1) + t * (h5 - 1)) (hc : c ≤ 1) (hfc : f < c)
    (hK : f * (a + b - 1) - c * (d + e - 1) < 0)
    (hA : h3 < 1 → h3 < h4 → False)
    (hq : ((h2 < h5 ∧ h3 < h5 ∧ h3 < h4 ∧ h2 < h4) ∨ (h5 < h2 ∧ h5 < h3 ∧ h4 < h3 ∧ h4 < h2)) ∨
      ((h2 < h5 ∧ h3 < h5 ∧ h3 < h6 ∧ h2 < h6) ∨ (h5 < h2 ∧ h5 < h3 ∧ h6 < h3 ∧ h6 < h2)) ∨
      ((h2 < h5 ∧ h4 < h5 ∧ h4 < h6 ∧ h2 < h6) ∨ (h5 < h2 ∧ h5 < h4 ∧ h6 < h4 ∧ h6 < h2)) ∨
      ((h2 < h3 ∧ h4 < h3 ∧ h4 < h6 ∧ h2 < h6) ∨ (h3 < h2 ∧ h3 < h4 ∧ h6 < h4 ∧ h6 < h2)) ∨
      ((h5 < h3 ∧ h4 < h3 ∧ h4 < h6 ∧ h5 < h6) ∨ (h3 < h5 ∧ h3 < h4 ∧ h6 < h4 ∧ h6 < h5))) :
    1 ≤ h3 ∧ h3 < h5 ∧ h3 < h4 := by
  subst hh2 hh6
  have kill5 : h5 < 1 → h5 < h4 → False := by
    intro h51 h54
    have hid : f * (h5 - h4) = -(f * (a + b - 1) - c * (d + e - 1)) +
        (c - f) * (f * mu - (d + e - 1)) := by
      rw [hh4, hh5]; ring
    have hpos : 0 < (c - f) * (f * mu - (d + e - 1)) :=
      mul_pos (by linarith) (by rw [hh5] at h51; linarith)
    nlinarith [mul_pos hf (sub_pos.mpr h54)]
  have kill3 : h5 < 1 → h5 < h3 → False := by
    intro h51 h53
    by_cases h54 : h5 < h4
    · exact kill5 h51 h54
    · push Not at h54
      nlinarith [mul_pos (by linarith : 0 < s + t - 1) (by linarith : 0 < 1 - h5),
        mul_nonneg hs.le (sub_nonneg.mpr h54)]
  have fin : h3 < h4 → h3 < h5 → 1 ≤ h3 ∧ h3 < h5 ∧ h3 < h4 := by
    intro h34 h35
    by_cases h31 : h3 < 1
    · exact (hA h31 h34).elim
    · exact ⟨not_lt.mp h31, h35, h34⟩
  rcases hq with (q | q) | (q | q) | (q | q) | (q | q) | (q | q)
  · exact fin q.2.2.1 q.2.1
  · exact (kill3 q.1 q.2.1).elim
  · linarith [q.2.2.2, q.2.2.1]
  · exact (kill3 q.1 q.2.1).elim
  · linarith [q.2.2.2]
  · exact (kill5 q.1 q.2.1).elim
  · linarith [q.2.2.2]
  · exact (hA q.1 q.2.1).elim
  · nlinarith [q.2.2.1, mul_nonneg hmu (sub_nonneg.mpr hc)]
  · exact fin q.2.1 q.1

/-- **A348 section 2 (m3).**  On `BoxL3` (`0 < N4.V`) with `N8.V < 0`, `N7`-free, `b ≤ q`, `f ≤ r`: each of the
five quads of the m3 disjunct of `LC012Fail` forces `c > 1`, except the two `h5 ≥ 1` subcases (`M3S5Resid`).
(The quads are as in `lc012Fail_iff`, 7th disjunct, with `h = h012 x`.) -/
theorem a348_m3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbq : Yf x 4 1 ≤ Yf x 3 1) (hfr : Yf x 5 2 ≤ Yf x 3 2) (hO : OB1 x)
    (hf4 : 0 < ⟪F.N 4, V012 x⟫) (hf8 : ⟪F.N 8, V012 x⟫ < 0)
    (hq : let h := h012 x
      (((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 4 ∧ h 2 < h 4) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 2)) ∨
       ((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 2)) ∨
       ((h 2 < h 5 ∧ h 4 < h 5 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2)) ∨
       ((h 2 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 3 < h 2 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2)) ∨
       ((h 5 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 5 < h 6) ∨ (h 3 < h 5 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 5)))) :
    1 < Yf x 4 2 ∨ M3S5Resid x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hc, hres⟩ := hcon
  obtain ⟨_hA, _hB, hM22, hmu⟩ := v012_pos_of_ob1 F hO
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM22
  have hMne : M22_012 x ≠ 0 := hMpos.ne'
  have hmu_nn : 0 ≤ mu012 x := by rw [mu012_eq]; exact hmu
  have hrc := a341_r_lt_c F hbq hO hf4 hf8 hc
  obtain ⟨h0, h2, h6⟩ := h012_026 F hMne
  have hL := h012_L F hMne hx3
  have hpa := x0_pos F 4 (by simp)
  have hpb := ViewA.b4_pos F
  have hf := x6_pos F 5 (by simp)
  have hK := (a347_K_neg F).1
  have hres' : ¬ (1 ≤ h012 x 3 ∧ h012 x 3 < h012 x 5 ∧ h012 x 3 < h012 x 4) := hres
  apply hres'
  refine m3_pure (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2) (d := Yf x 5 0) (e := Yf x 5 1)
    (f := Yf x 5 2) (s := s) (t := t) (mu := mu012 x) (h2 := h012 x 2) (h3 := h012 x 3)
    (h4 := h012 x 4) (h5 := h012 x 5) (h6 := h012 x 6)
    (h012_eq F hMne 4) (h012_eq F hMne 5) h2 h6 hmu_nn hf (by linarith) hs hst
    (by rw [h2] at hL; linarith) hc (by linarith) hK ?_ hq
  intro h31 h34
  have := a341_g1_c_gt_one F ht hx3 hbq hO hf4 hf8 h31 h34
  linarith

/-! ### 4. A348 section 1: generic `BoxL1b` -/

/-- Pure-real core of `N8.V < 0` on `BoxL1`: `(A, B)` in the cone spanned by the endpoint vectors
`(p, O3)` and `(O4, b)`, where `N8` evaluates to `(r - 1) f8(x2) < 0` and `(c - 1) f8(x0) < 0`. -/
theorem n8_pure {u0 u2 k p q r a b c A B : ℝ} (h80 : u0 - k < 0) (h82 : u2 - k < 0)
    (hp3 : p * u0 + q * u2 = (1 - r) * k) (hp4 : a * u0 + b * u2 = (1 - c) * k)
    (hr : 1 < r) (hc : 1 < c) (hA : 0 < A) (hB : 0 < B)
    (h7 : B * p ≤ A * (q + r - 1)) (h4 : A * b ≤ B * (a + c - 1))
    (hD : p * b < (q + r - 1) * (a + c - 1)) : A * u0 + B * u2 < 0 := by
  have hE1 : p * u0 + (q + r - 1) * u2 < 0 := by
    have : p * u0 + (q + r - 1) * u2 = (r - 1) * (u2 - k) := by linear_combination hp3
    rw [this]; exact mul_neg_of_pos_of_neg (by linarith) h82
  have hE2 : (a + c - 1) * u0 + b * u2 < 0 := by
    have : (a + c - 1) * u0 + b * u2 = (c - 1) * (u0 - k) := by linear_combination hp4
    rw [this]; exact mul_neg_of_pos_of_neg (by linarith) h80
  have hid : ((q + r - 1) * (a + c - 1) - p * b) * (A * u0 + B * u2) =
      (B * (a + c - 1) - A * b) * (p * u0 + (q + r - 1) * u2) +
        (A * (q + r - 1) - p * B) * ((a + c - 1) * u0 + b * u2) := by ring
  have c1 : 0 ≤ B * (a + c - 1) - A * b := by linarith
  have c2 : 0 ≤ A * (q + r - 1) - p * B := by linarith
  have hD' : 0 < (q + r - 1) * (a + c - 1) - p * b := by linarith
  have hrhs : (B * (a + c - 1) - A * b) * (p * u0 + (q + r - 1) * u2) +
        (A * (q + r - 1) - p * B) * ((a + c - 1) * u0 + b * u2) < 0 := by
    rcases c1.lt_or_eq with c1' | c1'
    · nlinarith [mul_nonneg c2 (neg_nonneg.mpr hE2.le)]
    · rcases c2.lt_or_eq with c2' | c2'
      · nlinarith
      · exfalso
        have e1 : B * (a + c - 1) = A * b := by linarith
        have e2 : A * (q + r - 1) = p * B := by linarith
        have : ((q + r - 1) * (a + c - 1) - p * b) * (A * B) = 0 := by
          linear_combination A * (q + r - 1) * e1 + A * b * e2
        have hAB : 0 < A * B := mul_pos hA hB
        have := mul_pos hD' hAB
        linarith
  by_contra hge
  push Not at hge
  have := mul_nonneg hD'.le hge
  linarith

/-- On `BoxL1` (with `OB1`, `CbarIn`), `r > 1` and `c > 1` force `N8.V012 < 0`
(endpoint identities `O3 * N8.(p/O3, 1, 0) = (r - 1) f8(x2)`, `O4 * N8.(O4/b ...)`, see `n8_pure`). -/
theorem a348_n8_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (hC : Minimality.T24.CbarIn x) (hL1 : BoxL1 x F) (hr : 1 < Yf x 3 2) (hc : 1 < Yf x 4 2) :
    ⟪F.N 8, V012 x⟫ < 0 := by
  obtain ⟨hA, hB, hM22, hmu⟩ := v012_pos_of_ob1 F hO
  have hb := ViewA.b4_pos F
  have hp := x0_pos F 3 (by simp)
  have hk8 : 0 < -F.f 8 (x 1) := neg_pos.mpr (F.neg 8 1 (by decide))
  have h80 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have h82 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
  have h83 : F.f 8 (x 3) = 0 := F.zero 8 3 (by decide)
  have h84 : F.f 8 (x 4) = 0 := F.zero 8 4 (by decide)
  have h86 : F.f 8 (x 6) = 0 := F.zero 8 6 (by decide)
  have he83 := f_expand' F 8 3
  have he84 := f_expand' F 8 4
  rw [h83, h86] at he83
  rw [h84, h86] at he84
  have hN8 : ⟪F.N 8, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) * (F.f 8 (x 0) - F.f 8 (x 1)) +
      (Gm x 0 0 - Gm x 0 1) * (F.f 8 (x 2) - F.f 8 (x 1)) := by
    rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 8 0 1, F.inner_sub 8 2 1]
  have hN4 := n4_v012_eq F
  have hN7 := n7_v012_eq F
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have h4' : (Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1) ≤ 0 := by
    have := hL1.1; rw [hN4] at this
    exact nonpos_of_mul_nonpos_right this hk4
  have h7' : (Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1) ≤ 0 := by
    have := hL1.2; rw [hN7] at this
    exact nonpos_of_mul_nonpos_right this hk7
  have ho3 := omega3_mul_p F
  have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
  have hD : Yf x 3 0 * Yf x 4 1 < (Yf x 3 1 + Yf x 3 2 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) := by
    have h34 := omega34_gt_one hC
    rw [← ho3, ← ho4]
    nlinarith [mul_pos hp hb]
  rw [hN8]
  refine n8_pure (k := -F.f 8 (x 1)) (p := Yf x 3 0) (q := Yf x 3 1) (r := Yf x 3 2)
    (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2) (by linarith) (by linarith)
    (by linarith) (by linarith) hr hc hA hB ?_ ?_ hD
  · rw [← ho3]; nlinarith [mul_le_mul_of_nonneg_right h7' hp.le]
  · rw [← ho4]; nlinarith [mul_le_mul_of_nonneg_right h4' hb.le]

/-- The named residual of generic `BoxL1b`: the Disjunct-6 subcase `c < f`. -/
def BoxL1bD6Resid (x : Fin 7 → ℝ³) : Prop := Yf x 4 2 < Yf x 5 2

/-- **A348 section 1.**  `BoxL1b ∧ ¬LC012Tie ∧ LC012Fail` forces `c < f` (`BoxL1bD6Resid`), i.e. it is empty when
`f ≤ c`. -/
theorem a348_boxL1b {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x) (hL1b : BoxL1b x F) (hnT : ¬ LC012Tie x F)
    (hF : LC012Fail x F) : BoxL1bD6Resid x := by
  obtain ⟨hL1, hnot⟩ := hL1b
  obtain ⟨_hA, _hB, hM22, hmu⟩ := v012_pos_of_ob1 F hO
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM22
  have hMne : M22_012 x ≠ 0 := hMpos.ne'
  have hmu_nn : 0 ≤ mu012 x := by rw [mu012_eq]; exact hmu
  obtain ⟨h0, h2, h6⟩ := h012_026 F hMne
  have hL := h012_L F hMne hx3
  have hpa := x0_pos F 4 (by simp)
  have hpb := ViewA.b4_pos F
  have hpc := x6_pos F 4 (by simp)
  have hpp := x0_pos F 3 (by simp)
  have hpq := x2_pos F 3 (by simp)
  have hpr := x6_pos F 3 (by simp)
  have hf := x6_pos F 5 (by simp)
  have hh3 := h012_eq F hMne 3
  have hh4 := h012_eq F hMne 4
  have hh5 := h012_eq F hMne 5
  -- Step 1: `h4 < 1`
  have h4lt : h012 x 4 < 1 := by
    by_cases hab : Yf x 4 0 + Yf x 4 1 ≤ 1
    · have hle : h012 x 4 ≤ 1 := by rw [hh4]; nlinarith [mul_nonneg hmu_nn hpc.le]
      refine lt_of_le_of_ne hle (fun heq => hnT ?_)
      rw [lc012Tie_iff x F]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨4, by simp, 2, by simp, by decide, by rw [heq, h2]⟩))))
    · have hpq1 : Yf x 3 0 + Yf x 3 1 ≤ 1 := by
        by_contra hh
        exact hnot ⟨by linarith, by linarith⟩
      have hh3le : h012 x 3 ≤ 1 := by rw [hh3]; nlinarith [mul_nonneg hmu_nn hpr.le]
      have hid := (a341_id_h34 F ht hx3).2
      by_contra hge
      push Not at hge
      have e : Yf x 4 2 * (h012 x 3 - 1) - Yf x 3 2 * (h012 x 4 - 1) =
          Yf x 4 2 * (Yf x 3 0 + Yf x 3 1 - 1) - Yf x 3 2 * (Yf x 4 0 + Yf x 4 1 - 1) := by
        rw [hh3, hh4]; ring
      nlinarith [mul_nonneg hpr.le (sub_nonneg.mpr hge), mul_nonneg hpc.le (sub_nonneg.mpr hh3le)]
  have hr1 : h012 x 3 < h012 x 6 → 1 < Yf x 3 2 := by
    intro h
    rw [hh3, h6] at h
    by_contra hr
    push Not at hr
    nlinarith [mul_nonneg hmu_nn (sub_nonneg.mpr hr)]
  have hc1 : h012 x 4 < h012 x 6 → 1 < Yf x 4 2 := by
    intro h
    rw [hh4, h6] at h
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hmu_nn (sub_nonneg.mpr hc)]
  have hN8 : ∀ h : h012 x 3 < h012 x 6 ∧ h012 x 4 < h012 x 6, ⟪F.N 8, V012 x⟫ < 0 := fun h =>
    a348_n8_neg F hO hC hL1 (hr1 h.1) (hc1 h.2)
  have hc54 : h012 x 5 < 1 → h012 x 5 < h012 x 3 → Yf x 4 2 < Yf x 5 2 := by
    intro h51 h53
    refine a347_cor F hMne h51 ?_
    by_contra h54
    push Not at h54
    nlinarith [mul_pos (by linarith : 0 < s + t - 1) (by linarith : 0 < 1 - h012 x 5),
      mul_nonneg hs.le (sub_nonneg.mpr h54)]
  show Yf x 4 2 < Yf x 5 2
  rw [lc012Fail_iff x F] at hF
  rcases hF with h | h | h | h | h | h | h | h
  · exact False.elim (not_lt.mpr hL1.1 h.2.1)
  · exact False.elim (not_lt.mpr hL1.2 h.2.2.2.1)
  · exact False.elim (not_lt.mpr hL1.2 h.2.2.2.1)
  · exact False.elim (not_lt.mpr hL1.1 h.2.1)
  · obtain ⟨_, _, _, _, hN8p, hq⟩ := h
    rcases hq with q | q
    · linarith [q.2.2.2]
    · exact absurd (hN8 ⟨q.2.1, q.2.2.1⟩) (not_lt.mpr hN8p.le)
  · obtain ⟨_, _, _, _, hN8p, hq⟩ := h
    rcases hq with (g | g) | (g | g) | (g | g)
    · exact a347_cor F hMne (by linarith [g.2.2.2]) g.2.2.2
    · exact absurd (hN8 ⟨g.2.1, g.2.2.1⟩) (not_lt.mpr hN8p.le)
    · linarith [g.2.2.2]
    · exact hc54 (by linarith [g.1]) g.2.1
    · linarith [g.2.2.2]
    · exact absurd (hN8 ⟨g.2.1, g.2.2.1⟩) (not_lt.mpr hN8p.le)
  · exact False.elim (not_lt.mpr hL1.1 h.2.1)
  · exact False.elim (not_lt.mpr hL1.2 h.2.2.2.1)
