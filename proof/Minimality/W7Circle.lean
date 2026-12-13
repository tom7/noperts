module

public import Minimality.G13Carbon
public import Minimality.ViewP

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Minimality.W7Circle

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.G13Carbon

/-! ### Group 1: M3S5Resid is empty -/

theorem m3_resid_false {h3 h4 h5 s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hL : h3 - 1 = s * (h4 - 1) + t * (h5 - 1)) (h31 : 1 ≤ h3) (h35 : h3 < h5) (h34 : h3 < h4) :
    False := by
  by_cases h45 : h4 ≤ h5
  · nlinarith [mul_pos (by linarith : 0 < s + t - 1) (by linarith : 0 < h4 - 1),
      mul_nonneg ht.le (sub_nonneg.mpr h45)]
  · push Not at h45
    nlinarith [mul_pos (by linarith : 0 < s + t - 1) (by linarith : 0 < h5 - 1),
      mul_nonneg hs.le (sub_nonneg.mpr h45.le)]

theorem a348_m3_noResid {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hst : 1 < s + t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hO : OB1 x) : ¬ M3S5Resid x := by
  rintro ⟨h31, h35, h34⟩
  obtain ⟨_hA, _hB, hM22, _hmu⟩ := v012_pos_of_ob1 F hO
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM22
  obtain ⟨_h0, h2, _h6⟩ := h012_026 F hMpos.ne'
  have hL := h012_L F hMpos.ne' hx3
  rw [h2] at hL
  exact m3_resid_false hs ht hst hL h31 h35 h34

theorem a348_m3_c_gt_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hst : 1 < s + t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbq : Yf x 4 1 ≤ Yf x 3 1) (hfr : Yf x 5 2 ≤ Yf x 3 2) (hO : OB1 x)
    (hf4 : 0 < ⟪F.N 4, V012 x⟫) (hf8 : ⟪F.N 8, V012 x⟫ < 0)
    (hq : let h := h012 x
      (((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 4 ∧ h 2 < h 4) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 2)) ∨
       ((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 2)) ∨
       ((h 2 < h 5 ∧ h 4 < h 5 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2)) ∨
       ((h 2 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 3 < h 2 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2)) ∨
       ((h 5 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 5 < h 6) ∨ (h 3 < h 5 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 5)))) :
    1 < Yf x 4 2 :=
  (a348_m3 F hs ht hst hx3 hbq hfr hO hf4 hf8 hq).resolve_right
    (a348_m3_noResid F hs ht hst hx3 hO)

/-! ### Group 2: the 236-circle line -/

/-- The 236-circle line `E0 + t E1 + (o3 - t) E2`. -/
noncomputable def w7 (x : Fin 7 → ℝ³) (t : ℝ) : ℝ³ :=
  (x 0 - x 1) + t • (x 2 - x 1) + (omega3 x - t) • (x 6 - x 1)

noncomputable def t4 (x : Fin 7 → ℝ³) : ℝ := (1 + omega3 x) / (1 + omega4 x)
noncomputable def t2 (x : Fin 7 → ℝ³) : ℝ := (omega3 x * omega5 x - 1) / (1 + omega5 x)
noncomputable def t6 (x : Fin 7 → ℝ³) : ℝ := (Yf x 3 1 - 1) / Yf x 3 0
noncomputable def t8 (x : Fin 7 → ℝ³) : ℝ := Yf x 3 1 / Yf x 3 0

private theorem f_expand {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) :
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

theorem frame_vec {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (i : Fin 7) :
    x i - x 1 = Yf x i 0 • (x 0 - x 1) + Yf x i 1 • (x 2 - x 1) + Yf x i 2 • (x 6 - x 1) := by
  have hE := frameE_det_ne_of_fac F
  have hi := frame_eq x 1 0 2 6 hE i
  have h1 := congrArg (· - x 1) hi
  simp only [add_sub_cancel_left] at h1
  rw [h1]
  ext k
  simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Yf]
  ring

private theorem p3_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

theorem omega3_mul_p' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    omega3 x * Yf x 3 0 = Yf x 3 1 + Yf x 3 2 - 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  have hp := (p3_pos F).ne'
  have ho3 : omega3 x = (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by simp [omega3, Yf, hob]
  rw [ho3]; field_simp

private theorem f5_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 5
  rw [show Yf x 5 2 = oblX6 x 5 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)

private theorem omega5_mul_f {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    omega5 x * Yf x 5 2 = Yf x 5 0 + Yf x 5 1 - 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 5
  have hf := (f5_pos F).ne'
  have ho5 : omega5 x = (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by simp [omega5, Yf, hob]
  rw [ho5]; field_simp

private theorem f7_01 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    F.f 7 (x 0) - F.f 7 (x 1) = -omega3 x * (-F.f 7 (x 1)) := by
  have h3 := f_expand F 7 3
  have h73 : F.f 7 (x 3) = 0 := F.zero 7 3 (by decide)
  have h72 : F.f 7 (x 2) = 0 := F.zero 7 2 (by decide)
  have h76 : F.f 7 (x 6) = 0 := F.zero 7 6 (by decide)
  rw [h73, h72, h76] at h3
  have hp := (p3_pos F).ne'
  have ho3 := omega3_mul_p' F
  apply mul_left_cancel₀ hp
  linear_combination -h3 + (-F.f 7 (x 1)) * ho3

private theorem f4_21 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    F.f 4 (x 2) - F.f 4 (x 1) = -omega4 x * (-F.f 4 (x 1)) := by
  have h4 := f_expand F 4 4
  have h44 : F.f 4 (x 4) = 0 := F.zero 4 4 (by decide)
  have h40 : F.f 4 (x 0) = 0 := F.zero 4 0 (by decide)
  have h46 : F.f 4 (x 6) = 0 := F.zero 4 6 (by decide)
  rw [h44, h40, h46] at h4
  have hb := (ViewA.b4_pos F).ne'
  have ho4 := ViewA.omega4_mul_b F
  change omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 at ho4
  apply mul_left_cancel₀ hb
  linear_combination -h4 + (-F.f 4 (x 1)) * ho4

private theorem f2_61 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    F.f 2 (x 6) - F.f 2 (x 1) = -omega5 x * (-F.f 2 (x 1)) := by
  have h5 := f_expand F 2 5
  have h25 : F.f 2 (x 5) = 0 := F.zero 2 5 (by decide)
  have h20 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
  have h22 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
  rw [h25, h20, h22] at h5
  have hf := (f5_pos F).ne'
  have ho5 := omega5_mul_f F
  apply mul_left_cancel₀ hf
  linear_combination -h5 + (-F.f 2 (x 1)) * ho5

private theorem w7_inner {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (t : ℝ) :
    ⟪F.N k, w7 x t⟫ =
      (F.f k (x 0) - F.f k (x 1)) + t * (F.f k (x 2) - F.f k (x 1)) +
      (omega3 x - t) * (F.f k (x 6) - F.f k (x 1)) := by
  simp [w7, inner_add_right, real_inner_smul_right, F.inner_sub]

/-- (a) -/
theorem w7_f7 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : ⟪F.N 7, w7 x t⟫ = 0 := by
  rw [w7_inner, f7_01 F, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
  ring

theorem w7_f0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) :
    ⟪F.N 0, w7 x t⟫ = (omega3 x - t) * F.f 0 (x 6) := by
  rw [w7_inner, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
  ring

theorem w7_f1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) :
    ⟪F.N 1, w7 x t⟫ = t * F.f 1 (x 2) := by
  rw [w7_inner, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
  ring

theorem w7_f5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) :
    ⟪F.N 5, w7 x t⟫ = F.f 5 (x 0) := by
  rw [w7_inner, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
  ring

theorem w7_f4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) :
    ⟪F.N 4, w7 x t⟫ = (-F.f 4 (x 1)) * (1 + omega3 x - t * (1 + omega4 x)) := by
  rw [w7_inner, f4_21 F, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
  ring

theorem w7_f2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) :
    ⟪F.N 2, w7 x t⟫ = (-F.f 2 (x 1)) * (1 - omega3 x * omega5 x + t * (1 + omega5 x)) := by
  rw [w7_inner, F.zero 2 0 (by decide), F.zero 2 2 (by decide), f2_61 F]
  ring

/-- (b) uViewP is a positive multiple of w7 at t4. -/
theorem uViewP_eq_w7 {x : Fin 7 → ℝ³} (hC : CbarIn x) :
    uViewP x = (1 + omega4 x) • w7 x (t4 x) := by
  have h4 : (0 : ℝ) < 1 + omega4 x := by linarith [hC.2.1]
  have hne : (1 + omega4 x) ≠ 0 := h4.ne'
  simp only [uViewP, w7, t4, smul_add, smul_smul]
  have e1 : (1 + omega4 x) * ((1 + omega3 x) / (1 + omega4 x)) = 1 + omega3 x := by
    field_simp
  have e2 : (1 + omega4 x) * (omega3 x - (1 + omega3 x) / (1 + omega4 x)) =
      omega3 x * omega4 x - 1 := by
    field_simp; ring
  rw [e1, e2]

theorem w7_f4_t4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    ⟪F.N 4, w7 x (t4 x)⟫ = 0 := by
  have h4 : (0 : ℝ) < 1 + omega4 x := by linarith [hC.2.1]
  rw [w7_f4]; unfold t4; field_simp; ring

theorem w7_f2_t2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    ⟪F.N 2, w7 x (t2 x)⟫ = 0 := by
  have h5 : (0 : ℝ) < 1 + omega5 x := by linarith [hC.2.2.1]
  rw [w7_f2]; unfold t2; field_simp; ring

theorem x3_sub_x2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    x 3 - x 2 = Yf x 3 0 • w7 x (t6 x) := by
  have hp := (p3_pos F).ne'
  have hv := frame_vec F 3
  have h2 : x 2 - x 1 = (1 : ℝ) • (x 2 - x 1) := (one_smul ℝ _).symm
  have ho := omega3_mul_p' F
  have e : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
  rw [e, hv]
  simp only [w7, t6, smul_add, smul_smul]
  have c1 : Yf x 3 0 * ((Yf x 3 1 - 1) / Yf x 3 0) = Yf x 3 1 - 1 := by field_simp
  have c2 : Yf x 3 0 * (omega3 x - (Yf x 3 1 - 1) / Yf x 3 0) = Yf x 3 2 := by
    field_simp; linear_combination ho
  rw [c1, c2]
  module

theorem x3_sub_x6 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    x 3 - x 6 = Yf x 3 0 • w7 x (t8 x) := by
  have hp := (p3_pos F).ne'
  have hv := frame_vec F 3
  have ho := omega3_mul_p' F
  have e : x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
  rw [e, hv]
  simp only [w7, t8, smul_add, smul_smul]
  have c1 : Yf x 3 0 * (Yf x 3 1 / Yf x 3 0) = Yf x 3 1 := by field_simp
  have c2 : Yf x 3 0 * (omega3 x - Yf x 3 1 / Yf x 3 0) = Yf x 3 2 - 1 := by
    field_simp; linear_combination ho
  rw [c1, c2]
  module

/-- (c) -/
theorem t2_sub_t4 {x : Fin 7 → ℝ³} (hC : CbarIn x) :
    t2 x - t4 x = Delta24 x / ((1 + omega4 x) * (1 + omega5 x)) := by
  have h4 : (0 : ℝ) < 1 + omega4 x := by linarith [hC.2.1]
  have h5 : (0 : ℝ) < 1 + omega5 x := by linarith [hC.2.2.1]
  unfold t2 t4 Delta24
  field_simp
  ring

theorem t8_sub_t6 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    t8 x - t6 x = 1 / Yf x 3 0 := by
  have hp := (p3_pos F).ne'
  unfold t8 t6; field_simp; ring

theorem t4_pos {x : Fin 7 → ℝ³} (hC : CbarIn x) : 0 < t4 x := by
  have h4 : (0 : ℝ) < 1 + omega4 x := by linarith [hC.2.1]
  unfold t4; exact div_pos (by linarith [hC.1]) h4

theorem t2_lt_o3 {x : Fin 7 → ℝ³} (hC : CbarIn x) : t2 x < omega3 x := by
  have h5 : (0 : ℝ) < 1 + omega5 x := by linarith [hC.2.2.1]
  have := hC.1
  have := hC.2.2.1
  unfold t2; rw [div_lt_iff₀ h5]; nlinarith

theorem t4_le_t2 {x : Fin 7 → ℝ³} (hC : CbarIn x) : t4 x ≤ t2 x := by
  have h4 : (0 : ℝ) < 1 + omega4 x := by linarith [hC.2.1]
  have h5 : (0 : ℝ) < 1 + omega5 x := by linarith [hC.2.2.1]
  have := t2_sub_t4 hC
  have : 0 ≤ Delta24 x / ((1 + omega4 x) * (1 + omega5 x)) :=
    div_nonneg hC.2.2.2 (mul_pos h4 h5).le
  linarith

/-- (d) 012, 016, 126 are negative on `0 < t < o3`. -/
theorem w7_f0_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : t < omega3 x) :
    ⟪F.N 0, w7 x t⟫ < 0 := by
  rw [w7_f0]; exact mul_neg_of_pos_of_neg (by linarith) (F.neg 0 6 (by decide))

theorem w7_f1_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : 0 < t) :
    ⟪F.N 1, w7 x t⟫ < 0 := by
  rw [w7_f1]; exact mul_neg_of_pos_of_neg ht (F.neg 1 2 (by decide))

theorem w7_f5_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) :
    ⟪F.N 5, w7 x t⟫ < 0 := by
  rw [w7_f5]; exact F.neg 5 0 (by decide)

/-- 046 negative for `t > t4`. -/
theorem w7_f4_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {t : ℝ}
    (ht : t4 x < t) : ⟪F.N 4, w7 x t⟫ < 0 := by
  have h4 : (0 : ℝ) < 1 + omega4 x := by linarith [hC.2.1]
  have hk : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  rw [w7_f4]
  refine mul_neg_of_pos_of_neg hk ?_
  unfold t4 at ht
  rw [div_lt_iff₀ h4] at ht
  linarith

/-- 025 negative for `t < t2`. -/
theorem w7_f2_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {t : ℝ}
    (ht : t < t2 x) : ⟪F.N 2, w7 x t⟫ < 0 := by
  have h5 : (0 : ℝ) < 1 + omega5 x := by linarith [hC.2.2.1]
  have hk : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  rw [w7_f2]
  refine mul_neg_of_pos_of_neg hk ?_
  unfold t2 at ht
  rw [lt_div_iff₀ h5] at ht
  linarith

end Minimality.W7Circle
