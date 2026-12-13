module

public import Minimality.ChainTails12
public import Minimality.Circle012Lex

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# ViewA: base direction `u0 = omega4 E0 + E1` facings, and heights at `V012`
-/

namespace Minimality.ViewA

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.Frame
  Minimality.T24.TailCerts Minimality.TailK2Close Minimality.FootView012 Minimality.FootView012b
  Minimality.CoverOB1 Minimality.T24.Corner Minimality.RimCell

/-- base direction of view A. -/
noncomputable def uViewA (x : Fin 7 → ℝ³) : ℝ³ := omega4 x • (x 0 - x 1) + (x 2 - x 1)
/-- first tilt `v1 = -E0 + omega4 E1`. -/
noncomputable def v1A (x : Fin 7 → ℝ³) : ℝ³ := -(x 0 - x 1) + omega4 x • (x 2 - x 1)
/-- second tilt `v2 = E2`. -/
noncomputable def v2A (x : Fin 7 → ℝ³) : ℝ³ := x 6 - x 1

private theorem f_expand {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) - F.f t (x 1) =
      frameY x 1 0 2 6 i 0 * (F.f t (x 0) - F.f t (x 1)) +
      frameY x 1 0 2 6 i 1 * (F.f t (x 2) - F.f t (x 1)) +
      frameY x 1 0 2 6 i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have hE := frameE_det_ne_of_fac F
  have hx : x i - x 1 =
      frameY x 1 0 2 6 i 0 • (x 0 - x 1) + frameY x 1 0 2 6 i 1 • (x 2 - x 1) +
      frameY x 1 0 2 6 i 2 • (x 6 - x 1) := by
    have hx_emb : emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) = x i - x 1 := by
      ext k
      simp only [emb, frameY, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hE),
        Matrix.one_mulVec, PiLp.sub_apply]
    have e : emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) =
        frameY x 1 0 2 6 i 0 • (x 0 - x 1) + frameY x 1 0 2 6 i 1 • (x 2 - x 1) +
        frameY x 1 0 2 6 i 2 • (x 6 - x 1) := by
      ext k
      simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [← e]; exact hx_emb.symm
  have hL : F.f t (x i) - F.f t (x 1) = ⟪F.N t, x i - x 1⟫ := F.inner_sub t i 1 |>.symm
  rw [hL, hx, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right, F.inner_sub t 0 1, F.inner_sub t 2 1, F.inner_sub t 6 1]

private theorem z {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7)
    (hi : i ∈ s0x_S24 t) : F.f t (x i) = 0 := F.zero t i hi

private theorem ng {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7)
    (hi : i ∉ s0x_S24 t) : F.f t (x i) < 0 := F.neg t i hi

/-- `b = Yf x 4 1 = X2(4) > 0`. -/
theorem b4_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < frameY x 1 0 2 6 4 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 4
  rw [show frameY x 1 0 2 6 4 1 = oblX2 x 4 by simp [hob]]
  exact (Minimality.T24.M4.type24OfFac F).X2_pos (v := 4) (by decide)

/-- `omega4 * b = a + c - 1`. -/
theorem omega4_mul_b {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    omega4 x * frameY x 1 0 2 6 4 1 = frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 - 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 4
  have hb := (b4_pos F).ne'
  have ho4 : omega4 x = (frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 - 1) / frameY x 1 0 2 6 4 1 := by
    simp [omega4, hob]
  rw [ho4]; field_simp

/-- Inner products with `uViewA`, `v1A`, `v2A` in terms of the facet functional. -/
theorem uA_inner {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, uViewA x⟫ = omega4 x * (F.f t (x 0) - F.f t (x 1)) + (F.f t (x 2) - F.f t (x 1)) := by
  simp [uViewA, inner_add_right, real_inner_smul_right, F.inner_sub]

theorem v1A_inner {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, v1A x⟫ = -(F.f t (x 0) - F.f t (x 1)) + omega4 x * (F.f t (x 2) - F.f t (x 1)) := by
  simp [v1A, inner_add_right, real_inner_smul_right, F.inner_sub, inner_neg_right]

theorem v2A_inner {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, v2A x⟫ = F.f t (x 6) - F.f t (x 1) := by
  simp [v2A, F.inner_sub]

/-- Target 1: `u0 = (x4 - x0 - c (x6 - x0)) / b` (vector form). -/
theorem uA_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    frameY x 1 0 2 6 4 1 • uViewA x = (x 4 - x 0) - frameY x 1 0 2 6 4 2 • (x 6 - x 0) := by
  have hE := frameE_det_ne_of_fac F
  have hx_emb : emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 4) = x 4 - x 1 := by
    ext k
    simp only [emb, frameY, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hE),
      Matrix.one_mulVec, PiLp.sub_apply]
  have e : emb (frameE x 1 0 2 6) (frameY x 1 0 2 6 4) =
      frameY x 1 0 2 6 4 0 • (x 0 - x 1) + frameY x 1 0 2 6 4 1 • (x 2 - x 1) +
      frameY x 1 0 2 6 4 2 • (x 6 - x 1) := by
    ext k
    simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [e] at hx_emb
  have hω := omega4_mul_b F
  have : frameY x 1 0 2 6 4 1 • uViewA x =
      (omega4 x * frameY x 1 0 2 6 4 1) • (x 0 - x 1) + frameY x 1 0 2 6 4 1 • (x 2 - x 1) := by
    simp only [uViewA, smul_add, smul_smul]; rw [mul_comm (frameY x 1 0 2 6 4 1)]
  rw [this, hω]
  have h1 : x 4 - x 0 - frameY x 1 0 2 6 4 2 • (x 6 - x 0) =
      (x 4 - x 1) - (x 0 - x 1) - frameY x 1 0 2 6 4 2 • ((x 6 - x 1) - (x 0 - x 1)) := by
    simp
  rw [h1, ← hx_emb]
  module

/-- **Target 1 (generic facing identity)**: `b * <N_t, u0> = [f_t(x4) - f_t(x0)] - c [f_t(x6) - f_t(x0)]`,
`b = Yf x 4 1`, `c = Yf x 4 2`, `f_t = F.f t`, `N_t = F.N t`. -/
theorem facing_identity {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    frameY x 1 0 2 6 4 1 * ⟪F.N t, uViewA x⟫ =
      (F.f t (x 4) - F.f t (x 0)) - frameY x 1 0 2 6 4 2 * (F.f t (x 6) - F.f t (x 0)) := by
  rw [uA_inner]
  have hω := omega4_mul_b F
  have hexp := f_expand F t 4
  linear_combination (F.f t (x 0) - F.f t (x 1)) * hω - hexp

/-- `f4 x2 - f4 x1 = omega4 * f4 x1`. -/
theorem f4_relA {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    F.f 4 (x 2) - F.f 4 (x 1) = omega4 x * F.f 4 (x 1) := by
  have hb := (b4_pos F).ne'
  have hω := omega4_mul_b F
  have hexp := f_expand F 4 4
  rw [z F 4 0 (by decide), z F 4 4 (by decide), z F 4 6 (by decide)] at hexp
  apply mul_left_cancel₀ hb
  linear_combination (-(F.f 4 (x 1))) * hω - hexp

/-! ### Target 2: per-facet consequences. Facets: 0 {0,1,2}, 1 {0,1,6}, 2 {0,2,5}, 3 {0,3,4,5},
4 {0,4,6}, 5 {1,2,6}, 6 {2,3,5}, 7 {2,3,6}, 8 {3,4,6}. -/

theorem N0_u0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, uViewA x⟫ = 0 := by
  rw [uA_inner, z F 0 0 (by decide), z F 0 1 (by decide), z F 0 2 (by decide)]; ring

/-- level 2: `<N0, E2> = f0(x6) < 0` (the report's `-1` is this up to positive scaling). -/
theorem N0_v2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 0, v2A x⟫ = F.f 0 (x 6) ∧ F.f 0 (x 6) < 0 := by
  rw [v2A_inner, z F 0 1 (by decide)]
  exact ⟨by ring, ng F 0 6 (by decide)⟩

theorem N1_u0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 1, uViewA x⟫ = F.f 1 (x 2) ∧ F.f 1 (x 2) < 0 := by
  rw [uA_inner, z F 1 0 (by decide), z F 1 1 (by decide)]
  exact ⟨by ring, ng F 1 2 (by decide)⟩

theorem N2_u0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 2, uViewA x⟫ = (omega4 x + 1) * (-F.f 2 (x 1)) ∧ 0 < -F.f 2 (x 1) := by
  rw [uA_inner, z F 2 0 (by decide), z F 2 2 (by decide)]
  exact ⟨by ring, by linarith [ng F 2 1 (by decide)]⟩

theorem N2_u0_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hω : -1 < omega4 x) :
    0 < ⟪F.N 2, uViewA x⟫ := by
  rw [(N2_u0 F).1]; exact mul_pos (by linarith) (N2_u0 F).2

theorem N3_u0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    frameY x 1 0 2 6 4 1 * ⟪F.N 3, uViewA x⟫ = -(frameY x 1 0 2 6 4 2 * F.f 3 (x 6)) := by
  rw [facing_identity, z F 3 4 (by decide), z F 3 0 (by decide)]; ring

theorem N4_u0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, uViewA x⟫ = 0 := by
  rw [uA_inner, z F 4 0 (by decide)]
  linear_combination f4_relA F

/-- `<N4, v1> = f4(x1) (1 + omega4^2)`, negative; (normalised `-b (1 + omega4^2)` in the report). -/
theorem N4_v1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 4, v1A x⟫ = F.f 4 (x 1) * (1 + omega4 x ^ 2) ∧ ⟪F.N 4, v1A x⟫ < 0 := by
  have h := f4_relA F
  have hn := ng F 4 1 (by decide)
  have e : ⟪F.N 4, v1A x⟫ = F.f 4 (x 1) * (1 + omega4 x ^ 2) := by
    rw [v1A_inner, z F 4 0 (by decide), h]; ring
  refine ⟨e, ?_⟩
  rw [e]; exact mul_neg_of_neg_of_pos hn (by positivity)

theorem N5_u0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, uViewA x⟫ = omega4 x * F.f 5 (x 0) ∧ F.f 5 (x 0) < 0 := by
  rw [uA_inner, z F 5 1 (by decide), z F 5 2 (by decide)]
  exact ⟨by ring, ng F 5 0 (by decide)⟩

theorem N7_u0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    frameY x 1 0 2 6 4 1 * ⟪F.N 7, uViewA x⟫ =
      F.f 7 (x 4) + (frameY x 1 0 2 6 4 2 - 1) * F.f 7 (x 0) := by
  rw [facing_identity, z F 7 6 (by decide)]; ring

theorem N8_u0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    frameY x 1 0 2 6 4 1 * ⟪F.N 8, uViewA x⟫ = (frameY x 1 0 2 6 4 2 - 1) * F.f 8 (x 0) := by
  rw [facing_identity, z F 8 4 (by decide), z F 8 6 (by decide)]; ring

theorem N6_u0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    frameY x 1 0 2 6 4 1 * ⟪F.N 6, uViewA x⟫ =
      F.f 6 (x 4) + (frameY x 1 0 2 6 4 2 - 1) * F.f 6 (x 0) -
        frameY x 1 0 2 6 4 2 * F.f 6 (x 6) := by
  rw [facing_identity]; ring

/-! ### Target 3: heights at `V012` (A = g11 - g01, B = g00 - g01, Delta = M22_012 = g00 g11 - g01^2) -/

private theorem Gm_inner (x : Fin 7 → ℝ³) (i j : Fin 3) :
    Gm x i j = ⟪x (![0, 2, 6] i) - x 1, x (![0, 2, 6] j) - x 1⟫ := by
  simp [Gm, frameGram]

private theorem Gm_comm (x : Fin 7 → ℝ³) (i j : Fin 3) : Gm x i j = Gm x j i := by
  simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) j) i)

/-- `<E0, V012> = Delta`, `<E1, V012> = Delta`, `<E2, V012> = Theta = A g02 + B g12`. -/
theorem V012_inner_E (x : Fin 7 → ℝ³) :
    ⟪x 0 - x 1, V012 x⟫ = Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ∧
    ⟪x 2 - x 1, V012 x⟫ = Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ∧
    ⟪x 6 - x 1, V012 x⟫ =
      (Gm x 1 1 - Gm x 0 1) * Gm x 0 2 + (Gm x 0 0 - Gm x 0 1) * Gm x 1 2 := by
  have g00 := Gm_inner x 0 0
  have g01 := Gm_inner x 0 1
  have g02 := Gm_inner x 0 2
  have g11 := Gm_inner x 1 1
  have g12 := Gm_inner x 1 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at g00 g01 g02 g11 g12
  have hV : ∀ w : ℝ³, ⟪w, V012 x⟫ =
      (Gm x 1 1 - Gm x 0 1) * ⟪w, x 0 - x 1⟫ + (Gm x 0 0 - Gm x 0 1) * ⟪w, x 2 - x 1⟫ := by
    intro w; rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have c01 := Gm_comm x 1 0
  have h10 : ⟪x 2 - x 1, x 0 - x 1⟫ = Gm x 0 1 := by rw [real_inner_comm, g01]
  have h20 : ⟪x 6 - x 1, x 0 - x 1⟫ = Gm x 0 2 := by rw [real_inner_comm, g02]
  have h21 : ⟪x 6 - x 1, x 2 - x 1⟫ = Gm x 1 2 := by rw [real_inner_comm, g12]
  refine ⟨?_, ?_, ?_⟩
  · rw [hV, ← g00, ← g01]; ring
  · rw [hV, h10, ← g11]; ring
  · rw [hV, h20, h21]

/-- Heights in frame coordinates: `Delta * h_i = Delta * (Y_i0 + Y_i1) + Theta * Y_i2`. -/
theorem h012_frame {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hM : M22_012 x ≠ 0) (i : Fin 7) :
    M22_012 x * h012 x i =
      M22_012 x * (Yf x i 0 + Yf x i 1) +
        ((Gm x 1 1 - Gm x 0 1) * Gm x 0 2 + (Gm x 0 0 - Gm x 0 1) * Gm x 1 2) * Yf x i 2 := by
  have hM' : Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ≠ 0 := by rw [← M22_012_eq]; exact hM
  rw [h012_eq F hM i, mu012_eq, M22_012_eq]
  field_simp
  ring

/-- `Theta <= 0` under OB1. -/
theorem theta_nonpos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    (Gm x 1 1 - Gm x 0 1) * Gm x 0 2 + (Gm x 0 0 - Gm x 0 1) * Gm x 1 2 ≤ 0 := by
  obtain ⟨hA, hB, _, _⟩ := v012_pos_of_ob1 F hO
  have h02 : Gm x 0 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.1
  have h12 : Gm x 1 2 ≤ 0 := by simpa [Gm, frameGram] using hO.2.2
  nlinarith [mul_nonneg hA.le (neg_nonneg.mpr h02), mul_nonneg hB.le (neg_nonneg.mpr h12)]

/-- Under OB1, `h012 x 2 < h012 x 6` is impossible (indeed `h012 x 6 <= 0 < 1 = h012 x 2`). -/
theorem not_h2_lt_h6 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    ¬ h012 x 2 < h012 x 6 := by
  obtain ⟨_, _, hM, hmu⟩ := v012_pos_of_ob1 F hO
  have hM' : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM.ne'
  have h := h012_026 F hM'
  have : 0 ≤ mu012 x := by rw [mu012_eq]; exact hmu
  intro hlt
  rw [h.2.1, h.2.2] at hlt
  linarith

end Minimality.ViewA
