module

public import Minimality.W7Circle
public import Minimality.ChainTails13
public import Minimality.Circle012Lex
public import Minimality.L8T3

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Minimality.SweepIds

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.W7Circle

variable {x : Fin 7 → ℝ³}

/-! ### 1. [ID-W7-0], [ID-W7-02], [ID-W7-06] -/

private theorem w7_inner_g (x : Fin 7 → ℝ³) (u : ℝ³) (t : ℝ) :
    ⟪u, w7 x t⟫ = ⟪u, x 0 - x 1⟫ + t * ⟪u, x 2 - x 1⟫ + (omega3 x - t) * ⟪u, x 6 - x 1⟫ := by
  simp [w7, inner_add_right, real_inner_smul_right]

private theorem z0_g (x : Fin 7 → ℝ³) (t : ℝ) :
    ⟪x 0 - x 1, w7 x t⟫ = Gm x 0 0 + t * Gm x 0 1 + (omega3 x - t) * Gm x 0 2 := by
  rw [w7_inner_g]
  simp only [Gm, frameGram, Matrix.of_apply, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem z2_g (x : Fin 7 → ℝ³) (t : ℝ) :
    ⟪x 2 - x 1, w7 x t⟫ = Gm x 0 1 + t * Gm x 1 1 + (omega3 x - t) * Gm x 1 2 := by
  have hs01 : Gm x 1 0 = Gm x 0 1 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 1) 0).symm
  rw [w7_inner_g]
  change Gm x 1 0 + t * Gm x 1 1 + (omega3 x - t) * Gm x 1 2 = _
  rw [hs01]

private theorem z6_g (x : Fin 7 → ℝ³) (t : ℝ) :
    ⟪x 6 - x 1, w7 x t⟫ = Gm x 0 2 + t * Gm x 1 2 + (omega3 x - t) * Gm x 2 2 := by
  have hs02 : Gm x 2 0 = Gm x 0 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 2) 0).symm
  have hs12 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Gm_symm x) 2) 1).symm
  rw [w7_inner_g]
  change Gm x 2 0 + t * Gm x 2 1 + (omega3 x - t) * Gm x 2 2 = _
  rw [hs02, hs12]

/-- `[ID-W7-0]`, homogeneous (no `g00 = 1`):
`o3 * z0(t) = (o3 - t) * (g00 + o3 g02) + t * (g00 + o3 g01)`. -/
theorem id_w7_0 (x : Fin 7 → ℝ³) (t : ℝ) :
    omega3 x * ⟪x 0 - x 1, w7 x t⟫ =
      (omega3 x - t) * (Gm x 0 0 + omega3 x * Gm x 0 2) + t * (Gm x 0 0 + omega3 x * Gm x 0 1) := by
  rw [z0_g]; ring

/-- `[ID-W7-02]`: `o3 * (z0 - z2) = (o3 - t) * ((g00 + o3 g02) - g01 - o3 g12)
  + t * ((g00 - g01) - o3 (g11 - g01))`. -/
theorem id_w7_02 (x : Fin 7 → ℝ³) (t : ℝ) :
    omega3 x * (⟪x 0 - x 1, w7 x t⟫ - ⟪x 2 - x 1, w7 x t⟫) =
      (omega3 x - t) * ((Gm x 0 0 + omega3 x * Gm x 0 2) - Gm x 0 1 - omega3 x * Gm x 1 2) +
      t * ((Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1)) := by
  rw [z0_g, z2_g]; ring

/-- `[ID-W7-06]`: `o3 * (z0 - z6) = t * ((g00 + o3 g01) - g02 - o3 g12)
  + (o3 - t) * ((g00 - g02) - o3 (g22 - g02))`. -/
theorem id_w7_06 (x : Fin 7 → ℝ³) (t : ℝ) :
    omega3 x * (⟪x 0 - x 1, w7 x t⟫ - ⟪x 6 - x 1, w7 x t⟫) =
      t * ((Gm x 0 0 + omega3 x * Gm x 0 1) - Gm x 0 2 - omega3 x * Gm x 1 2) +
      (omega3 x - t) * ((Gm x 0 0 - Gm x 0 2) - omega3 x * (Gm x 2 2 - Gm x 0 2)) := by
  rw [z0_g, z6_g]; ring

theorem w7_z0_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hL2 : BoxL2 x F) (hR2 : BoxR2 x F) (hO : OB1 x) (hC : CbarIn x) {t : ℝ}
    (ht0 : 0 ≤ t) (htk : t ≤ omega3 x) : 0 < ⟪x 0 - x 1, w7 x t⟫ := by
  have hk := hC.1
  have hL := ChainTails13.a342_box_pd_L F hL2 hO hC
  have hR := ChainTails13.a342_box_pd_R F hR2 hO hC
  have h := id_w7_0 x t
  have : 0 < omega3 x * ⟪x 0 - x 1, w7 x t⟫ := by
    rw [h]
    rcases ht0.eq_or_lt with h0 | h0
    · subst h0; nlinarith
    · nlinarith [mul_pos h0 hL, mul_nonneg (sub_nonneg.mpr htk) hR.le]
  exact pos_of_mul_pos_right this hk.le

theorem w7_z02_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hL2 : BoxL2 x F) (hR2 : BoxR2 x F) (hO : OB1 x) (hC : CbarIn x) {t : ℝ}
    (ht0 : 0 ≤ t) (htk : t ≤ omega3 x) : ⟪x 2 - x 1, w7 x t⟫ < ⟪x 0 - x 1, w7 x t⟫ := by
  have hk := hC.1
  have hR := ChainTails13.a342_box_pd_R F hR2 hO hC
  have hs1 : 0 < (Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1) :=
    sub_pos.mpr ((boxL2_iff_omega3 F hO hC).mp hL2)
  have hg01 : Gm x 0 1 ≤ 0 := hO.1
  have hg12 : Gm x 1 2 ≤ 0 := hO.2.2
  have h4 : 0 ≤ -Gm x 0 1 - omega3 x * Gm x 1 2 := by nlinarith
  have hg02 : Gm x 0 2 ≤ 0 := hO.2.1
  have hA : 0 < (Gm x 0 0 + omega3 x * Gm x 0 2) - Gm x 0 1 - omega3 x * Gm x 1 2 := by
    nlinarith
  have : 0 < omega3 x * (⟪x 0 - x 1, w7 x t⟫ - ⟪x 2 - x 1, w7 x t⟫) := by
    rw [id_w7_02]
    rcases ht0.eq_or_lt with h0 | h0
    · subst h0; nlinarith
    · nlinarith [mul_pos h0 hs1, mul_nonneg (sub_nonneg.mpr htk) hA.le]
  have := pos_of_mul_pos_right this hk.le
  linarith

theorem w7_z06_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hL2 : BoxL2 x F) (hR2 : BoxR2 x F) (hO : OB1 x) (hC : CbarIn x) {t : ℝ}
    (ht0 : 0 ≤ t) (htk : t ≤ omega3 x) : ⟪x 6 - x 1, w7 x t⟫ < ⟪x 0 - x 1, w7 x t⟫ := by
  have hk := hC.1
  have hL := ChainTails13.a342_box_pd_L F hL2 hO hC
  have hs2 : 0 < (Gm x 0 0 - Gm x 0 2) - omega3 x * (Gm x 2 2 - Gm x 0 2) :=
    sub_pos.mpr ((boxR2_iff_omega3 F hO hC).mp hR2)
  have hg02 : Gm x 0 2 ≤ 0 := hO.2.1
  have hg12 : Gm x 1 2 ≤ 0 := hO.2.2
  have hg01 : Gm x 0 1 ≤ 0 := hO.1
  have hA : 0 < (Gm x 0 0 + omega3 x * Gm x 0 1) - Gm x 0 2 - omega3 x * Gm x 1 2 := by
    nlinarith
  have : 0 < omega3 x * (⟪x 0 - x 1, w7 x t⟫ - ⟪x 6 - x 1, w7 x t⟫) := by
    rw [id_w7_06]
    rcases (sub_nonneg.mpr htk).eq_or_lt with h0 | h0
    · have : t = omega3 x := by linarith
      subst this; nlinarith
    · nlinarith [mul_pos h0 hs2, mul_nonneg ht0 hA.le]
  have := pos_of_mul_pos_right this hk.le
  linarith

/-! ### 2. Rational midpoint -/

theorem w7_mid {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Yf x 3 0 • w7 x ((t6 x + t8 x) / 2) =
      (x 3 - x 1) - (1 / 2 : ℝ) • ((x 2 - x 1) + (x 6 - x 1)) := by
  have h : w7 x ((t6 x + t8 x) / 2) = (1 / 2 : ℝ) • (w7 x (t6 x) + w7 x (t8 x)) := by
    unfold w7; module
  rw [h, smul_comm, smul_add, ← x3_sub_x2 F, ← x3_sub_x6 F]
  module

/-- Frame-coordinate form: `p w7(mid) = p (x0-x1) + (q - 1/2) (x2-x1) + (r - 1/2) (x6-x1)`. -/
theorem w7_mid_frame {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Yf x 3 0 • w7 x ((t6 x + t8 x) / 2) =
      Yf x 3 0 • (x 0 - x 1) + (Yf x 3 1 - 1 / 2) • (x 2 - x 1) +
        (Yf x 3 2 - 1 / 2) • (x 6 - x 1) := by
  rw [w7_mid F, frame_vec F 3]; module

/-! ### 3. The 5-cycle criterion on `0 4 6 2 5` -/

/-- Positions `0,1,2,3,4` of the cycle are `x0, x4, x6, x2, x5`. -/
theorem cyc5_criterion (f : ZMod 5 → ℝ) (hinj : Function.Injective f)
    (h02 : f 3 < f 0) (h06 : f 2 < f 0) (U1 : f 2 < f 1) (U2 : f 3 < f 4)
    (U3 : f 1 < f 0 ∨ f 4 < f 0) : IsCyclicUnimodal f := by
  refine isCyclicUnimodal_of_atMostOne (by norm_num) hinj fun i j hi hj => ?_
  have e1 : ((0 : ZMod 5) - 1) = 4 := by decide
  have e2 : ((1 : ZMod 5) - 1) = 0 := by decide
  have e3 : ((2 : ZMod 5) - 1) = 1 := by decide
  have e4 : ((3 : ZMod 5) - 1) = 2 := by decide
  have e5 : ((4 : ZMod 5) - 1) = 3 := by decide
  have e6 : ((0 : ZMod 5) + 1) = 1 := by decide
  have e7 : ((1 : ZMod 5) + 1) = 2 := by decide
  have e8 : ((2 : ZMod 5) + 1) = 3 := by decide
  have e9 : ((3 : ZMod 5) + 1) = 4 := by decide
  have e10 : ((4 : ZMod 5) + 1) = 0 := by decide
  have hc : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  rcases hc i with rfl | rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl | rfl <;>
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] at hi hj <;>
    first | rfl | (exfalso; rcases U3 with u | u <;> linarith [hi.1, hi.2, hj.1, hj.2])

/-! ### 4. The sweep dichotomy -/

theorem sweep_dichotomy (A B o lv : ℝ) (ho : 0 < o) (hol : o < lv) (hV : A * lv + B < 0) :
    (0 < A * o + B → A < 0 ∧ 0 < B ∧ o < -B / A ∧ -B / A < lv ∧ A * (-B / A) + B = 0) ∧
    (A * o + B ≤ 0 → ∀ l, o < l → l < lv → A * l + B < 0) := by
  constructor
  · intro hD
    have hA : A < 0 := by
      by_contra hA; push Not at hA
      nlinarith [mul_nonneg hA (sub_nonneg.mpr hol.le)]
    have hB : 0 < B := by nlinarith
    refine ⟨hA, hB, ?_, ?_, ?_⟩
    · rw [lt_div_iff_of_neg hA]; linarith
    · rw [div_lt_iff_of_neg hA]; linarith
    · have hA0 : A ≠ 0 := hA.ne
      field_simp; ring
  · intro hD l h1 h2
    by_cases hA : 0 ≤ A
    · nlinarith [mul_nonneg hA (sub_nonneg.mpr h2.le)]
    · push Not at hA
      nlinarith

/-- Heights on the circle `w(lam) = lam E0 + E1`. -/
noncomputable def HhC (x : Fin 7 → ℝ³) (i : Fin 7) (lam : ℝ) : ℝ :=
  ⟪x i - x 1, lam • (x 0 - x 1) + (x 2 - x 1)⟫

theorem HhC_diff_affine (x : Fin 7 → ℝ³) (lam : ℝ) :
    HhC x 3 lam - HhC x 4 lam =
      ⟪x 3 - x 4, x 0 - x 1⟫ * lam + ⟪x 3 - x 4, x 2 - x 1⟫ := by
  unfold HhC
  rw [← inner_sub_left, show x 3 - x 1 - (x 4 - x 1) = x 3 - x 4 by abel, inner_add_right,
    real_inner_smul_right]
  ring

theorem sweep_dichotomy_Hh (x : Fin 7 → ℝ³) {o lv : ℝ} (ho : 0 < o) (hol : o < lv)
    (hV : HhC x 3 lv < HhC x 4 lv) :
    (HhC x 4 o < HhC x 3 o →
      ⟪x 3 - x 4, x 0 - x 1⟫ < 0 ∧ 0 < ⟪x 3 - x 4, x 2 - x 1⟫ ∧
      ∃ lT, o < lT ∧ lT < lv ∧ HhC x 3 lT = HhC x 4 lT) ∧
    (HhC x 3 o ≤ HhC x 4 o → ∀ l, o < l → l < lv → HhC x 3 l < HhC x 4 l) := by
  have key := sweep_dichotomy ⟪x 3 - x 4, x 0 - x 1⟫ ⟪x 3 - x 4, x 2 - x 1⟫ o lv ho hol
    (by have := HhC_diff_affine x lv; linarith)
  constructor
  · intro h
    obtain ⟨hA, hB, h1, h2, h3⟩ := key.1 (by have := HhC_diff_affine x o; linarith)
    refine ⟨hA, hB, -⟪x 3 - x 4, x 2 - x 1⟫ / ⟪x 3 - x 4, x 0 - x 1⟫, h1, h2, ?_⟩
    have := HhC_diff_affine x (-⟪x 3 - x 4, x 2 - x 1⟫ / ⟪x 3 - x 4, x 0 - x 1⟫)
    linarith
  · intro h l h1 h2
    have := key.2 (by have := HhC_diff_affine x o; linarith) l h1 h2
    have := HhC_diff_affine x l
    linarith

/-! ### 5. Facet signs on circle 012 -/

private theorem emb_eq' (x : Fin 7 → ℝ³) (v : Fin 3 → ℝ) :
    emb (frameE x 1 0 2 6) v = v 0 • (x 0 - x 1) + v 1 • (x 2 - x 1) + v 2 • (x 6 - x 1) := by
  ext k
  simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private theorem N_emb_w (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (lam : ℝ) :
    ⟪F.N k, emb (frameE x 1 0 2 6) (w012 lam 0)⟫ =
      lam * (F.f k (x 0) - F.f k (x 1)) + (F.f k (x 2) - F.f k (x 1)) := by
  rw [emb_eq']
  simp [w012, inner_add_right, real_inner_smul_right, F.inner_sub]

private theorem f_exp (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (i : Fin 7) :
    F.f k (x i) - F.f k (x 1) =
      Yf x i 0 * (F.f k (x 0) - F.f k (x 1)) + Yf x i 1 * (F.f k (x 2) - F.f k (x 1)) +
        Yf x i 2 * (F.f k (x 6) - F.f k (x 1)) := by
  rw [← F.inner_sub k i 1, frame_vec F i, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub k 0 1, F.inner_sub k 2 1, F.inner_sub k 6 1]

/-- 236 (facet 7) is down on `lam > 1 / omega3` (in particular on `[o4, lam_V]`). -/
theorem w012_fac7_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {lam : ℝ}
    (hlam : omega4 x ≤ lam) : ⟪F.N 7, emb (frameE x 1 0 2 6) (w012 lam 0)⟫ < 0 := by
  rw [w012_fac7_eq]
  have h1 := w012_window_nonempty hC
  have h3 := hC.1
  have : 1 < lam * omega3 x := by
    rw [div_lt_iff₀ h3] at h1; nlinarith
  have hk : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  nlinarith

/-- 046 (facet 4) has the sign of `lam - o4`. -/
theorem w012_fac4_sign {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (lam : ℝ) :
    (0 < ⟪F.N 4, emb (frameE x 1 0 2 6) (w012 lam 0)⟫ ↔ omega4 x < lam) ∧
    (⟪F.N 4, emb (frameE x 1 0 2 6) (w012 lam 0)⟫ = 0 ↔ lam = omega4 x) := by
  have hk : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  rw [w012_fac4_eq]
  constructor
  · constructor
    · intro h; by_contra hc; push Not at hc; nlinarith
    · intro h; nlinarith
  · constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · linarith
      · linarith
    · intro h; rw [h]; ring

private theorem c4_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 4 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 4
  rw [show Yf x 4 2 = oblX6 x 4 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 4) (by decide)

/-- 0345 (facet 3) is up on `lam >= o4`; exact value at `o4`:
`b4 * N3.w(o4) = c4 * (-f_3(x6))` (the hand text's `c (-f_4(x5))` is in another normalisation). -/
theorem w012_fac3_at_o4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Yf x 4 1 * ⟪F.N 3, emb (frameE x 1 0 2 6) (w012 (omega4 x) 0)⟫ =
      Yf x 4 2 * (-F.f 3 (x 6)) := by
  rw [N_emb_w]
  have h4 := f_exp F 3 4
  have z4 : F.f 3 (x 4) = 0 := F.zero 3 4 (by decide)
  have z0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have ho4 := ViewA.omega4_mul_b F
  change omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 at ho4
  rw [z4, z0] at h4
  rw [z0]
  linear_combination (-1) * h4 + (-(F.f 3 (x 1))) * ho4 * (-1) * (-1)

theorem w012_fac3_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {lam : ℝ}
    (hlam : omega4 x ≤ lam) : 0 < ⟪F.N 3, emb (frameE x 1 0 2 6) (w012 lam 0)⟫ := by
  have hb := ViewA.b4_pos F
  have hc := c4_pos F
  have h6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have h1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have z0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have hat := w012_fac3_at_o4 F
  have hpos : 0 < ⟪F.N 3, emb (frameE x 1 0 2 6) (w012 (omega4 x) 0)⟫ := by
    have : 0 < Yf x 4 1 * ⟪F.N 3, emb (frameE x 1 0 2 6) (w012 (omega4 x) 0)⟫ := by
      rw [hat]; exact mul_pos hc (by linarith)
    exact pos_of_mul_pos_right this hb.le
  rw [N_emb_w] at hpos ⊢
  rw [z0] at hpos ⊢
  nlinarith

end Minimality.SweepIds
