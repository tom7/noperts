/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.ResidueRMerge

@[expose] public section

/-!
# ResidueRT146d: A301 Theorem 1 (`Psi` closer for `Phi < 0`) and narrowed Pieces 2 & 4

* **A301 Sharp `M02` Identity (`identity_M02_sharp`):**
  `g22 * M02 = g22 * g01 * g12 + (-g02) * (M00 + g12 ^ 2)`.
* **A301 Theorem 1 (`a301_thm1`):** under `PD`, `OB1`, `0 ≤ X_E1`, `0 < RZ05`, `0 < RZ06`,
  `H5 < 0`, `bU > 0`, `c < 1`, `d ≤ 1`, `uMax < v2 / v0`, and `PsiRhs ≤ PsiLhs`,
  `016` strictly faces the T146 view `b146` (`wv1 x b146 < 0`), even when `Phi < 0`.
* **Narrowed Pieces 2 & 4:** `TailResidueRAll2` and `R0WedgeE1Neg3`, replacing `Phi < 0` with
  `Phi < 0 ∧ ¬ PsiCond x (omega3 x) (omega4 x)`, with `RAll_of_2` and `R0WedgeE1Neg2_of_3`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace Matrix

namespace Minimality.ResidueRT146d

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24
  Minimality.TailK2Close Minimality.TailK2Wire Minimality.TailSplit
  Minimality.ResidueRWindow Minimality.T24.ResidueRows Minimality.RimCell
  Minimality.Frame Minimality.ResidueRT246 Minimality.TriView246
  Minimality.TriView246Tie Minimality.TriView146 Minimality.ResidueRT146b
  Minimality.ResidueRT146c Minimality.TailLam2Split Minimality.T24.Cell
  Minimality.TailR0E1Pos Minimality.TailResidueU47Lex Minimality.TailResidueRCell
  Minimality.T24.Corner Minimality.TailFlipFacet Minimality.TailQ45Rewire
  Minimality.ResidueRMerge Minimality.TailR0Wedge Minimality.TailR0Cells
  Minimality.TailR0Rows Minimality.TailCornerAP

variable {x : Fin 7 → ℝ³}

/-- Numerator of `u_0 = (e * v2 - f * v1) / (v1 * (1 - d) + e * v0)`. -/
noncomputable def u0Num (x : Fin 7 → ℝ³) (o3 o4 : ℝ) : ℝ :=
  Yf x 5 1 * v47_2 o3 o4 - Yf x 5 2 * v47_1 o3

/-- Denominator of `u_0 = (e * v2 - f * v1) / (v1 * (1 - d) + e * v0)`. -/
noncomputable def u0Den (x : Fin 7 → ℝ³) (o3 o4 : ℝ) : ℝ :=
  v47_1 o3 * (1 - Yf x 5 0) + Yf x 5 1 * v47_0 o4

/-- `u_max = (B + c - 1) / a`. -/
noncomputable def uMax (x : Fin 7 → ℝ³) : ℝ :=
  (Yf x 4 1 + Yf x 4 2 - 1) / Yf x 4 0

/-- Left-hand side of A301 `(Psi)`: `4 * a * u_0 * v_min(u_max)^2`. -/
noncomputable def psiLhs (x : Fin 7 → ℝ³) (o3 o4 : ℝ) : ℝ :=
  4 * Yf x 4 0 * (u0Num x o3 o4 / u0Den x o3 o4) *
    ((v47_2 o3 o4 - v47_0 o4 * uMax x) / v47_1 o3) ^ 2

/-- Right-hand side of A301 `(Psi)`: `((B + c - 1) - a * u_0) * (v_max(u_max) - v_min(u_max))^2`. -/
noncomputable def psiRhs (x : Fin 7 → ℝ³) (o3 o4 : ℝ) : ℝ :=
  ((Yf x 4 1 + Yf x 4 2 - 1) - Yf x 4 0 * (u0Num x o3 o4 / u0Den x o3 o4)) *
    (((1 - Yf x 5 0) * uMax x + Yf x 5 2) / Yf x 5 1 -
      (v47_2 o3 o4 - v47_0 o4 * uMax x) / v47_1 o3) ^ 2

/-- Combined A301 Theorem 1 hypothesis `(d ≤ 1, u_max < v2/v0, Psi >= 0)`. -/
noncomputable def PsiCond (x : Fin 7 → ℝ³) (o3 o4 : ℝ) : Prop :=
  Yf x 5 0 ≤ 1 ∧ uMax x < v47_2 o3 o4 / v47_0 o4 ∧ psiRhs x o3 o4 ≤ psiLhs x o3 o4

/-- **A301 sharp `M02` identity:** `g22 * M02 = g22 * g01 * g12 + (-g02) * (M00 + g12 ^ 2)`. -/
theorem identity_M02_sharp (x : Fin 7 → ℝ³) :
    g22 x * M02 x = g22 x * g01 x * g12 x + (-g02 x) * (M00 x + g12 x ^ 2) := by
  unfold M02 M00
  ring

/-- **A301 Theorem 1:** `016` strictly faces the T146 view `b` (`wv1 x b < 0`) under `PsiCond`. -/
theorem a301_thm1 {s t o3 o4 o5 : ℝ}
    (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (h : YCham x s t o3 o4 o5)
    (hXE1 : 0 ≤ X_E1 x) (hRZ05 : 0 < RZ05 x o3 o4) (hRZ06 : 0 < RZ06 x o3 o4)
    (hbU : 0 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 1 - 1) - Yf x 4 1 * (Yf x 5 0 + Yf x 5 2))
    (hPsi : PsiCond x o3 o4) (hc1 : Yf x 4 2 < 1)
    {b : ℝ³} (hb4 : ⟪x 4 - x 1, b⟫ = 0) (hb6 : ⟪x 6 - x 1, b⟫ = 0)
    (h0 : 0 < ⟪x 0 - x 1, b⟫) :
    wv1 x b < 0 := by
  obtain ⟨hd1, humax, hpsi⟩ := hPsi
  obtain ⟨hg11, hg22, hM00⟩ := gram26_pos F
  have hD : 0 < g00 x * M00 x + g01 x * M01 x + g02 x * M02 x := by
    have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
    have hE2 : 0 < (frameE x 1 0 2 6).det ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hE))
    have hdet : (frameE x 1 0 2 6).det ^ 2 =
        g00 x * M00 x + g01 x * M01 x + g02 x * M02 x := by
      have hGm : Matrix.of (CoverOB1.frameGram x 1 0 2 6) =
          Matrix.transpose (frameE x 1 0 2 6) * frameE x 1 0 2 6 := by
        ext i j
        simp only [CoverOB1.frameGram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_three, frameE]
        fin_cases i <;> fin_cases j <;>
          simp [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
            Real.norm_eq_abs, sq_abs, dotProduct, Fin.sum_univ_three] <;> ring
      have hdet' : (Matrix.of (CoverOB1.frameGram x 1 0 2 6)).det = (frameE x 1 0 2 6).det ^ 2 := by
        rw [hGm, Matrix.det_mul, Matrix.det_transpose]; ring
      rw [← hdet']
      simp [Matrix.det_fin_three, CoverOB1.frameGram, g00, g01, g02, g11, g12, g22, M00, M01, M02]
      rw [real_inner_comm (x 6 - x 1) (x 2 - x 1), real_inner_comm (x 6 - x 1) (x 0 - x 1),
        real_inner_comm (x 2 - x 1) (x 0 - x 1)]
      ring
    linarith
  have hGo := Minimality.T24.ChamberAssembly.frameGram_offdiag_nonpos_of_OB1 hO
  have hg01 : g01 x ≤ 0 := hGo 0 1 (by decide)
  have hg02 : g02 x ≤ 0 := hGo 0 2 (by decide)
  have hg12 : g12 x ≤ 0 := hGo 1 2 (by decide)
  have hM01 : 0 ≤ M01 x := by
    unfold M01; nlinarith [mul_nonneg_of_nonpos_of_nonpos hg02 hg12, mul_nonpos_of_nonpos_of_nonneg hg01 hg22.le]
  have hM02 : 0 ≤ M02 x := by
    unfold M02; nlinarith [mul_nonneg_of_nonpos_of_nonpos hg01 hg12, mul_nonpos_of_nonpos_of_nonneg hg02 hg11.le]
  have ha := h.pa4
  have hB := h.pb4
  have he := h.pb5
  have hf := h.pc5
  have hM11_pos : 0 < M11 x := by
    have hjac : M00 x * M11 x - M01 x ^ 2 = g22 x * (g00 x * M00 x + g01 x * M01 x + g02 x * M02 x) := by
      unfold M00 M01 M02 M11; ring
    have hpos : 0 < M00 x * M11 x := by nlinarith [sq_nonneg (M01 x), mul_pos hg22 hD]
    by_contra hc; push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hM00.le hc]
  -- Relate `wv1 x b` to `B * M01 - a * M11`
  have y4 := inner_frame1 F b 4
  rw [hb4, hb6] at y4
  set κ := ⟪x 0 - x 1, b⟫ / Yf x 4 1
  have hκ : 0 < κ := div_pos h0 hB
  have hu0 : ⟪x 0 - x 1, b⟫ = κ * Yf x 4 1 := (div_mul_cancel₀ _ hB.ne').symm
  have hu2 : ⟪x 2 - x 1, b⟫ = -κ * Yf x 4 0 := by
    have h1 : Yf x 4 1 * ⟪x 2 - x 1, b⟫ = -(Yf x 4 0 * ⟪x 0 - x 1, b⟫) := by linarith
    have h2 : Yf x 4 1 * ⟪x 2 - x 1, b⟫ = Yf x 4 1 * (-κ * Yf x 4 0) := by rw [h1, hu0]; ring
    exact mul_left_cancel₀ hB.ne' h2
  have ff0 := frame_facing_N (x := x) b (x 0 - x 1)
  have ff2 := frame_facing_N (x := x) b (x 2 - x 1)
  have ff6 := frame_facing_N (x := x) b (x 6 - x 1)
  rw [hb6, mul_zero] at ff6
  have hg00' : g00 x = ⟪x 0 - x 1, x 0 - x 1⟫ := by rw [real_inner_self_eq_norm_sq]; simp [g00, CoverOB1.frameGram]
  have hg01' : g01 x = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [g01, CoverOB1.frameGram]
  have hg02' : g02 x = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [g02, CoverOB1.frameGram]
  have hg11' : g11 x = ⟪x 2 - x 1, x 2 - x 1⟫ := by rw [real_inner_self_eq_norm_sq]; simp [g11, CoverOB1.frameGram]
  have hg12' : g12 x = ⟪x 2 - x 1, x 6 - x 1⟫ := by simp [g12, CoverOB1.frameGram]
  have hg22' : g22 x = ⟪x 6 - x 1, x 6 - x 1⟫ := by rw [real_inner_self_eq_norm_sq]; simp [g22, CoverOB1.frameGram]
  have e0 : g00 x * wv0 x b + g01 x * wv1 x b + g02 x * wv2 x b = Dapex x ^ 2 * (κ * Yf x 4 1) := by
    rw [hg00', hg01', hg02']; linear_combination -ff0 + Dapex x ^ 2 * hu0
  have e1 : g01 x * wv0 x b + g11 x * wv1 x b + g12 x * wv2 x b = Dapex x ^ 2 * (-κ * Yf x 4 0) := by
    rw [hg01', hg11', hg12', real_inner_comm (x 2 - x 1) (x 0 - x 1)]; linear_combination -ff2 + Dapex x ^ 2 * hu2
  have e2 : g02 x * wv0 x b + g12 x * wv1 x b + g22 x * wv2 x b = 0 := by
    rw [hg02', hg12', hg22', real_inner_comm (x 6 - x 1) (x 0 - x 1), real_inner_comm (x 6 - x 1) (x 2 - x 1)]
    linear_combination -ff6
  have hw1_eq : (g00 x * M00 x + g01 x * M01 x + g02 x * M02 x) * wv1 x b =
      Dapex x ^ 2 * κ * (Yf x 4 1 * M01 x - Yf x 4 0 * M11 x) := by
    have hid : (g00 x * M00 x + g01 x * M01 x + g02 x * M02 x) * wv1 x b =
        M01 x * (g00 x * wv0 x b + g01 x * wv1 x b + g02 x * wv2 x b) +
        M11 x * (g01 x * wv0 x b + g11 x * wv1 x b + g12 x * wv2 x b) +
        (-(g00 x * g12 x - g01 x * g02 x)) * (g02 x * wv0 x b + g12 x * wv1 x b + g22 x * wv2 x b) := by
      unfold M00 M01 M02 M11; ring
    rw [hid, e0, e1, e2]; ring
  suffices hneg : Yf x 4 1 * M01 x - Yf x 4 0 * M11 x < 0 by
    have hD2 := Dapex_sq_pos F
    have hprod : (g00 x * M00 x + g01 x * M01 x + g02 x * M02 x) * wv1 x b < 0 := by
      rw [hw1_eq]; exact mul_neg_of_pos_of_neg (mul_pos hD2 hκ) hneg
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hD.le hc]
  by_contra hw1_ge
  push Not at hw1_ge
  have hv0 : 0 < v47_0 o4 := by unfold v47_0; linarith [h.po4]
  have hv1 : 0 < v47_1 o3 := by unfold v47_1; linarith [h.po3]
  have hv2 : 0 < v47_2 o3 o4 := by unfold v47_2; linarith [h.p34]
  have hM3 : Yf x 4 1 * v47_0 o4 - Yf x 4 0 * v47_1 o3 =
      -((Yf x 4 0 * o3 - Yf x 4 1) + (1 - Yf x 4 2)) := by
    unfold v47_0 v47_1; linarith [h.e4]
  have hM3_neg : Yf x 4 1 * v47_0 o4 - Yf x 4 0 * v47_1 o3 < 0 := by rw [hM3]; linarith [h.c3', hc1]
  -- Step 1: `g22 * z0 - g02 * z6 < 0`
  have hgz0_eq : g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4 =
      v47_0 o4 * M11 x - v47_1 o3 * M01 x := by
    unfold z47_0 z47_6 M11 M01; ring
  have hgz0_neg : g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4 < 0 := by
    have hBprod : Yf x 4 1 * (g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4) < 0 := by
      rw [hgz0_eq]
      nlinarith [mul_nonneg hv1.le hw1_ge, mul_neg_of_neg_of_pos hM3_neg hM11_pos]
    by_contra hc; push Not at hc
    linarith [mul_nonneg hB.le hc]
  -- Step 2: `z6 < 0`
  have hz6_neg : z47_6 x o3 o4 < 0 := by
    by_contra hz6; push Not at hz6
    have hg02_nonpos : g02 x * z47_6 x o3 o4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg02 hz6
    have hz0_neg : z47_0 x o3 o4 < 0 := by
      by_contra hz0; push Not at hz0
      nlinarith [mul_nonneg hg22.le hz0]
    unfold RZ06 at hRZ06; linarith
  -- A296 M5: `u0Num > 0`
  have hev : 0 < u0Num x o3 o4 := by
    have hbU_fac : Yf x 4 1 * (o4 * Yf x 5 1 - Yf x 5 2 - (o4 + Yf x 5 0)) =
        (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 1 - 1) - Yf x 4 1 * (Yf x 5 0 + Yf x 5 2) := by
      linear_combination -(Yf x 5 1 - 1) * h.e4
    have hcore : 0 < o4 * Yf x 5 1 - Yf x 5 2 - (o4 + Yf x 5 0) := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hB.le hc]
    have hid : u0Num x o3 o4 =
        o3 * (o4 * Yf x 5 1 - Yf x 5 2 - (o4 + Yf x 5 0)) +
          (o3 * o4 - 1) + (1 + o3 * Yf x 5 0 - Yf x 5 1 - Yf x 5 2) := by
      unfold u0Num v47_1 v47_2; ring
    rw [hid]
    linarith [mul_pos h.po3 hcore, h.p34, h.l236_5]
  have hden_pos : 0 < u0Den x o3 o4 := by
    unfold u0Den
    exact add_pos_of_nonneg_of_pos (mul_nonneg hv1.le (sub_nonneg.2 hd1)) (mul_pos he hv0)
  -- Homogenized variables `u = -g02`, `v = -g12`, `g = g22`, `K_g = (B + c - 1) * g - a * u`
  set u := -g02 x
  set v := -g12 x
  set g := g22 x
  set Kg := (Yf x 4 1 + Yf x 4 2 - 1) * g - Yf x 4 0 * u
  have hu_nn : 0 ≤ u := neg_nonneg.2 hg02
  have hv_nn : 0 ≤ v := neg_nonneg.2 hg12
  have hz6_val : -z47_6 x o3 o4 = u * v47_0 o4 + v * v47_1 o3 - g * v47_2 o3 o4 := by
    unfold z47_6 u v g; ring
  have hneg_z6 : 0 < u * v47_0 o4 + v * v47_1 o3 - g * v47_2 o3 o4 := by
    rw [← hz6_val]; linarith
  -- Sharp `E1`: `Kg * M00 >= a * g * M01 + a * u * v^2`
  have hE1_sharp : Yf x 4 0 * g * M01 x + Yf x 4 0 * u * v ^ 2 ≤ Kg * M00 x := by
    have hid : Kg * M00 x - (Yf x 4 0 * g * M01 x + Yf x 4 0 * u * v ^ 2) =
        g * X_E1 x + Yf x 4 0 * g * (-g01 x) * v := by
      unfold Kg X_E1 M00 M01 M02 u v g; ring
    have hgwv : 0 ≤ Yf x 4 0 * g * (-g01 x) * v :=
      mul_nonneg (mul_nonneg (mul_nonneg ha.le hg22.le) (neg_nonneg.2 hg01)) hv_nn
    linarith [mul_nonneg hg22.le hXE1]
  -- `0 < B + c - 1` (if `B + c - 1 <= 0`, `0 <= X_E1` forces `M01 = 0`, contradicting `v0*M11 - v1*M01 < 0`)
  have hBc_pos : 0 < Yf x 4 1 + Yf x 4 2 - 1 := by
    by_contra hc; push Not at hc
    have hM01_le : Yf x 4 0 * M01 x ≤ 0 := by
      unfold X_E1 at hXE1
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hM00.le, mul_nonneg ha.le hM02]
    have hM01_0 : M01 x = 0 := by nlinarith only [hM01_le, hM01, ha]
    have hpos : 0 < v47_0 o4 * M11 x - v47_1 o3 * M01 x := by
      rw [hM01_0, mul_zero, sub_zero]; exact mul_pos hv0 hM11_pos
    linarith only [hpos, hgz0_eq, hgz0_neg]
  -- `0 < Kg` (since `uMax < v2 / v0` and `0 < B + c - 1`)
  have hKg_pos : 0 < Kg := by
    have hKg_nn : 0 ≤ Kg := by
      have hrhs : 0 ≤ Yf x 4 0 * g * M01 x + Yf x 4 0 * u * v ^ 2 :=
        add_nonneg (mul_nonneg (mul_nonneg ha.le hg22.le) hM01)
          (mul_nonneg (mul_nonneg ha.le hu_nn) (sq_nonneg _))
      by_contra hc; push Not at hc
      nlinarith only [hE1_sharp, hrhs, mul_neg_of_neg_of_pos hc hM00]
    rcases eq_or_lt_of_le hKg_nn with hKg0 | hKg_gt
    · have hu_eq : Yf x 4 0 * u = (Yf x 4 1 + Yf x 4 2 - 1) * g := by
        unfold Kg at hKg0; linarith only [hKg0]
      have hu_pos : 0 < u := by
        have : 0 < Yf x 4 0 * u := by rw [hu_eq]; exact mul_pos hBc_pos hg22
        exact (mul_pos_iff_of_pos_left ha).1 this
      have huv0 : u * v47_0 o4 < g * v47_2 o3 o4 := by
        have hum : (Yf x 4 1 + Yf x 4 2 - 1) * v47_0 o4 < Yf x 4 0 * v47_2 o3 o4 := by
          unfold uMax at humax
          have h1 := mul_lt_mul_of_pos_right humax hv0
          rw [div_mul_cancel₀ _ hv0.ne'] at h1
          have h2 := mul_lt_mul_of_pos_left h1 ha
          rwa [← mul_assoc, mul_div_cancel₀ _ ha.ne'] at h2
        have hmul : Yf x 4 0 * (u * v47_0 o4) < Yf x 4 0 * (g * v47_2 o3 o4) := by
          calc Yf x 4 0 * (u * v47_0 o4) = (Yf x 4 0 * u) * v47_0 o4 := by ring
            _ = (Yf x 4 1 + Yf x 4 2 - 1) * v47_0 o4 * g := by rw [hu_eq]; ring
            _ < (Yf x 4 0 * v47_2 o3 o4) * g := mul_lt_mul_of_pos_right hum hg22
            _ = Yf x 4 0 * (g * v47_2 o3 o4) := by ring
        exact (mul_lt_mul_iff_right₀ ha).1 hmul
      have hv_pos : 0 < v := by
        have : 0 < v * v47_1 o3 := by linarith only [hneg_z6, huv0]
        exact (mul_pos_iff_of_pos_right hv1).1 this
      have hprod_pos : 0 < Yf x 4 0 * u * v ^ 2 := mul_pos (mul_pos ha hu_pos) (sq_pos_of_pos hv_pos)
      have hm01_nn : 0 ≤ Yf x 4 0 * g * M01 x := mul_nonneg (mul_nonneg ha.le hg22.le) hM01
      rw [← hKg0, zero_mul] at hE1_sharp
      linarith only [hE1_sharp, hprod_pos, hm01_nn]
    · exact hKg_gt
  -- Main `RZ05` inequality
  have hRZ05_bound : Kg * g * RZ05 x o3 o4 ≤
      Kg * (1 - Yf x 5 0) * (v47_0 o4 * M11 x - v47_1 o3 * M01 x) -
      Yf x 5 1 * (Yf x 4 0 * v47_1 o3 * g - Kg * v47_0 o4) * M01 x -
      Yf x 5 1 * v47_1 o3 * Yf x 4 0 * u * v ^ 2 +
      Kg * ((1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g) *
        (u * v47_0 o4 + v * v47_1 o3 - g * v47_2 o3 o4) := by
    have hid : g * RZ05 x o3 o4 =
        (1 - Yf x 5 0) * (v47_0 o4 * M11 x - v47_1 o3 * M01 x) -
        Yf x 5 1 * (v47_1 o3 * M00 x - v47_0 o4 * M01 x) +
        ((1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g) *
          (u * v47_0 o4 + v * v47_1 o3 - g * v47_2 o3 o4) := by
      unfold RZ05 z47_0 z47_2 z47_6 M00 M01 M11 u v g; ring
    have hmul : Kg * (g * RZ05 x o3 o4) =
        Kg * (1 - Yf x 5 0) * (v47_0 o4 * M11 x - v47_1 o3 * M01 x) -
        Yf x 5 1 * (v47_1 o3 * (Kg * M00 x) - Kg * v47_0 o4 * M01 x) +
        Kg * ((1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g) *
          (u * v47_0 o4 + v * v47_1 o3 - g * v47_2 o3 o4) := by
      rw [hid]; ring
    have hev1 : 0 ≤ Yf x 5 1 * v47_1 o3 := (mul_pos he hv1).le
    have hstep := mul_le_mul_of_nonneg_left hE1_sharp hev1
    linarith
  have ht1_le : Kg * (1 - Yf x 5 0) * (v47_0 o4 * M11 x - v47_1 o3 * M01 x) ≤ 0 := by
    have h1 : 0 ≤ Kg * (1 - Yf x 5 0) := mul_nonneg hKg_pos.le (sub_nonneg.2 hd1)
    have h2 : v47_0 o4 * M11 x - v47_1 o3 * M01 x < 0 := by rw [← hgz0_eq]; exact hgz0_neg
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2.le
  have ht2_coeff : 0 < Yf x 4 0 * v47_1 o3 * g - Kg * v47_0 o4 := by
    have hid : Yf x 4 0 * v47_1 o3 * g - Kg * v47_0 o4 =
        (Yf x 4 0 * v47_1 o3 - Yf x 4 1 * v47_0 o4) * g +
        (1 - Yf x 4 2) * v47_0 o4 * g + Yf x 4 0 * u * v47_0 o4 := by
      unfold Kg; ring
    rw [hid]
    have h1 : 0 < (Yf x 4 0 * v47_1 o3 - Yf x 4 1 * v47_0 o4) * g :=
      mul_pos (by linarith [hM3_neg]) hg22
    have h2 : 0 < (1 - Yf x 4 2) * v47_0 o4 * g :=
      mul_pos (mul_pos (sub_pos.2 hc1) hv0) hg22
    have h3 : 0 ≤ Yf x 4 0 * u * v47_0 o4 :=
      mul_nonneg (mul_nonneg ha.le hu_nn) hv0.le
    linarith
  have ht2_le : 0 ≤ Yf x 5 1 * (Yf x 4 0 * v47_1 o3 * g - Kg * v47_0 o4) * M01 x :=
    mul_nonneg (mul_nonneg he.le ht2_coeff.le) hM01
  have hRZ05_pos_prod : 0 < Kg * g * RZ05 x o3 o4 :=
    mul_pos (mul_pos hKg_pos hg22) hRZ05
  -- Case split on `(1 - d) * u - e * v + f * g`
  by_cases hlin : (1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g ≤ 0
  · have ht3_nn : 0 ≤ Yf x 5 1 * v47_1 o3 * Yf x 4 0 * u * v ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg he.le hv1.le) ha.le) hu_nn) (sq_nonneg _)
    have ht4_le : Kg * ((1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g) *
        (u * v47_0 o4 + v * v47_1 o3 - g * v47_2 o3 o4) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hKg_pos.le hlin) hneg_z6.le
    -- Strict `< 0` either from `u > 0` (forces `v > 0`, so `ht3_nn > 0`) or `u = 0` (forces `ht4_le < 0`)
    rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
    · have hlin_strict : (1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g < 0 := by
        rw [← hu0, mul_zero, zero_sub]
        have hvv1 : g * v47_2 o3 o4 < v * v47_1 o3 := by
          rw [← hu0, zero_mul, zero_add] at hneg_z6
          linarith only [hneg_z6]
        have hev_gt : Yf x 5 2 * g * v47_1 o3 < Yf x 5 1 * v * v47_1 o3 := by
          have h1 : Yf x 5 1 * (g * v47_2 o3 o4) < Yf x 5 1 * (v * v47_1 o3) :=
            mul_lt_mul_of_pos_left hvv1 he
          have h2 : Yf x 5 2 * v47_1 o3 < Yf x 5 1 * v47_2 o3 o4 := by
            unfold u0Num at hev; linarith only [hev]
          have h3 : g * (Yf x 5 2 * v47_1 o3) < g * (Yf x 5 1 * v47_2 o3 o4) :=
            mul_lt_mul_of_pos_left h2 hg22
          linarith only [h1, h3]
        have hmul_gt : Yf x 5 2 * g < Yf x 5 1 * v := by
          by_contra hc; push Not at hc
          have := mul_le_mul_of_nonneg_right hc hv1.le
          linarith only [this, hev_gt]
        linarith only [hmul_gt]
      have ht4_lt : Kg * ((1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g) *
          (u * v47_0 o4 + v * v47_1 o3 - g * v47_2 o3 o4) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hKg_pos hlin_strict) hneg_z6
      linarith only [hRZ05_bound, ht1_le, ht2_le, ht3_nn, ht4_lt, hRZ05_pos_prod]
    · have hv_pos : 0 < v := by
        have h1 : 0 ≤ (1 - Yf x 5 0) * u := mul_nonneg (sub_nonneg.2 hd1) hu_nn
        have h2 : 0 < Yf x 5 2 * g := mul_pos hf hg22
        have h3 : 0 < Yf x 5 1 * v := by linarith only [hlin, h1, h2]
        exact (mul_pos_iff_of_pos_left he).1 h3
      have ht3_pos : 0 < Yf x 5 1 * v47_1 o3 * Yf x 4 0 * u * v ^ 2 :=
        mul_pos (mul_pos (mul_pos (mul_pos he hv1) ha) hu_pos) (sq_pos_of_pos hv_pos)
      linarith only [hRZ05_bound, ht1_le, ht2_le, ht3_pos, ht4_le, hRZ05_pos_prod]
  · push Not at hlin
    -- Here `(1 - d) * u - e * v + f * g > 0` and `u * v0 + v * v1 - g * v2 > 0`
    -- Eliminating `v` forces `u * u0Den > g * u0Num`, so `u > u_0 * g` and `v > v_min(u_max) * g`.
    have hu_gt_u0 : g * u0Num x o3 o4 < u * u0Den x o3 o4 := by
      have hid : u * u0Den x o3 o4 - g * u0Num x o3 o4 =
          v47_1 o3 * ((1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g) +
          Yf x 5 1 * (u * v47_0 o4 + v * v47_1 o3 - g * v47_2 o3 o4) := by
        unfold u0Den u0Num; ring
      linarith [mul_pos hv1 hlin, mul_pos he hneg_z6]
    have hu_gt_0 : 0 < u := by
      have : 0 < u * u0Den x o3 o4 := lt_trans (mul_pos hg22 hev) hu_gt_u0
      exact (mul_pos_iff_of_pos_right hden_pos).1 this
    have hv_gt_vmin : g * (v47_2 o3 o4 - v47_0 o4 * uMax x) < v * v47_1 o3 := by
      have hku : Yf x 4 0 * u < (Yf x 4 1 + Yf x 4 2 - 1) * g := by unfold Kg at hKg_pos; linarith
      have hum : u < g * uMax x := by
        unfold uMax
        rw [← mul_div_assoc, lt_div_iff₀ ha]
        linarith only [hku]
      have h1 : u * v47_0 o4 < g * uMax x * v47_0 o4 := mul_lt_mul_of_pos_right hum hv0
      linarith
    have hvmin_pos : 0 < v47_2 o3 o4 - v47_0 o4 * uMax x := by
      have := mul_lt_mul_of_pos_right humax hv0
      rw [div_mul_cancel₀ _ hv0.ne'] at this
      linarith
    have hv_gt_0 : 0 < v := (mul_pos_iff_of_pos_right hv1).1 (lt_trans (mul_pos hg22 hvmin_pos) hv_gt_vmin)
    -- AM-GM on `((1 - d)*u - e*v + f*g) * (u*v0 + v*v1 - g*v2)`:
    set A1 := (1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g
    set A2 := u * v47_0 o4 + v * v47_1 o3 - g * v47_2 o3 o4
    have hS_eq : Yf x 5 1 * A2 + v47_1 o3 * A1 =
        u * u0Den x o3 o4 - g * u0Num x o3 o4 := by
      unfold u0Den u0Num A1 A2; ring
    have h4amgm : 4 * Yf x 5 1 * v47_1 o3 * (A1 * A2) ≤
        (u * u0Den x o3 o4 - g * u0Num x o3 o4) ^ 2 := by
      have hid : (u * u0Den x o3 o4 - g * u0Num x o3 o4) ^ 2 -
          4 * Yf x 5 1 * v47_1 o3 * (A1 * A2) =
          (Yf x 5 1 * A2 - v47_1 o3 * A1) ^ 2 := by
        rw [← hS_eq]; ring
      linarith [sq_nonneg (Yf x 5 1 * A2 - v47_1 o3 * A1)]
    -- Monotonicity of `u * u0Den - g * u0Num` and `Kg` on `[u_0 * g, u_max * g]`
    have hgap_pos : 0 < u * u0Den x o3 o4 - g * u0Num x o3 o4 := sub_pos.2 hu_gt_u0
    have hKg_lt : Kg < ((Yf x 4 1 + Yf x 4 2 - 1) - Yf x 4 0 * (u0Num x o3 o4 / u0Den x o3 o4)) * g := by
      have : (Yf x 4 0 * (u0Num x o3 o4 / u0Den x o3 o4)) * g < Yf x 4 0 * u := by
        have h1 : g * (u0Num x o3 o4 / u0Den x o3 o4) < u := by
          rw [← mul_div_assoc, div_lt_iff₀ hden_pos]; exact hu_gt_u0
        have h2 := mul_lt_mul_of_pos_left h1 ha
        linarith
      unfold Kg; linarith
    have hgap_lt : u * u0Den x o3 o4 - g * u0Num x o3 o4 <
        g * (uMax x * u0Den x o3 o4 - u0Num x o3 o4) := by
      have hum : u < g * uMax x := by
        unfold uMax; rw [← mul_div_assoc, lt_div_iff₀ ha]; unfold Kg at hKg_pos; linarith only [hKg_pos]
      have h1 : u * u0Den x o3 o4 < g * uMax x * u0Den x o3 o4 := mul_lt_mul_of_pos_right hum hden_pos
      linarith
    have hgap_eq : uMax x * u0Den x o3 o4 - u0Num x o3 o4 =
        Yf x 5 1 * v47_1 o3 *
          (((1 - Yf x 5 0) * uMax x + Yf x 5 2) / Yf x 5 1 -
            (v47_2 o3 o4 - v47_0 o4 * uMax x) / v47_1 o3) := by
      unfold u0Den u0Num
      field_simp
      ring
    -- Compare `Kg * (A1 * A2)` with `(e * v1) * Yf x 4 0 * u * v^2`
    have huv_bound : g * (u0Num x o3 o4 / u0Den x o3 o4) *
        (g * ((v47_2 o3 o4 - v47_0 o4 * uMax x) / v47_1 o3)) ^ 2 < u * v ^ 2 := by
      have hu1 : g * (u0Num x o3 o4 / u0Den x o3 o4) < u := by
        rw [← mul_div_assoc, div_lt_iff₀ hden_pos]; exact hu_gt_u0
      have hv1' : g * ((v47_2 o3 o4 - v47_0 o4 * uMax x) / v47_1 o3) < v := by
        rw [← mul_div_assoc, div_lt_iff₀ hv1]; exact hv_gt_vmin
      have h0_u0 : 0 < g * (u0Num x o3 o4 / u0Den x o3 o4) :=
        mul_pos hg22 (div_pos hev hden_pos)
      have h0_vmin : 0 < g * ((v47_2 o3 o4 - v47_0 o4 * uMax x) / v47_1 o3) :=
        mul_pos hg22 (div_pos hvmin_pos hv1)
      have hv_sq : (g * ((v47_2 o3 o4 - v47_0 o4 * uMax x) / v47_1 o3)) ^ 2 < v ^ 2 :=
        sq_lt_sq' (by linarith) hv1'
      exact mul_lt_mul'' hu1 hv_sq h0_u0.le (sq_nonneg _)
    have hpsi_g3 :
        ((Yf x 4 1 + Yf x 4 2 - 1) - Yf x 4 0 * (u0Num x o3 o4 / u0Den x o3 o4)) * g *
          (g * (uMax x * u0Den x o3 o4 - u0Num x o3 o4)) ^ 2 ≤
        4 * (Yf x 5 1 * v47_1 o3) ^ 2 * Yf x 4 0 *
          (g * (u0Num x o3 o4 / u0Den x o3 o4) *
            (g * ((v47_2 o3 o4 - v47_0 o4 * uMax x) / v47_1 o3)) ^ 2) := by
      have hidL :
          ((Yf x 4 1 + Yf x 4 2 - 1) - Yf x 4 0 * (u0Num x o3 o4 / u0Den x o3 o4)) * g *
            (g * (uMax x * u0Den x o3 o4 - u0Num x o3 o4)) ^ 2 =
          (Yf x 5 1 * v47_1 o3) ^ 2 * g ^ 3 * psiRhs x o3 o4 := by
        rw [hgap_eq]; unfold psiRhs; ring
      have hidR :
          4 * (Yf x 5 1 * v47_1 o3) ^ 2 * Yf x 4 0 *
            (g * (u0Num x o3 o4 / u0Den x o3 o4) *
              (g * ((v47_2 o3 o4 - v47_0 o4 * uMax x) / v47_1 o3)) ^ 2) =
          (Yf x 5 1 * v47_1 o3) ^ 2 * g ^ 3 * psiLhs x o3 o4 := by
        unfold psiLhs; ring
      rw [hidL, hidR]
      exact mul_le_mul_of_nonneg_left hpsi (mul_nonneg (sq_nonneg _) (pow_nonneg hg22.le 3))
    have h4ev1 : 0 < 4 * Yf x 5 1 * v47_1 o3 := mul_pos (mul_pos (by norm_num) he) hv1
    have hprod_lt :
        4 * Yf x 5 1 * v47_1 o3 * (Kg * (A1 * A2)) <
        4 * (Yf x 5 1 * v47_1 o3) ^ 2 * Yf x 4 0 * u * v ^ 2 := by
      have h1 : 4 * Yf x 5 1 * v47_1 o3 * (Kg * (A1 * A2)) ≤
          Kg * (u * u0Den x o3 o4 - g * u0Num x o3 o4) ^ 2 := by
        calc 4 * Yf x 5 1 * v47_1 o3 * (Kg * (A1 * A2))
            = Kg * (4 * Yf x 5 1 * v47_1 o3 * (A1 * A2)) := by ring
          _ ≤ Kg * (u * u0Den x o3 o4 - g * u0Num x o3 o4) ^ 2 :=
              mul_le_mul_of_nonneg_left h4amgm hKg_pos.le
      have h2 : Kg * (u * u0Den x o3 o4 - g * u0Num x o3 o4) ^ 2 <
          ((Yf x 4 1 + Yf x 4 2 - 1) - Yf x 4 0 * (u0Num x o3 o4 / u0Den x o3 o4)) * g *
            (g * (uMax x * u0Den x o3 o4 - u0Num x o3 o4)) ^ 2 := by
        have hsq : (u * u0Den x o3 o4 - g * u0Num x o3 o4) ^ 2 <
            (g * (uMax x * u0Den x o3 o4 - u0Num x o3 o4)) ^ 2 :=
          sq_lt_sq' (by linarith) hgap_lt
        exact mul_lt_mul'' hKg_lt hsq hKg_pos.le (sq_nonneg _)
      have h3 : 4 * (Yf x 5 1 * v47_1 o3) ^ 2 * Yf x 4 0 *
            (g * (u0Num x o3 o4 / u0Den x o3 o4) *
              (g * ((v47_2 o3 o4 - v47_0 o4 * uMax x) / v47_1 o3)) ^ 2) <
          4 * (Yf x 5 1 * v47_1 o3) ^ 2 * Yf x 4 0 * u * v ^ 2 := by
        have hc : 0 < 4 * (Yf x 5 1 * v47_1 o3) ^ 2 * Yf x 4 0 :=
          mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (mul_pos he hv1))) ha
        have := mul_lt_mul_of_pos_left huv_bound hc
        linarith
      linarith
    have hmain_lt : Kg * (A1 * A2) < Yf x 5 1 * v47_1 o3 * Yf x 4 0 * u * v ^ 2 := by
      have : 4 * Yf x 5 1 * v47_1 o3 * (Kg * (A1 * A2)) <
          4 * Yf x 5 1 * v47_1 o3 * (Yf x 5 1 * v47_1 o3 * Yf x 4 0 * u * v ^ 2) := by
        linarith
      exact (mul_lt_mul_iff_right₀ h4ev1).1 this
    have hfin : Kg * g * RZ05 x o3 o4 < 0 := by
      have : Kg * ((1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g) *
          (u * v47_0 o4 + v * v47_1 o3 - g * v47_2 o3 o4) = Kg * (A1 * A2) := by
        unfold A1 A2; ring
      linarith
    linarith

/-- Combined `016` facing theorem: `0 ≤ Phi ∨ PsiCond → wv1 x b < 0`. -/
theorem a301_wv1_neg {s t o3 o4 o5 : ℝ}
    (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (h : YCham x s t o3 o4 o5)
    (hXE1 : 0 ≤ X_E1 x) (hRZ05 : 0 < RZ05 x o3 o4) (hRZ06 : 0 < RZ06 x o3 o4)
    (hH5 : Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1 < 0)
    (hbU : 0 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 1 - 1) - Yf x 4 1 * (Yf x 5 0 + Yf x 5 2))
    (hPhiPsi : 0 ≤ Phi x o3 o4 ∨ PsiCond x o3 o4) (hc1 : Yf x 4 2 < 1)
    {b : ℝ³} (hb4 : ⟪x 4 - x 1, b⟫ = 0) (hb6 : ⟪x 6 - x 1, b⟫ = 0)
    (h0 : 0 < ⟪x 0 - x 1, b⟫) :
    wv1 x b < 0 := by
  rcases hPhiPsi with hPhi | hPsi
  · exact a296_thm2 F hO h hXE1 hRZ05 hRZ06 hH5 hbU hPhi hc1 hb4 hb6 h0
  · exact a301_thm1 F hO h hXE1 hRZ05 hRZ06 hbU hPsi hc1 hb4 hb6 h0

/-! ### Narrowed Pieces 2 & 4 (`TailResidueRAll2` and `R0WedgeE1Neg3`) -/

/-- Narrowed Piece 2 + Q45-residue-R residual: replaces `Phi < 0` with `Phi < 0 ∧ ¬ PsiCond`. -/
def TailResidueRAll2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ClassC x F → ¬ CellK2 x →
      0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → Yf x 4 2 ≤ Yf x 3 2 → 0 ≤ Lam2 x →
      U47Open' x F → ¬ IsRupert (univ.image x) →
      ∀ (b246 b146 : ℝ³),
        ⟪x 4 - x 2, b246⟫ = 0 → ⟪x 6 - x 2, b246⟫ = 0 → 0 < ⟪x 1 - x 2, b246⟫ →
        ⟪x 4 - x 1, b146⟫ = 0 → ⟪x 6 - x 1, b146⟫ = 0 → 0 < ⟪x 0 - x 1, b146⟫ →
        ((Phi x (omega3 x) (omega4 x) < 0 ∧ ¬ PsiCond x (omega3 x) (omega4 x)) ∨
          RZ05 x (omega3 x) (omega4 x) ≤ 0 ∨
          RZ06 x (omega3 x) (omega4 x) ≤ 0 ∨
          1 ≤ Yf x 3 2 ∨
          0 ≤ Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1 ∨
          0 < ⟪F.N 4, b146⟫ ∨
          T146Tie436 F b146 ∨
          0 ≤ ⟪F.N 7, b246⟫ ∨
          T246CellPPTieResid F b246) → False

theorem RAll_of_2 (h3 : TailResidueRAll2) : TailResidueRAll := by
  intro x F s t hdom hT hCl hK hLD hpa hcr hL2 hU hnot b246 b146 hb4 hb6 h1 hb14 hb16 h0 hdisj
  have C := tailCtx_of hdom hT
  apply h3 x F s t hdom hT hCl hK hLD hpa hcr hL2 hU hnot b246 b146 hb4 hb6 h1 hb14 hb16 h0
  by_cases f5 : 0 < ⟪F.N 5, b246⟫
  · by_cases f7 : ⟪F.N 7, b246⟫ < 0
    · rcases t246_cellPP_tie hdom hT hCl hK hpa hcr hb4 hb6 h1 f5 f7 with hLex | hTie
      · exact False.elim (hnot (T24.EM.isRupert_of_lexAny F hLex))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hTie)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (not_lt.mp f7))))))))
  · push Not at f5
    by_cases hRZ5 : RZ05 x (omega3 x) (omega4 x) ≤ 0
    · exact Or.inr (Or.inl hRZ5)
    by_cases hRZ6 : RZ06 x (omega3 x) (omega4 x) ≤ 0
    · exact Or.inr (Or.inr (Or.inl hRZ6))
    by_cases hr1 : 1 ≤ Yf x 3 2
    · exact Or.inr (Or.inr (Or.inr (Or.inl hr1)))
    by_cases hH5 : 0 ≤ Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hH5))))
    by_cases hf4 : 0 < ⟪F.N 4, b146⟫
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf4)))))
    by_cases hnt : T146Tie436 F b146
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hnt))))))
    push Not at hRZ5 hRZ6 hr1 hH5 hf4
    by_cases hPhi : Phi x (omega3 x) (omega4 x) < 0
    · by_cases hPsi : PsiCond x (omega3 x) (omega4 x)
      · have C24 := T24.chamber24_of_hole hdom
        have hc1 : Yf x 4 2 < 1 := lt_of_le_of_lt hcr hr1
        have hXE1 : 0 ≤ X_E1 x := X_E1_nonneg_of_T246 F hb4 hb6 h1 f5
        have B : ResidueRWindow.Basis x := ⟨C.facts.hY0, C.facts.hY1, C.facts.hY2, C.facts.hY6⟩
        have hbU := ResidueRShape.bU_pos B C24.cham hT hK hpa hcr
        have hw1 : wv1 x b146 < 0 :=
          a301_thm1 F hdom.1 C24.cham hXE1 hRZ5 hRZ6 hbU hPsi hc1 hb14 hb16 h0
        have hn5 : ⟪F.N 5, b146⟫ < 0 :=
          TriView146.t146_n5_neg F hdom.1 hc1 hb14 hb16 h0 hb4 hb6 h1 f5
        have hw0 : 0 < wv0 x b146 := (wv0_pos_iff_f126_neg F b146).2 hn5
        have hD : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
          have := hCl.hD; rw [Dcls_eq C.facts] at this; exact this.le
        have hLex := t146_close_of_n4_nonpos F hdom hT C hK hpa hcr hr1 hD hXE1 hb14 hb16 h0 hw0 hw1 hf4 hnt
        exact False.elim (hnot (T24.EM.isRupert_of_lexAny F hLex))
      · exact Or.inl ⟨hPhi, hPsi⟩
    · -- `0 ≤ Phi` and all other disjuncts false: `a296_thm2` closes it!
      push Not at hPhi
      have C24 := T24.chamber24_of_hole hdom
      have hc1 : Yf x 4 2 < 1 := lt_of_le_of_lt hcr hr1
      have hXE1 : 0 ≤ X_E1 x := X_E1_nonneg_of_T246 F hb4 hb6 h1 f5
      have B : ResidueRWindow.Basis x := ⟨C.facts.hY0, C.facts.hY1, C.facts.hY2, C.facts.hY6⟩
      have hbU := ResidueRShape.bU_pos B C24.cham hT hK hpa hcr
      have hw1 : wv1 x b146 < 0 :=
        a296_thm2 F hdom.1 C24.cham hXE1 hRZ5 hRZ6 hH5 hbU hPhi hc1 hb14 hb16 h0
      have hn5 : ⟪F.N 5, b146⟫ < 0 :=
        TriView146.t146_n5_neg F hdom.1 hc1 hb14 hb16 h0 hb4 hb6 h1 f5
      have hw0 : 0 < wv0 x b146 := (wv0_pos_iff_f126_neg F b146).2 hn5
      have hD : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
        have := hCl.hD; rw [Dcls_eq C.facts] at this; exact this.le
      have hLex := t146_close_of_n4_nonpos F hdom hT C hK hpa hcr hr1 hD hXE1 hb14 hb16 h0 hw0 hw1 hf4 hnt
      exact False.elim (hnot (T24.EM.isRupert_of_lexAny F hLex))

/-- Narrowed Piece 4 (`R0`) residual: replaces `Phi < 0` with `Phi < 0 ∧ ¬ PsiCond`. -/
def R0WedgeE1Neg3 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      ¬ CellK2 x → 0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → 0 ≤ Lam2 x →
      ¬ IsRupert (univ.image x) →
      0 ≤ ⟪x 0 - x 1, x 3 - x 6⟫ → 0 ≤ ⟪x 0 - x 4, x 3 - x 6⟫ →
      0 < ⟪x 2 - x 0, x 3 - x 6⟫ → 0 < ⟪x 3 - x 2, x 3 - x 6⟫ →
      (∀ q ∈ diagPairs, ⟪x (cI2 q.1) - x (cI2 q.2), rA x⟫ ≤ 0) →
      (∀ q ∈ diagPairs, 0 ≤ ⟪x (cI1 q.1) - x (cI1 q.2), V47 x⟫) →
      (∀ q ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ wBv_Y x) ⬝ᵥ (Yf x (cI1 q.1) - Yf x (cI1 q.2))) →
      ∀ (b246 b146 : ℝ³),
        ⟪x 4 - x 2, b246⟫ = 0 → ⟪x 6 - x 2, b246⟫ = 0 → 0 < ⟪x 1 - x 2, b246⟫ →
        ⟪x 4 - x 1, b146⟫ = 0 → ⟪x 6 - x 1, b146⟫ = 0 → 0 < ⟪x 0 - x 1, b146⟫ →
        ((Phi x (omega3 x) (omega4 x) < 0 ∧ ¬ PsiCond x (omega3 x) (omega4 x)) ∨
          RZ05 x (omega3 x) (omega4 x) ≤ 0 ∨
          RZ06 x (omega3 x) (omega4 x) ≤ 0 ∨
          1 ≤ Yf x 3 2 ∨
          0 ≤ Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1 ∨
          0 < ⟪F.N 4, b146⟫ ∨
          T146Tie436 F b146 ∨
          T246TieResid F b246) → False

theorem R0WedgeE1Neg2_of_3 (h3 : R0WedgeE1Neg3) : R0WedgeE1Neg2 := by
  intro x F s t hdom hT h0' hD0 hK hLD hpa hL2 hnot f01 f04 f02 f23 hrA hV47 hwBv
    b246 b146 hb4 hb6 h1 hb14 hb16 h0 hdisj
  have C := tailCtx_of hdom hT
  apply h3 x F s t hdom hT h0' hD0 hK hLD hpa hL2 hnot f01 f04 f02 f23 hrA hV47 hwBv
    b246 b146 hb4 hb6 h1 hb14 hb16 h0
  rcases hdisj with hPhi | hRZ5 | hRZ6 | hr1 | hH5 | hf4 | hnt | htie
  · by_cases hPsi : PsiCond x (omega3 x) (omega4 x)
    · by_cases f5 : 0 < ⟪F.N 5, b246⟫
      · have hV06 : 0 ≤ ((Gm x) *ᵥ wBv_Y x) ⬝ᵥ (Yf x 0 - Yf x 6) := by
          simpa [cI1] using hwBv (0, 3) (by decide)
        rcases r0_e1pos hdom hT h0' hD0 hK hpa f01 hV06 hb4 hb6 h1 f5 with hLex | hTie
        · exact False.elim (hnot (T24.EM.isRupert_of_lexAny F hLex))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hTie))))))
      · push Not at f5
        by_cases hRZ5 : RZ05 x (omega3 x) (omega4 x) ≤ 0
        · exact Or.inr (Or.inl hRZ5)
        by_cases hRZ6 : RZ06 x (omega3 x) (omega4 x) ≤ 0
        · exact Or.inr (Or.inr (Or.inl hRZ6))
        by_cases hr1 : 1 ≤ Yf x 3 2
        · exact Or.inr (Or.inr (Or.inr (Or.inl hr1)))
        by_cases hH5 : 0 ≤ Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hH5))))
        by_cases hf4 : 0 < ⟪F.N 4, b146⟫
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf4)))))
        by_cases hnt : T146Tie436 F b146
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hnt))))))
        push Not at hRZ5 hRZ6 hr1 hH5 hf4
        have C24 := T24.chamber24_of_hole hdom
        have hD : Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) = 0 := by
          rw [← Dcls_eq C.facts, hD0]
        have hcr : Yf x 4 2 ≤ Yf x 3 2 := by
          have hp := C.facts.p30
          have hsub : Yf x 3 0 * (Yf x 3 2 - Yf x 4 2) = (Yf x 4 0 - Yf x 3 0) * (1 - Yf x 3 2) := by linarith
          have hrhs : 0 < (Yf x 4 0 - Yf x 3 0) * (1 - Yf x 3 2) := mul_pos (sub_pos.2 hpa) (sub_pos.2 hr1)
          by_contra hc; push Not at hc
          have hlhs : Yf x 3 0 * (Yf x 3 2 - Yf x 4 2) < 0 := mul_neg_of_pos_of_neg hp (sub_neg.2 hc)
          linarith
        have hc1 : Yf x 4 2 < 1 := lt_of_le_of_lt hcr hr1
        have hXE1 : 0 ≤ X_E1 x := X_E1_nonneg_of_T246 F hb4 hb6 h1 f5
        have B : ResidueRWindow.Basis x := ⟨C.facts.hY0, C.facts.hY1, C.facts.hY2, C.facts.hY6⟩
        have hbU := ResidueRShape.bU_pos B C24.cham hT hK hpa hcr
        have hw1 : wv1 x b146 < 0 :=
          a301_thm1 F hdom.1 C24.cham hXE1 hRZ5 hRZ6 hbU hPsi hc1 hb14 hb16 h0
        have hn5 : ⟪F.N 5, b146⟫ < 0 :=
          TriView146.t146_n5_neg F hdom.1 hc1 hb14 hb16 h0 hb4 hb6 h1 f5
        have hw0 : 0 < wv0 x b146 := (wv0_pos_iff_f126_neg F b146).2 hn5
        have hLex := t146_close_of_n4_nonpos F hdom hT C hK hpa hcr hr1 hD.ge hXE1 hb14 hb16 h0 hw0 hw1 hf4 hnt
        exact False.elim (hnot (T24.EM.isRupert_of_lexAny F hLex))
    · exact Or.inl ⟨hPhi, hPsi⟩
  · exact Or.inr (Or.inl hRZ5)
  · exact Or.inr (Or.inr (Or.inl hRZ6))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hr1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hH5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf4)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hnt))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htie))))))

end Minimality.ResidueRT146d
