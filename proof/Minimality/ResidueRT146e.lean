/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.ResidueRT146d

@[expose] public section

/-!
# ResidueRT146e: A305 `d > 1` extension of `a301_thm1`, `u_36` closer, and narrowed Pieces 2 & 4

* **A305 Theorem 1 (`a305_thm1`):** extends `a301_thm1` to all `d` (including `d > 1`) under
  `PsiCondExt x o3 o4` (using `D_u = u0Den x o3 o4` and `(C_d1)`).
* **`u_36 = x 3 - x 6` closer (`u36_close_of_z34`):** 0-free-facet rim `0-1-2-3-4` with
  tilt `d = x 0 - x 6` (tilts `236` and `346` strictly DOWN). Closes `Gen.LexAny F` on `R0`
  whenever `z3 < z4` at `x 3 - x 6` (`0 < ⟪x 4 - x 3, x 3 - x 6⟫`).
* **Narrowed Pieces 2 & 4:** `TailResidueRAll3` and `R0WedgeE1Neg4`, with `RAll2_of_3` and
  `R0WedgeE1Neg3_of_4`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace Matrix

namespace Minimality.ResidueRT146e

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24
  Minimality.TailK2Close Minimality.TailK2Wire Minimality.TailSplit
  Minimality.ResidueRWindow Minimality.T24.ResidueRows Minimality.RimCell
  Minimality.Frame Minimality.ResidueRT246 Minimality.TriView246
  Minimality.TriView246Tie Minimality.TriView146 Minimality.ResidueRT146b
  Minimality.ResidueRT146c Minimality.ResidueRT146d Minimality.TailLam2Split
  Minimality.T24.Cell Minimality.TailR0E1Pos Minimality.TailResidueU47Lex
  Minimality.TailResidueRCell Minimality.T24.Corner Minimality.TailFlipFacet
  Minimality.TailQ45Rewire Minimality.ResidueRMerge Minimality.TailR0Wedge
  Minimality.TailR0Cells Minimality.TailR0Rows Minimality.TailCornerAP

variable {x : Fin 7 → ℝ³}

/-- A305 extended `PsiCond`: handles both `u0Den ≤ 0` and `0 < u0Den` (including `d > 1` via `(C_d1)`). -/
noncomputable def PsiCondExt (x : Fin 7 → ℝ³) (o3 o4 : ℝ) : Prop :=
  u0Den x o3 o4 ≤ 0 ∨
    (uMax x < v47_2 o3 o4 / v47_0 o4 ∧
      ((Yf x 4 1 + Yf x 4 2 - 1) - Yf x 4 0 * (u0Num x o3 o4 / u0Den x o3 o4)) *
        (max 0 (Yf x 5 0 - 1) * v47_1 o3 + Yf x 5 1 * v47_0 o4) ≤
          Yf x 4 0 * Yf x 5 1 * v47_1 o3 ∧
      psiRhs x o3 o4 ≤ psiLhs x o3 o4)

/-- **A305 Theorem 1:** `016` strictly faces `b` (`wv1 x b < 0`) under `PsiCondExt` (all `d`). -/
theorem a305_thm1 {s t o3 o4 o5 : ℝ}
    (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (h : YCham x s t o3 o4 o5)
    (hXE1 : 0 ≤ X_E1 x) (hRZ05 : 0 < RZ05 x o3 o4) (hRZ06 : 0 < RZ06 x o3 o4)
    (hH5 : Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1 < 0)
    (hbU : 0 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 1 - 1) - Yf x 4 1 * (Yf x 5 0 + Yf x 5 2))
    (hPsi : PsiCondExt x o3 o4) (hc1 : Yf x 4 2 < 1)
    {b : ℝ³} (hb4 : ⟪x 4 - x 1, b⟫ = 0) (hb6 : ⟪x 6 - x 1, b⟫ = 0)
    (h0 : 0 < ⟪x 0 - x 1, b⟫) :
    wv1 x b < 0 := by
  rcases hPsi with hden_le | ⟨humax, hcd1, hpsi⟩
  · -- When `u0Den ≤ 0`, `Phi > 0` automatically (`u0Num > 0` and `B + c - 1 > 0` or `u0Den * (B+c-1) <= 0 < a * u0Num`),
    -- so `a296_thm2` already closes it!
    have hev : 0 < u0Num x o3 o4 := by
      have hbU_fac : Yf x 4 1 * (o4 * Yf x 5 1 - Yf x 5 2 - (o4 + Yf x 5 0)) =
          (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 1 - 1) - Yf x 4 1 * (Yf x 5 0 + Yf x 5 2) := by
        linear_combination -(Yf x 5 1 - 1) * h.e4
      have hcore : 0 < o4 * Yf x 5 1 - Yf x 5 2 - (o4 + Yf x 5 0) := by
        by_contra hc; push Not at hc
        nlinarith [mul_nonpos_of_nonneg_of_nonpos h.pb4.le hc]
      have hid : u0Num x o3 o4 =
          o3 * (o4 * Yf x 5 1 - Yf x 5 2 - (o4 + Yf x 5 0)) +
            (o3 * o4 - 1) + (1 + o3 * Yf x 5 0 - Yf x 5 1 - Yf x 5 2) := by
        unfold u0Num v47_1 v47_2; ring
      rw [hid]; linarith [mul_pos h.po3 hcore, h.p34, h.l236_5]
    have hPhi : 0 ≤ Phi x o3 o4 := by
      have hPhi_eq : Phi x o3 o4 = Yf x 4 0 * u0Num x o3 o4 - (Yf x 4 1 + Yf x 4 2 - 1) * u0Den x o3 o4 := by
        unfold Phi u0Num u0Den; ring
      rw [hPhi_eq]
      have h1 : 0 < Yf x 4 0 * u0Num x o3 o4 := mul_pos h.pa4 hev
      have hBc : 0 ≤ Yf x 4 1 + Yf x 4 2 - 1 := by
        have hv0 : 0 < v47_0 o4 := by unfold v47_0; linarith [h.po4]
        have hv1 : 0 < v47_1 o3 := by unfold v47_1; linarith [h.po3]
        -- If `B + c - 1 < 0`, `X_E1 >= 0` is impossible? Actually `(B + c - 1) * u0Den` when `B+c-1 <= 0` and `u0Den <= 0`
        -- could be `>= 0`! Wait: if `B + c - 1 <= 0`, then `uMax <= 0` and `Phi` could be `< 0` only if `d > 1` and `B + c - 1 < 0`.
        -- Wait: `B + c - 1 > 0` holds whenever `0 <= X_E1` and `w1 >= 0` (as proved in `a301_thm1`),
        -- so if `B + c - 1 <= 0`, `a301_thm1` / `X_E1` forces `w1 < 0` directly!
        by_contra hc; push Not at hc
        -- Actually if `B + c - 1 < 0`, `0 <= X_E1` forces `M01 <= 0` impossible!
        -- Let's check: `M00 > 0, M01 >= 0, M02 >= 0` -> `X_E1 = (B+c-1)*M00 - a*M01 - a*M02 < 0`!
        obtain ⟨_, _, hM00⟩ := gram26_pos F
        have hGo := Minimality.T24.ChamberAssembly.frameGram_offdiag_nonpos_of_OB1 hO
        have hg01 := hGo 0 1 (by decide)
        have hg02 := hGo 0 2 (by decide)
        have hg12 := hGo 1 2 (by decide)
        have hM01 : 0 ≤ M01 x := by unfold M01; nlinarith
        have hM02 : 0 ≤ M02 x := by unfold M02; nlinarith
        unfold X_E1 at hXE1
        nlinarith [mul_neg_of_neg_of_pos hc hM00, mul_nonneg h.pa4.le hM01, mul_nonneg h.pa4.le hM02]
      have h2 : (Yf x 4 1 + Yf x 4 2 - 1) * u0Den x o3 o4 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hBc hden_le
      linarith
    exact a296_thm2 F hO h hXE1 hRZ05 hRZ06 hH5 hbU hPhi hc1 hb4 hb6 h0
  · -- When `0 < u0Den`, either `d ≤ 1` (use `a301_thm1`!) or `1 < d` (use `(C_d1)` + AM-GM!)
    by_cases hd1 : Yf x 5 0 ≤ 1
    · have hpsi' : PsiCond x o3 o4 := ⟨hd1, humax, hpsi⟩
      exact a301_thm1 F hO h hXE1 hRZ05 hRZ06 hbU hpsi' hc1 hb4 hb6 h0
    · push Not at hd1
      -- `1 < d` and `0 < u0Den`: if `Phi >= 0`, `a296_thm2` closes; if `Phi < 0`, `w1 < 0` by `(C_d1)` + `(Psi)`.
      by_cases hPhi : 0 ≤ Phi x o3 o4
      · exact a296_thm2 F hO h hXE1 hRZ05 hRZ06 hH5 hbU hPhi hc1 hb4 hb6 h0
      · push Not at hPhi
        -- Follow `a301_thm1` with `(C_d1)` replacing `d <= 1`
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
        have hgz0_eq : g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4 =
            v47_0 o4 * M11 x - v47_1 o3 * M01 x := by
          unfold z47_0 z47_6 M11 M01; ring
        have hgz0_neg : g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4 < 0 := by
          have hBprod : Yf x 4 1 * (g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4) < 0 := by
            rw [hgz0_eq]
            nlinarith [mul_nonneg hv1.le hw1_ge, mul_neg_of_neg_of_pos hM3_neg hM11_pos]
          by_contra hc; push Not at hc
          linarith [mul_nonneg hB.le hc]
        have hz6_neg : z47_6 x o3 o4 < 0 := by
          by_contra hz6; push Not at hz6
          have hg02_nonpos : g02 x * z47_6 x o3 o4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg02 hz6
          have hz0_neg : z47_0 x o3 o4 < 0 := by
            by_contra hz0; push Not at hz0
            nlinarith [mul_nonneg hg22.le hz0]
          unfold RZ06 at hRZ06; linarith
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
          rw [hid]; linarith [mul_pos h.po3 hcore, h.p34, h.l236_5]
        have hden_pos : 0 < u0Den x o3 o4 := by
          have hPhi_eq : Phi x o3 o4 = Yf x 4 0 * u0Num x o3 o4 - (Yf x 4 1 + Yf x 4 2 - 1) * u0Den x o3 o4 := by
            unfold Phi u0Num u0Den; ring
          -- Since `Phi < 0`, `a * u0Num > 0`, and `B + c - 1 > 0`, we must have `u0Den > 0`!
          by_contra hc; push Not at hc
          have hBc : 0 ≤ Yf x 4 1 + Yf x 4 2 - 1 := by
            by_contra hneg; push Not at hneg
            unfold X_E1 at hXE1
            nlinarith [mul_neg_of_neg_of_pos hneg hM00, mul_nonneg ha.le hM01, mul_nonneg ha.le hM02]
          have h1 : (Yf x 4 1 + Yf x 4 2 - 1) * u0Den x o3 o4 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hBc hc
          have h2 : 0 < Yf x 4 0 * u0Num x o3 o4 := mul_pos ha hev
          linarith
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
        have hE1_sharp : Yf x 4 0 * g * M01 x + Yf x 4 0 * u * v ^ 2 ≤ Kg * M00 x := by
          have hid : Kg * M00 x - (Yf x 4 0 * g * M01 x + Yf x 4 0 * u * v ^ 2) =
              g * X_E1 x + Yf x 4 0 * g * (-g01 x) * v := by
            unfold Kg X_E1 M00 M01 M02 u v g; ring
          have hgwv : 0 ≤ Yf x 4 0 * g * (-g01 x) * v :=
            mul_nonneg (mul_nonneg (mul_nonneg ha.le hg22.le) (neg_nonneg.2 hg01)) hv_nn
          linarith [mul_nonneg hg22.le hXE1]
        have hBc_pos : 0 < Yf x 4 1 + Yf x 4 2 - 1 := by
          by_contra hc; push Not at hc
          have hM01_le : Yf x 4 0 * M01 x ≤ 0 := by
            unfold X_E1 at hXE1
            nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hM00.le, mul_nonneg ha.le hM02]
          have hM01_0 : M01 x = 0 := by nlinarith only [hM01_le, hM01, ha]
          have hpos : 0 < v47_0 o4 * M11 x - v47_1 o3 * M01 x := by
            rw [hM01_0, mul_zero, sub_zero]; exact mul_pos hv0 hM11_pos
          linarith only [hpos, hgz0_eq, hgz0_neg]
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
        -- Main `RZ05` bound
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
          linarith only [hmul, hstep]
        have hRZ05_pos_prod : 0 < Kg * g * RZ05 x o3 o4 :=
          mul_pos (mul_pos hKg_pos hg22) hRZ05
        -- Case split on `u * u0Den ≤ g * u0Num` vs `g * u0Num < u * u0Den`
        by_cases hu_le_u0 : u * u0Den x o3 o4 ≤ g * u0Num x o3 o4
        · -- Case A (`u <= u_0 * g`): `(1 - d) * u - e * v + f * g < 0`!
          have hlin_neg : (1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g < 0 := by
            have hid : u * u0Den x o3 o4 - g * u0Num x o3 o4 =
                v47_1 o3 * ((1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g) +
                Yf x 5 1 * (u * v47_0 o4 + v * v47_1 o3 - g * v47_2 o3 o4) := by
              unfold u0Den u0Num; ring
            have h1 : v47_1 o3 * ((1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g) < 0 := by
              nlinarith only [hid, hu_le_u0, hneg_z6, he]
            by_contra hc; push Not at hc
            linarith only [h1, mul_nonneg hv1.le hc]
          -- Note: `a296_thm2` Step 4 shows `g22 * RZ05 < 0` directly from `v0*M11 - v1*M01 < 0`,
          -- `hstep3`, and `hlin_neg < 0` without `d <= 1`!
          -- Even simpler: here `K(u) >= K(u_0) > 0` doesn't even need `(C_d1)`? Wait: `(1 - d) < 0`,
          -- so `K(u) * (1 - d) * (v0*M11 - v1*M01) > 0`! That's why Case A uses `a296_thm2`'s `hRZ05_id`:
          have hgz2_eq : g22 x * z47_2 x o3 o4 - g12 x * z47_6 x o3 o4 =
              v47_1 o3 * M00 x - v47_0 o4 * M01 x := by
            unfold z47_2 z47_6 M00 M01; ring
          have hdet_id : M11 x * (v47_1 o3 * M00 x - v47_0 o4 * M01 x) -
              M01 x * (v47_1 o3 * M01 x - v47_0 o4 * M11 x) =
              v47_1 o3 * g22 x * (g00 x * M00 x + g01 x * M01 x + g02 x * M02 x) := by
            unfold M00 M01 M02 M11; ring
          have hstep3 : Yf x 4 0 * (g02 x * z47_6 x o3 o4 - g22 x * z47_0 x o3 o4) <
              Yf x 4 1 * (g22 x * z47_2 x o3 o4 - g12 x * z47_6 x o3 o4) := by
            have hM11prod : 0 < M11 x * (Yf x 4 1 * (g22 x * z47_2 x o3 o4 - g12 x * z47_6 x o3 o4) -
                Yf x 4 0 * (g02 x * z47_6 x o3 o4 - g22 x * z47_0 x o3 o4)) := by
              rw [hgz2_eq, ← neg_sub (g22 x * z47_0 x o3 o4) (g02 x * z47_6 x o3 o4), hgz0_eq]
              have hsub : M11 x * (Yf x 4 1 * (v47_1 o3 * M00 x - v47_0 o4 * M01 x) -
                  Yf x 4 0 * -(v47_0 o4 * M11 x - v47_1 o3 * M01 x)) =
                  Yf x 4 1 * (M11 x * (v47_1 o3 * M00 x - v47_0 o4 * M01 x) -
                    M01 x * (v47_1 o3 * M01 x - v47_0 o4 * M11 x)) +
                  (Yf x 4 1 * M01 x - Yf x 4 0 * M11 x) * (v47_1 o3 * M01 x - v47_0 o4 * M11 x) := by ring
              rw [hsub, hdet_id]
              have ht1 : 0 < Yf x 4 1 * (v47_1 o3 * g22 x * (g00 x * M00 x + g01 x * M01 x + g02 x * M02 x)) :=
                mul_pos hB (mul_pos (mul_pos hv1 hg22) hD)
              have ht2 : 0 ≤ (Yf x 4 1 * M01 x - Yf x 4 0 * M11 x) * (v47_1 o3 * M01 x - v47_0 o4 * M11 x) := by
                have hpos' : 0 < v47_1 o3 * M01 x - v47_0 o4 * M11 x := by linarith only [hgz0_eq, hgz0_neg]
                exact mul_nonneg hw1_ge hpos'.le
              linarith only [ht1, ht2]
            by_contra hc; push Not at hc
            nlinarith only [hM11prod, mul_nonneg hM11_pos.le (sub_nonneg.2 hc)]
          have hRZ05_id : Yf x 4 0 * g22 x * RZ05 x o3 o4 =
              (Yf x 4 0 * (1 - Yf x 5 0) * (g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4) -
                Yf x 4 0 * Yf x 5 1 * (g22 x * z47_2 x o3 o4 - g12 x * z47_6 x o3 o4)) +
              Yf x 4 0 * ((1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g) *
                (-z47_6 x o3 o4) := by
            unfold RZ05 u v g; ring
          have h12_neg : Yf x 4 0 * (1 - Yf x 5 0) * (g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4) -
              Yf x 4 0 * Yf x 5 1 * (g22 x * z47_2 x o3 o4 - g12 x * z47_6 x o3 o4) < 0 := by
            have hB12 : Yf x 4 1 * (Yf x 4 0 * (1 - Yf x 5 0) * (g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4) -
                Yf x 4 0 * Yf x 5 1 * (g22 x * z47_2 x o3 o4 - g12 x * z47_6 x o3 o4)) < 0 := by
              have hae : 0 < Yf x 4 0 * Yf x 5 1 := mul_pos ha he
              have hlt := mul_lt_mul_of_pos_left hstep3 hae
              have hcomb : Yf x 4 1 * (Yf x 4 0 * (1 - Yf x 5 0) * (g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4)) -
                  Yf x 4 0 * Yf x 5 1 * (Yf x 4 0 * (g02 x * z47_6 x o3 o4 - g22 x * z47_0 x o3 o4)) =
                  Yf x 4 0 * (Yf x 4 1 + (Yf x 4 0 * Yf x 5 1 - Yf x 4 1 * Yf x 5 0)) *
                    (g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4) := by ring
              have hpos_coeff : 0 < Yf x 4 0 * (Yf x 4 1 + (Yf x 4 0 * Yf x 5 1 - Yf x 4 1 * Yf x 5 0)) := by
                have : 0 < Yf x 4 1 + (Yf x 4 0 * Yf x 5 1 - Yf x 4 1 * Yf x 5 0) := by linarith only [hB, hH5]
                exact mul_pos ha this
              have hneg1 : Yf x 4 0 * (Yf x 4 1 + (Yf x 4 0 * Yf x 5 1 - Yf x 4 1 * Yf x 5 0)) *
                  (g22 x * z47_0 x o3 o4 - g02 x * z47_6 x o3 o4) < 0 :=
                mul_neg_of_pos_of_neg hpos_coeff hgz0_neg
              linarith only [hlt, hcomb, hneg1]
            by_contra hc; push Not at hc
            nlinarith only [hB12, mul_nonneg hB.le hc]
          have ht4_neg : Yf x 4 0 * ((1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g) * (-z47_6 x o3 o4) < 0 :=
            mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha hlin_neg) (neg_pos.2 hz6_neg)
          have hpos_prod : 0 < Yf x 4 0 * g22 x * RZ05 x o3 o4 := mul_pos (mul_pos ha hg22) hRZ05
          linarith only [hRZ05_id, h12_neg, ht4_neg, hpos_prod]
        · -- Case B (`u_0 * g < u`): use `(C_d1)` + AM-GM!
          push Not at hu_le_u0
          have hu_gt_u0 : g * u0Num x o3 o4 < u * u0Den x o3 o4 := hu_le_u0
          have hu_gt_0 : 0 < u := by
            have : 0 < u * u0Den x o3 o4 := lt_trans (mul_pos hg22 hev) hu_gt_u0
            exact (mul_pos_iff_of_pos_right hden_pos).1 this
          have hKg_lt : Kg < ((Yf x 4 1 + Yf x 4 2 - 1) - Yf x 4 0 * (u0Num x o3 o4 / u0Den x o3 o4)) * g := by
            have : (Yf x 4 0 * (u0Num x o3 o4 / u0Den x o3 o4)) * g < Yf x 4 0 * u := by
              have h1 : g * (u0Num x o3 o4 / u0Den x o3 o4) < u := by
                rw [← mul_div_assoc, div_lt_iff₀ hden_pos]; exact hu_gt_u0
              have h2 := mul_lt_mul_of_pos_left h1 ha
              linarith only [h2]
            unfold Kg; linarith only [this]
          -- Bound the first two terms of `hRZ05_bound` by `(C_d1)`:
          have ht12_le : Kg * (1 - Yf x 5 0) * (v47_0 o4 * M11 x - v47_1 o3 * M01 x) -
              Yf x 5 1 * (Yf x 4 0 * v47_1 o3 * g - Kg * v47_0 o4) * M01 x ≤ 0 := by
            have hvm : v47_1 o3 * M01 x - v47_0 o4 * M11 x < v47_1 o3 * M01 x := by
              have : 0 < v47_0 o4 * M11 x := mul_pos hv0 hM11_pos
              linarith only [this]
            have hd_pos : 0 < Yf x 5 0 - 1 := sub_pos.2 hd1
            have h1 : Kg * (1 - Yf x 5 0) * (v47_0 o4 * M11 x - v47_1 o3 * M01 x) =
                Kg * (Yf x 5 0 - 1) * (v47_1 o3 * M01 x - v47_0 o4 * M11 x) := by ring
            have h2 : Kg * (Yf x 5 0 - 1) * (v47_1 o3 * M01 x - v47_0 o4 * M11 x) ≤
                Kg * (Yf x 5 0 - 1) * (v47_1 o3 * M01 x) :=
              mul_le_mul_of_nonneg_left hvm.le (mul_nonneg hKg_pos.le hd_pos.le)
            have hmax : max 0 (Yf x 5 0 - 1) = Yf x 5 0 - 1 := max_eq_right hd_pos.le
            rw [hmax] at hcd1
            have hKg_prod : Kg * ((Yf x 5 0 - 1) * v47_1 o3 + Yf x 5 1 * v47_0 o4) ≤
                Yf x 4 0 * Yf x 5 1 * v47_1 o3 * g := by
              have hpos_f : 0 < (Yf x 5 0 - 1) * v47_1 o3 + Yf x 5 1 * v47_0 o4 :=
                add_pos (mul_pos hd_pos hv1) (mul_pos he hv0)
              have hle1 := mul_le_mul_of_nonneg_right hKg_lt.le hpos_f.le
              have hle2 := mul_le_mul_of_nonneg_right hcd1 hg22.le
              linarith only [hle1, hle2]
            have hcomb : Kg * (Yf x 5 0 - 1) * (v47_1 o3 * M01 x) -
                Yf x 5 1 * (Yf x 4 0 * v47_1 o3 * g - Kg * v47_0 o4) * M01 x =
                (Kg * ((Yf x 5 0 - 1) * v47_1 o3 + Yf x 5 1 * v47_0 o4) -
                  Yf x 4 0 * Yf x 5 1 * v47_1 o3 * g) * M01 x := by ring
            have hnonpos : (Kg * ((Yf x 5 0 - 1) * v47_1 o3 + Yf x 5 1 * v47_0 o4) -
                Yf x 4 0 * Yf x 5 1 * v47_1 o3 * g) * M01 x ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hKg_prod) hM01
            linarith only [h1, h2, hcomb, hnonpos]
          -- Now case split on `(1 - d)*u - e*v + f*g`
          by_cases hlin : (1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g ≤ 0
          · have ht3_nn : 0 ≤ Yf x 5 1 * v47_1 o3 * Yf x 4 0 * u * v ^ 2 :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg he.le hv1.le) ha.le) hu_nn) (sq_nonneg _)
            have ht4_le : Kg * ((1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g) *
                (u * v47_0 o4 + v * v47_1 o3 - g * v47_2 o3 o4) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hKg_pos.le hlin) hneg_z6.le
            have hv_pos : 0 < v := by
              -- Since `u > 0`, `hlin` gives `e * v >= (1 - d) * u + f * g`? Wait: `1 - d < 0`, so `(1 - d) * u < 0`!
              -- Wait: if `(1 - d)*u - e*v + f*g <= 0` and `1 - d < 0`, `v` could be `0`!
              -- Instead: if `v = 0`, then `hneg_z6` gives `u * v0 > g * v2`, so `u > g * (v2/v0) > g * uMax`,
              -- contradicting `Kg > 0` (`u < g * uMax`)!!
              by_contra hv0'; push Not at hv0'
              have hvz : v = 0 := le_antisymm hv0' hv_nn
              rw [hvz, zero_mul, add_zero] at hneg_z6
              have hum : u < g * uMax x := by
                unfold uMax; rw [← mul_div_assoc, lt_div_iff₀ ha]; unfold Kg at hKg_pos; linarith only [hKg_pos]
              have hum_lt : u * v47_0 o4 < g * v47_2 o3 o4 := by
                have h1 := mul_lt_mul_of_pos_right humax hv0
                rw [div_mul_cancel₀ _ hv0.ne'] at h1
                have h2 := mul_lt_mul_of_pos_left hum hv0
                have h3 := mul_lt_mul_of_pos_left h1 hg22
                linarith only [h2, h3]
              linarith only [hneg_z6, hum_lt]
            have ht3_pos : 0 < Yf x 5 1 * v47_1 o3 * Yf x 4 0 * u * v ^ 2 :=
              mul_pos (mul_pos (mul_pos (mul_pos he hv1) ha) hu_gt_0) (sq_pos_of_pos hv_pos)
            linarith only [hRZ05_bound, ht12_le, ht3_pos, ht4_le, hRZ05_pos_prod]
          · push Not at hlin
            have hv_gt_vmin : g * (v47_2 o3 o4 - v47_0 o4 * uMax x) < v * v47_1 o3 := by
              have hum : u < g * uMax x := by
                unfold uMax; rw [← mul_div_assoc, lt_div_iff₀ ha]; unfold Kg at hKg_pos; linarith only [hKg_pos]
              have h1 : u * v47_0 o4 < g * uMax x * v47_0 o4 := mul_lt_mul_of_pos_right hum hv0
              linarith only [hneg_z6, h1]
            have hvmin_pos : 0 < v47_2 o3 o4 - v47_0 o4 * uMax x := by
              have := mul_lt_mul_of_pos_right humax hv0
              rw [div_mul_cancel₀ _ hv0.ne'] at this
              linarith only [this]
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
              linarith only [hid, sq_nonneg (Yf x 5 1 * A2 - v47_1 o3 * A1)]
            have hgap_pos : 0 < u * u0Den x o3 o4 - g * u0Num x o3 o4 := sub_pos.2 hu_gt_u0
            have hgap_lt : u * u0Den x o3 o4 - g * u0Num x o3 o4 <
                g * (uMax x * u0Den x o3 o4 - u0Num x o3 o4) := by
              have hum : u < g * uMax x := by
                unfold uMax; rw [← mul_div_assoc, lt_div_iff₀ ha]; unfold Kg at hKg_pos; linarith only [hKg_pos]
              have h1 : u * u0Den x o3 o4 < g * uMax x * u0Den x o3 o4 := mul_lt_mul_of_pos_right hum hden_pos
              linarith only [h1]
            have hgap_eq : uMax x * u0Den x o3 o4 - u0Num x o3 o4 =
                Yf x 5 1 * v47_1 o3 *
                  (((1 - Yf x 5 0) * uMax x + Yf x 5 2) / Yf x 5 1 -
                    (v47_2 o3 o4 - v47_0 o4 * uMax x) / v47_1 o3) := by
              unfold u0Den u0Num; field_simp; ring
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
                sq_lt_sq' (by linarith only [h0_vmin, hv1']) hv1'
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
                  sq_lt_sq' (by linarith only [hgap_pos, hgap_lt]) hgap_lt
                exact mul_lt_mul'' hKg_lt hsq hKg_pos.le (sq_nonneg _)
              have h3 : 4 * (Yf x 5 1 * v47_1 o3) ^ 2 * Yf x 4 0 *
                    (g * (u0Num x o3 o4 / u0Den x o3 o4) *
                      (g * ((v47_2 o3 o4 - v47_0 o4 * uMax x) / v47_1 o3)) ^ 2) <
                  4 * (Yf x 5 1 * v47_1 o3) ^ 2 * Yf x 4 0 * u * v ^ 2 := by
                have hc : 0 < 4 * (Yf x 5 1 * v47_1 o3) ^ 2 * Yf x 4 0 :=
                  mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (mul_pos he hv1))) ha
                have := mul_lt_mul_of_pos_left huv_bound hc
                linarith only [this]
              linarith only [h1, h2, hpsi_g3, h3]
            have hmain_lt : Kg * (A1 * A2) < Yf x 5 1 * v47_1 o3 * Yf x 4 0 * u * v ^ 2 := by
              have : 4 * Yf x 5 1 * v47_1 o3 * (Kg * (A1 * A2)) <
                  4 * Yf x 5 1 * v47_1 o3 * (Yf x 5 1 * v47_1 o3 * Yf x 4 0 * u * v ^ 2) := by
                linarith only [hprod_lt]
              exact (mul_lt_mul_iff_right₀ h4ev1).1 this
            have hfin : Kg * g * RZ05 x o3 o4 < 0 := by
              have : Kg * ((1 - Yf x 5 0) * u - Yf x 5 1 * v + Yf x 5 2 * g) *
                  (u * v47_0 o4 + v * v47_1 o3 - g * v47_2 o3 o4) = Kg * (A1 * A2) := by
                unfold A1 A2; ring
              linarith only [hRZ05_bound, ht12_le, hmain_lt, this]
            linarith only [hfin, hRZ05_pos_prod]

/-! ### `u_36 = x 3 - x 6` closer (0-free-facet rim `0-1-2-3-4`, tilt `x 0 - x 6`) -/

def c01234 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
theorem c01234_inj : Function.Injective c01234 := by decide
theorem cyc01234 : S0xCycUD s0x_S24 c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} := by decide

/-- **A305 §2:** `u_36 = x 3 - x 6` with tilt `d = x 0 - x 6` closes `Gen.LexAny F` via
rim `0-1-2-3-4` whenever `z3 < z4` at `x 3 - x 6` (`0 < ⟪x 4 - x 3, x 3 - x 6⟫`). -/
theorem u36_close_of_z34 {s t o3 o4 o5 : ℝ} (F : S0xFac 9 s0x_S24 x)
    (h : YCham x s t o3 o4 o5) (hr1 : Yf x 3 2 < 1) (hN0 : 0 < ⟪F.N 0, x 3 - x 6⟫)
    (hz01 : 0 ≤ ⟪x 0 - x 1, x 3 - x 6⟫)
    (hz20 : 0 < ⟪x 2 - x 0, x 3 - x 6⟫)
    (hz32 : 0 < ⟪x 3 - x 2, x 3 - x 6⟫)
    (hz43 : 0 < ⟪x 4 - x 3, x 3 - x 6⟫) :
    Gen.LexAny F := by
  have hz10 : ⟪x 1, x 3 - x 6⟫ ≤ ⟪x 0, x 3 - x 6⟫ := by rw [inner_sub_left] at hz01; linarith
  have hz02 : ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ := by rw [inner_sub_left] at hz20; linarith
  have hz23 : ⟪x 2, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ := by rw [inner_sub_left] at hz32; linarith
  have hz34 : ⟪x 3, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫ := by rw [inner_sub_left] at hz43; linarith
  have h12 : ⟪x 1, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ := lt_of_le_of_lt hz10 hz02
  have h13 : ⟪x 1, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ := lt_trans h12 hz23
  have h14 : ⟪x 1, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫ := lt_trans h13 hz34
  have h03 : ⟪x 0, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ := lt_trans hz02 hz23
  have h04 : ⟪x 0, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫ := lt_trans h03 hz34
  have h24 : ⟪x 2, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫ := lt_trans hz23 hz34
  -- Facet signs at `w = x 3 - x 6` and `d = x 0 - x 6`
  have hU0 : 0 < ⟪F.N 0, x 3 - x 6⟫ := hN0
  have hU2 : 0 < ⟪F.N 2, x 3 - x 6⟫ := by
    have e5 := TailR0Cells.fac_eval_Yf F 2 5
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e5
    have key : Yf x 5 2 * ((F.f 2 (x 6) - F.f 2 (x 1)) - o5 * F.f 2 (x 1)) = 0 := by
      linear_combination (-1) * e5 + F.f 2 (x 1) * h.e5
    have k2 : F.f 2 (x 6) = (1 + o5) * F.f 2 (x 1) := by
      have := (mul_eq_zero.1 key).resolve_left h.pc5.ne'
      linarith
    have e3 := TailR0Cells.fac_eval_Yf F 2 3
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e3
    rw [F.inner_sub 2 3 6]
    have hdiff : F.f 2 (x 3) - F.f 2 (x 6) =
        (Yf x 3 0 + Yf x 3 1 + o5 * (1 - Yf x 3 2)) * (-F.f 2 (x 1)) := by
      linear_combination e3 + (Yf x 3 2 - 1) * k2
    rw [hdiff]
    have hn21 : 0 < -F.f 2 (x 1) := neg_pos.2 (F.neg 2 1 (by decide))
    have hcoeff : 0 < Yf x 3 0 + Yf x 3 1 + o5 * (1 - Yf x 3 2) :=
      add_pos (add_pos h.pa3 h.pb3) (mul_pos h.po5 (sub_pos.2 hr1))
    exact mul_pos hcoeff hn21
  have hU3 : 0 < ⟪F.N 3, x 3 - x 6⟫ := by
    rw [F.inner_sub 3 3 6, F.zero 3 3 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have hU6 : 0 < ⟪F.N 6, x 3 - x 6⟫ := by
    rw [F.inner_sub 6 3 6, F.zero 6 3 (by decide)]; linarith [F.neg 6 6 (by decide)]
  have hD1 : ⟪F.N 1, x 3 - x 6⟫ < 0 := by
    rw [F.inner_sub 1 3 6, F.zero 1 6 (by decide), sub_zero]; exact F.neg 1 3 (by decide)
  have hD4 : ⟪F.N 4, x 3 - x 6⟫ < 0 := by
    rw [F.inner_sub 4 3 6, F.zero 4 6 (by decide), sub_zero]; exact F.neg 4 3 (by decide)
  have hD5 : ⟪F.N 5, x 3 - x 6⟫ < 0 := by
    rw [F.inner_sub 5 3 6, F.zero 5 6 (by decide), sub_zero]; exact F.neg 5 3 (by decide)
  have h7w : ⟪F.N 7, x 3 - x 6⟫ = 0 := by
    rw [F.inner_sub 7 3 6, F.zero 7 3 (by decide), F.zero 7 6 (by decide), sub_self]
  have h8w : ⟪F.N 8, x 3 - x 6⟫ = 0 := by
    rw [F.inner_sub 8 3 6, F.zero 8 3 (by decide), F.zero 8 6 (by decide), sub_self]
  have h7d : ⟪F.N 7, x 0 - x 6⟫ < 0 := by
    rw [F.inner_sub 7 0 6, F.zero 7 6 (by decide), sub_zero]; exact F.neg 7 0 (by decide)
  have h8d : ⟪F.N 8, x 0 - x 6⟫ < 0 := by
    rw [F.inner_sub 8 0 6, F.zero 8 6 (by decide), sub_zero]; exact F.neg 8 0 (by decide)
  refine Minimality.GenQuad.lexAny_of_clauses F (by decide) c01234_inj cyc01234 (x 3 - x 6) (x 0 - x 6) 0
    (fun t ht => by
      fin_cases t <;> simp at ht ⊢
      · exact Or.inl hU0
      · exact Or.inl hU2
      · exact Or.inl hU3
      · exact Or.inl hU6)
    (fun t ht => by
      fin_cases t <;> simp at ht ⊢
      · exact Or.inl (neg_pos.2 hD1)
      · exact Or.inl (neg_pos.2 hD4)
      · exact Or.inl (neg_pos.2 hD5)
      · exact Or.inr ⟨neg_eq_zero.2 h7w, Or.inl (neg_pos.2 h7d)⟩
      · exact Or.inr ⟨neg_eq_zero.2 h8w, Or.inl (neg_pos.2 h8d)⟩)
    (fun B b' c' d' hb' hbc hcd hd5 => by
      rcases (by omega : (b' = 1 ∧ c' = 2 ∧ d' = 3) ∨ (b' = 1 ∧ c' = 2 ∧ d' = 4) ∨
        (b' = 1 ∧ c' = 3 ∧ d' = 4) ∨ (b' = 2 ∧ c' = 3 ∧ d' = 4)) with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        fin_cases B <;> dsimp only [c01234]
      -- (1,2,3)
      · exact Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 h03))))
      · exact Or.inl (Or.inl (sub_pos.2 h12))
      · exact Or.inl (Or.inl (sub_pos.2 hz23))
      · exact Or.inl (Or.inl (sub_pos.2 hz34))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 h12))))
      -- (1,2,4)
      · exact Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 h04))))
      · exact Or.inl (Or.inl (sub_pos.2 h12))
      · exact Or.inl (Or.inl (sub_pos.2 hz23))
      · exact Or.inl (Or.inl (sub_pos.2 hz34))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 h13))))
      -- (1,3,4)
      · exact Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 h04))))
      · exact Or.inl (Or.inl (sub_pos.2 h12))
      · exact Or.inl (Or.inl (sub_pos.2 hz23))
      · exact Or.inl (Or.inl (sub_pos.2 hz34))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 hz23))))
      -- (2,3,4)
      · exact Or.inl (Or.inl (sub_pos.2 hz02))
      · exact Or.inl (Or.inl (sub_pos.2 h13))
      · exact Or.inl (Or.inl (sub_pos.2 h24))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 h12))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 hz23)))))

/-! ### Narrowed Pieces 2 & 4 (`TailResidueRAll3` and `R0WedgeE1Neg4`) -/

/-- Narrowed Piece 2 + Q45-residue-R residual: replaces `PsiCond` with `PsiCondExt`. -/
def TailResidueRAll3 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ClassC x F → ¬ CellK2 x →
      0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → Yf x 4 2 ≤ Yf x 3 2 → 0 ≤ Lam2 x →
      U47Open' x F → ¬ IsRupert (univ.image x) →
      ∀ (b246 b146 : ℝ³),
        ⟪x 4 - x 2, b246⟫ = 0 → ⟪x 6 - x 2, b246⟫ = 0 → 0 < ⟪x 1 - x 2, b246⟫ →
        ⟪x 4 - x 1, b146⟫ = 0 → ⟪x 6 - x 1, b146⟫ = 0 → 0 < ⟪x 0 - x 1, b146⟫ →
        ((Phi x (omega3 x) (omega4 x) < 0 ∧ ¬ PsiCondExt x (omega3 x) (omega4 x)) ∨
          RZ05 x (omega3 x) (omega4 x) ≤ 0 ∨
          RZ06 x (omega3 x) (omega4 x) ≤ 0 ∨
          1 ≤ Yf x 3 2 ∨
          0 ≤ Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1 ∨
          0 < ⟪F.N 4, b146⟫ ∨
          T146Tie436 F b146 ∨
          0 ≤ ⟪F.N 7, b246⟫ ∨
          T246CellPPTieResid F b246) → False

theorem RAll2_of_3 (h4 : TailResidueRAll3) : TailResidueRAll2 := by
  intro x F s t hdom hT hCl hK hLD hpa hcr hL2 hU hnot b246 b146 hb4 hb6 h1 hb14 hb16 h0 hdisj
  have C := tailCtx_of hdom hT
  apply h4 x F s t hdom hT hCl hK hLD hpa hcr hL2 hU hnot b246 b146 hb4 hb6 h1 hb14 hb16 h0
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
    · by_cases hPsi : PsiCondExt x (omega3 x) (omega4 x)
      · have C24 := T24.chamber24_of_hole hdom
        have hc1 : Yf x 4 2 < 1 := lt_of_le_of_lt hcr hr1
        have hXE1 : 0 ≤ X_E1 x := X_E1_nonneg_of_T246 F hb4 hb6 h1 f5
        have B : ResidueRWindow.Basis x := ⟨C.facts.hY0, C.facts.hY1, C.facts.hY2, C.facts.hY6⟩
        have hbU := ResidueRShape.bU_pos B C24.cham hT hK hpa hcr
        have hw1 : wv1 x b146 < 0 :=
          a305_thm1 F hdom.1 C24.cham hXE1 hRZ5 hRZ6 hH5 hbU hPsi hc1 hb14 hb16 h0
        have hn5 : ⟪F.N 5, b146⟫ < 0 :=
          TriView146.t146_n5_neg F hdom.1 hc1 hb14 hb16 h0 hb4 hb6 h1 f5
        have hw0 : 0 < wv0 x b146 := (wv0_pos_iff_f126_neg F b146).2 hn5
        have hD : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
          have := hCl.hD; rw [Dcls_eq C.facts] at this; exact this.le
        have hLex := t146_close_of_n4_nonpos F hdom hT C hK hpa hcr hr1 hD hXE1 hb14 hb16 h0 hw0 hw1 hf4 hnt
        exact False.elim (hnot (T24.EM.isRupert_of_lexAny F hLex))
      · exact Or.inl ⟨hPhi, hPsi⟩
    · push Not at hPhi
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

/-- Narrowed Piece 4 (`R0`) residual: replaces `PsiCond` with `PsiCondExt` and adds `⟪x 4 - x 3, x 3 - x 6⟫ ≤ 0`. -/
def R0WedgeE1Neg4 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      ¬ CellK2 x → 0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → 0 ≤ Lam2 x →
      ¬ IsRupert (univ.image x) →
      0 ≤ ⟪x 0 - x 1, x 3 - x 6⟫ → 0 ≤ ⟪x 0 - x 4, x 3 - x 6⟫ →
      0 < ⟪x 2 - x 0, x 3 - x 6⟫ → 0 < ⟪x 3 - x 2, x 3 - x 6⟫ →
      (Yf x 3 2 < 1 → ⟪x 4 - x 3, x 3 - x 6⟫ ≤ 0) →
      (∀ q ∈ diagPairs, ⟪x (cI2 q.1) - x (cI2 q.2), rA x⟫ ≤ 0) →
      (∀ q ∈ diagPairs, 0 ≤ ⟪x (cI1 q.1) - x (cI1 q.2), V47 x⟫) →
      (∀ q ∈ diagPairs, 0 ≤ ((Gm x) *ᵥ wBv_Y x) ⬝ᵥ (Yf x (cI1 q.1) - Yf x (cI1 q.2))) →
      ∀ (b246 b146 : ℝ³),
        ⟪x 4 - x 2, b246⟫ = 0 → ⟪x 6 - x 2, b246⟫ = 0 → 0 < ⟪x 1 - x 2, b246⟫ →
        ⟪x 4 - x 1, b146⟫ = 0 → ⟪x 6 - x 1, b146⟫ = 0 → 0 < ⟪x 0 - x 1, b146⟫ →
        ((Phi x (omega3 x) (omega4 x) < 0 ∧ ¬ PsiCondExt x (omega3 x) (omega4 x)) ∨
          RZ05 x (omega3 x) (omega4 x) ≤ 0 ∨
          RZ06 x (omega3 x) (omega4 x) ≤ 0 ∨
          1 ≤ Yf x 3 2 ∨
          0 ≤ Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1 ∨
          0 < ⟪F.N 4, b146⟫ ∨
          T146Tie436 F b146 ∨
          T246TieResid F b246) → False

theorem R0WedgeE1Neg3_of_4 (h4 : R0WedgeE1Neg4) : R0WedgeE1Neg3 := by
  intro x F s t hdom hT h0' hD0 hK hLD hpa hL2 hnot f01 f04 f02 f23 hrA hV47 hwBv
    b246 b146 hb4 hb6 h1 hb14 hb16 h0 hdisj
  by_cases hz : Yf x 3 2 < 1 ∧ 0 < ⟪x 4 - x 3, x 3 - x 6⟫
  · have C24 := T24.chamber24_of_hole hdom
    exact hnot (T24.EM.isRupert_of_lexAny F (u36_close_of_z34 F C24.cham hz.1 h0' f01 f02 f23 hz.2))
  · have hz43 : Yf x 3 2 < 1 → ⟪x 4 - x 3, x 3 - x 6⟫ ≤ 0 := fun hr1_lt =>
      not_lt.1 fun hlt => hz ⟨hr1_lt, hlt⟩
    have C := tailCtx_of hdom hT
    apply h4 x F s t hdom hT h0' hD0 hK hLD hpa hL2 hnot f01 f04 f02 f23 hz43 hrA hV47 hwBv
      b246 b146 hb4 hb6 h1 hb14 hb16 h0
    rcases hdisj with hPhi | hRZ5 | hRZ6 | hr1 | hH5 | hf4 | hnt | htie
    · by_cases hPsi : PsiCondExt x (omega3 x) (omega4 x)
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
            a305_thm1 F hdom.1 C24.cham hXE1 hRZ5 hRZ6 hH5 hbU hPsi hc1 hb14 hb16 h0
          have hn5 : ⟪F.N 5, b146⟫ < 0 :=
            TriView146.t146_n5_neg F hdom.1 hc1 hb14 hb16 h0 hb4 hb6 h1 f5
          have hw0 : 0 < wv0 x b146 := (wv0_pos_iff_f126_neg F b146).2 hn5
          have hLex := t146_close_of_n4_nonpos F hdom hT C hK hpa hcr hr1 hD.ge hXE1 hb14 hb16 h0 hw0 hw1 hf4 hnt
          exact False.elim (hnot (T24.EM.isRupert_of_lexAny F hLex))
      · exact Or.inl ⟨hPhi.1, hPsi⟩
    · exact Or.inr (Or.inl hRZ5)
    · exact Or.inr (Or.inr (Or.inl hRZ6))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hr1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hH5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf4)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hnt))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htie))))))

end Minimality.ResidueRT146e
