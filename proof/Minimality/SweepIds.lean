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

/-- `[ID-W7-06]`: `o3 * (z0 - z6) = t * ((g00 + o3 g01) - g02 - o3 g12)
  + (o3 - t) * ((g00 - g02) - o3 (g22 - g02))`. -/
theorem id_w7_06 (x : Fin 7 → ℝ³) (t : ℝ) :
    omega3 x * (⟪x 0 - x 1, w7 x t⟫ - ⟪x 6 - x 1, w7 x t⟫) =
      t * ((Gm x 0 0 + omega3 x * Gm x 0 1) - Gm x 0 2 - omega3 x * Gm x 1 2) +
      (omega3 x - t) * ((Gm x 0 0 - Gm x 0 2) - omega3 x * (Gm x 2 2 - Gm x 0 2)) := by
  rw [z0_g, z6_g]; ring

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

/-! ### 3. The 5-cycle criterion on `0 4 6 2 5` -/

/-! ### 4. The sweep dichotomy -/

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

private theorem c4_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 4 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 4
  rw [show Yf x 4 2 = oblX6 x 4 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 4) (by decide)

end Minimality.SweepIds
