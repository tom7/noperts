module

public import Minimality.ChainTails6

/-!
# ChainTails7 — Eliminating `c2_025 = 0` from `G11b_rem3`, `G12_12a_rem3`, `G12_12b_rem2` (`HT240`)

1. `c2_zero_forces_n4_V025_nonpos`: under `OB1 x`, `CbarIn x`, `0 ≤ c1_025 x`, `c2_025 x = 0`,
   and `⟪F.N 4, V012 x⟫ ≤ 0`, `(N4)` forces `⟪F.N 4, V025 x⟫ ≤ 0`, so either `⟪F.N 4, V025 x⟫ = 0`
   (already in `LC025Tie x F`) or `⟪F.N 4, V025 x⟫ < 0` (closed by `v025_026_contra` when
   `0 < ⟪F.N 1, V025 x⟫`, `0 < ⟪F.N 5, V025 x⟫`, `⟪F.N 7, V025 x⟫ < 0`).
2. `ChainTailG11b_rem4`, `ChainTailG12_12a_rem4`, `ChainTailG12_12b_rem3`: drop `c2_025 = 0` /
   `c2_025' = 0` and expose `0 < ⟪F.N 1, V025 x⟫` / `0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫`
   from `g9_016_up`.
3. `coreRest_of_tails7`: assembles `CoreRest` from the narrowed leaf goals.
-/

namespace Minimality.ChainTails7

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Sym Minimality.T24.Kenobi Minimality.T24.Z0
open Minimality.T24.ChamberAssembly
open Minimality.Frame Minimality.CoverOB1 Minimality.TailK2Close
open Minimality.FootView012 Minimality.FootView012b
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
open Minimality.MuReciprocal
open Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
open Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails5
open Minimality.ChainTails6

private theorem yf_p41' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) : 0 < Yf x 4 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 4
  have h0 : Yf x 4 0 = oblX0 x 4 := by simp [Yf, hob]
  have h1 : Yf x 4 1 = oblX2 x 4 := by simp [Yf, hob]
  have h2 : Yf x 4 2 = oblX6 x 4 := by simp [Yf, hob]
  have ho4 : 0 < (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 := by rw [h0, h1, h2]; exact hC.2.1
  rcases div_pos_iff.mp ho4 with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exfalso; linarith [(Minimality.T24.M4.type24OfFac F).X2_pos (v := 4) (by decide)]

private theorem yf_p52' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) : 0 < Yf x 5 2 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 5
  have h0 : Yf x 5 0 = oblX0 x 5 := by simp [Yf, hob]
  have h1 : Yf x 5 1 = oblX2 x 5 := by simp [Yf, hob]
  have h2 : Yf x 5 2 = oblX6 x 5 := by simp [Yf, hob]
  have ho5 : 0 < (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by rw [h0, h1, h2]; exact hC.2.2.1
  rcases div_pos_iff.mp ho5 with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exfalso; linarith [(Minimality.T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)]

private theorem n4_V025_alg' (g00 g11 g22 u01 u02 u12 b f O4 O5 : ℝ)
    (hb : b ≠ 0) (hf : f ≠ 0) :
    let w0 := w0G g00 g11 g22 u01 u02 u12
    let w1 := w1G g00 g11 g22 u01 u02 u12
    let w2 := w2G g00 g11 g22 u01 u02 u12
    let A := g11 + u01
    let B := g00 + u01
    let delta := u02 - u12
    let c1 := w0 + w1 - (O5 / f) * w2
    let c2 := w0 + w2 - (O4 / b) * w1
    let n4V5 := -(A * b * (O5 + f) + B * (b * f - O4 * O5) + (b + O4) * f * delta)
    w2 * n4V5 = f * (c1 * (b * A - O4 * B) - (A + B) * b * c2) := by
  dsimp only [w0G, w1G, w2G]
  field_simp [hb, hf]; ring

private theorem n4_V012_eq' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Yf x 4 1 * ⟪F.N 4, V012 x⟫ = (-F.f 4 (x 1)) *
      (Yf x 4 1 * (Gm x 1 1 - Gm x 0 1) -
        (Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 - Gm x 0 1)) := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have h42 : Yf x 4 1 * ⟪F.N 4, x 2 - x 1⟫ = -(Yf x 4 0 + Yf x 4 2 - 1) * (-F.f 4 (x 1)) := by
    have h4 := Minimality.Frame.frame_eq x 1 0 2 6 hE 4
    have hsub : x 4 - x 1 =
        Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h4
    have hdot := congrArg (fun v => ⟪F.N 4, v⟫) hsub
    have h4ev : F.f 4 (x 4) - F.f 4 (x 1) =
        Yf x 4 0 * (F.f 4 (x 0) - F.f 4 (x 1)) + Yf x 4 1 * (F.f 4 (x 2) - F.f 4 (x 1)) +
          Yf x 4 2 * (F.f 4 (x 6) - F.f 4 (x 1)) := by
      simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h4ev
    rw [F.inner_sub]; linear_combination -h4ev
  have h40 : ⟪F.N 4, x 0 - x 1⟫ = -F.f 4 (x 1) := by
    rw [F.inner_sub, F.zero 4 0 (by decide), zero_sub]
  have hdot : ⟪F.N 4, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) * ⟪F.N 4, x 0 - x 1⟫ +
      (Gm x 0 0 - Gm x 0 1) * ⟪F.N 4, x 2 - x 1⟫ := by
    rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hmul : Yf x 4 1 * ⟪F.N 4, V012 x⟫ =
      (Gm x 1 1 - Gm x 0 1) * (Yf x 4 1 * ⟪F.N 4, x 0 - x 1⟫) +
      (Gm x 0 0 - Gm x 0 1) * (Yf x 4 1 * ⟪F.N 4, x 2 - x 1⟫) := by
    linear_combination Yf x 4 1 * hdot
  rw [hmul, h40, h42]; ring

private theorem n4_V025_eq' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hf : Yf x 5 2 ≠ 0) :
    Yf x 4 1 * ⟪F.N 4, V025 x⟫ = (-F.f 4 (x 1)) *
      (-((Gm x 1 1 - Gm x 0 1) * Yf x 4 1 * ((Yf x 5 0 + Yf x 5 1 - 1) + Yf x 5 2) +
         (Gm x 0 0 - Gm x 0 1) * (Yf x 4 1 * Yf x 5 2 -
           (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1)) +
         (Yf x 4 1 + (Yf x 4 0 + Yf x 4 2 - 1)) * Yf x 5 2 * ((-Gm x 0 2) - (-Gm x 1 2)))) := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have h42 : Yf x 4 1 * ⟪F.N 4, x 2 - x 1⟫ = -(Yf x 4 0 + Yf x 4 2 - 1) * (-F.f 4 (x 1)) := by
    have h4 := Minimality.Frame.frame_eq x 1 0 2 6 hE 4
    have hsub : x 4 - x 1 =
        Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h4
    have hdot := congrArg (fun v => ⟪F.N 4, v⟫) hsub
    have h4ev : F.f 4 (x 4) - F.f 4 (x 1) =
        Yf x 4 0 * (F.f 4 (x 0) - F.f 4 (x 1)) + Yf x 4 1 * (F.f 4 (x 2) - F.f 4 (x 1)) +
          Yf x 4 2 * (F.f 4 (x 6) - F.f 4 (x 1)) := by
      simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h4ev
    rw [F.inner_sub]; linear_combination -h4ev
  have h40 : ⟪F.N 4, x 0 - x 1⟫ = -F.f 4 (x 1) := by
    rw [F.inner_sub, F.zero 4 0 (by decide), zero_sub]
  have h46 : ⟪F.N 4, x 6 - x 1⟫ = -F.f 4 (x 1) := by
    rw [F.inner_sub, F.zero 4 6 (by decide), zero_sub]
  have hdot : ⟪F.N 4, V025 x⟫ =
      -(Yf x 5 2 * (A025 x * o5_of x + delta012 x)) * ⟪F.N 4, x 0 - x 1⟫ -
      (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) * ⟪F.N 4, x 2 - x 1⟫ -
      (Yf x 5 2 * (A025 x + B025 x)) * ⟪F.N 4, x 6 - x 1⟫ := by
    rw [V025, Minimality.TailR0Cells.emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have ho5 : Yf x 5 2 * o5_of x = Yf x 5 0 + Yf x 5 1 - 1 := by
    rw [o5_of]; field_simp [hf]
  have hmul : Yf x 4 1 * ⟪F.N 4, V025 x⟫ =
      -(Yf x 5 2 * (A025 x * o5_of x + delta012 x)) * (Yf x 4 1 * ⟪F.N 4, x 0 - x 1⟫) -
      (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) * (Yf x 4 1 * ⟪F.N 4, x 2 - x 1⟫) -
      (Yf x 5 2 * (A025 x + B025 x)) * (Yf x 4 1 * ⟪F.N 4, x 6 - x 1⟫) := by
    linear_combination Yf x 4 1 * hdot
  rw [hmul, h40, h42, h46]
  dsimp only [A025, B025, delta012]
  linear_combination (-F.f 4 (x 1)) *
    ((Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 - Gm x 0 1) - Yf x 4 1 * (Gm x 1 1 - Gm x 0 1)) * ho5

/-- Under `OB1 x`, `CbarIn x`, `0 ≤ c1_025 x`, `c2_025 x = 0`, and `⟪F.N 4, V012 x⟫ ≤ 0`,
`(N4)` forces `⟪F.N 4, V025 x⟫ ≤ 0`. -/
public theorem c2_zero_forces_n4_V025_nonpos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x)
    (hc1 : 0 ≤ c1_025 x) (hc2z : c2_025 x = 0) (hF4_le : ⟪F.N 4, V012 x⟫ ≤ 0) :
    ⟪F.N 4, V025 x⟫ ≤ 0 := by
  have hb : 0 < Yf x 4 1 := yf_p41' F hC
  have hf : 0 < Yf x 5 2 := yf_p52' F hC
  have hg00 : 0 < Gm x 0 0 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hg11 : 0 < Gm x 1 1 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hg22 : 0 < Gm x 2 2 := by
    simpa [Gm, frameGram] using real_inner_self_pos.mpr
      (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hu01 : 0 ≤ -Gm x 0 1 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.1
  have hu02 : 0 ≤ -Gm x 0 2 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.1
  have hu12 : 0 ≤ -Gm x 1 2 := by simpa [Gm, frameGram] using neg_nonneg.mpr hO.2.2
  have hdet : 0 < detG3 (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) := by
    have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
    have hG : Matrix.transpose (frameE x 1 0 2 6) * frameE x 1 0 2 6 = Gm x := by
      ext a b'; simp [Gm, frameGram, Matrix.mul_apply, Fin.sum_univ_three, frameE, PiLp.inner_apply]; ring
    have hdet_pos : 0 < (Gm x).det := by
      rw [← hG, Matrix.det_mul, Matrix.det_transpose]; exact mul_self_pos.mpr hE
    have hs10 : Gm x 1 0 = Gm x 0 1 := by
      simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 1) 0).symm
    have hs20 : Gm x 2 0 = Gm x 0 2 := by
      simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 0).symm
    have hs21 : Gm x 2 1 = Gm x 1 2 := by
      simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
    have hdet_eq : detG3 (Gm x 0 0) (Gm x 1 1) (Gm x 2 2)
        (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) = (Gm x).det := by
      rw [Matrix.det_fin_three, hs10, hs20, hs21]; dsimp only [detG3]; ring
    rw [hdet_eq]; exact hdet_pos
  have hM22 : 0 < Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2 := by
    have hmul : Gm x 2 2 * (Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2) =
        detG3 (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) +
        (-Gm x 0 2) * (Gm x 1 1 * (-Gm x 0 2) + (-Gm x 0 1) * (-Gm x 1 2)) +
        (-Gm x 1 2) * (Gm x 0 0 * (-Gm x 1 2) + (-Gm x 0 1) * (-Gm x 0 2)) := by
      dsimp only [detG3]; ring
    have hp1 : 0 ≤ Gm x 1 1 * (-Gm x 0 2) + (-Gm x 0 1) * (-Gm x 1 2) :=
      add_nonneg (mul_nonneg hg11.le hu02) (mul_nonneg hu01 hu12)
    have hp2 : 0 ≤ Gm x 0 0 * (-Gm x 1 2) + (-Gm x 0 1) * (-Gm x 0 2) :=
      add_nonneg (mul_nonneg hg00.le hu12) (mul_nonneg hu01 hu02)
    have hrhs : 0 < Gm x 2 2 * (Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2) := by
      rw [hmul]; linarith [mul_nonneg hu02 hp1, mul_nonneg hu12 hp2]
    exact pos_of_mul_pos_right hrhs hg22.le
  have hA : 0 < Gm x 1 1 + (-Gm x 0 1) := by linarith
  have hB : 0 < Gm x 0 0 + (-Gm x 0 1) := by linarith
  have hw2 : 0 < w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) := by
    dsimp only [w2G]; linarith [mul_nonneg hA.le hu02, mul_nonneg hB.le hu12]
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hid : w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) *
      (Yf x 4 1 * ⟪F.N 4, V025 x⟫) =
      Yf x 5 2 * (-F.f 4 (x 1)) *
        (c1_025 x * (Yf x 4 1 * (Gm x 1 1 - Gm x 0 1) -
            (Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 - Gm x 0 1)) -
         ((Gm x 1 1 + (-Gm x 0 1)) + (Gm x 0 0 + (-Gm x 0 1))) * Yf x 4 1 * c2_025 x) := by
    rw [n4_V025_eq' F hf.ne']
    have halg := n4_V025_alg' (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2)
      (Yf x 4 1) (Yf x 5 2) (Yf x 4 0 + Yf x 4 2 - 1) (Yf x 5 0 + Yf x 5 1 - 1) hb.ne' hf.ne'
    have hc1_eq : c1_025 x = w0G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) +
        w1G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) -
        ((Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2) *
          w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) := rfl
    have hc2_eq : c2_025 x = w0G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) +
        w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) -
        ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) *
          w1G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) := rfl
    rw [hc1_eq, hc2_eq]
    linear_combination (-F.f 4 (x 1)) * halg
  have hsc_le : Yf x 4 1 * (Gm x 1 1 - Gm x 0 1) -
      (Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 - Gm x 0 1) ≤ 0 := by
    have h4 := n4_V012_eq' F
    have hmul : Yf x 4 1 * ⟪F.N 4, V012 x⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le hF4_le
    rw [h4] at hmul
    by_contra hlt; push Not at hlt
    linarith [mul_pos hk4 hlt]
  rw [hc2z, mul_zero, sub_zero] at hid
  have hrhs_le : Yf x 5 2 * (-F.f 4 (x 1)) *
      (c1_025 x * (Yf x 4 1 * (Gm x 1 1 - Gm x 0 1) -
          (Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 - Gm x 0 1))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hf hk4).le (mul_nonpos_of_nonneg_of_nonpos hc1 hsc_le)
  have hlhs_le : w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) *
      (Yf x 4 1 * ⟪F.N 4, V025 x⟫) ≤ 0 := by linarith
  by_contra hpos; push Not at hpos
  linarith [mul_pos hw2 (mul_pos hb hpos)]

private theorem s4p_of_s5_pi24' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    S5_num (x ∘ pi24) = S4'_num x := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hE' := Minimality.T24.TailCerts.frameE_det_ne_of_fac (sym24 F)
  have hu' := Minimality.Frame.frame_eq (x ∘ pi24) 1 0 2 6 hE' 5
  have hv := Minimality.Frame.frame_eq x 1 0 2 6 hE 4
  have hemb : Minimality.RimCell.emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) =
      Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x 4) := by
    have h1x : (x ∘ pi24) 1 = x 1 := rfl
    have h5x : (x ∘ pi24) 5 = x 4 := rfl
    rw [h5x, h1x] at hu'
    exact add_left_cancel (hu'.symm.trans hv)
  have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) =
      Matrix.mulVec (frameE x 1 0 2 6) (Yf x 4) := congrArg WithLp.ofLp hemb
  let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) 5 0, Yf (x ∘ pi24) 5 2, Yf (x ∘ pi24) 5 1]
  have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
      Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
      Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
  have hzu : z = Yf x 4 := by
    have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  have hs21 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
  have h50 : Yf (x ∘ pi24) 5 0 = Yf x 4 0 := congrFun hzu 0
  have h51 : Yf (x ∘ pi24) 5 1 = Yf x 4 2 := congrFun hzu 2
  have h52 : Yf (x ∘ pi24) 5 2 = Yf x 4 1 := congrFun hzu 1
  dsimp only [S5_num, S4'_num]
  rw [h50, h51, h52,
    show Gm (x ∘ pi24) 0 0 = Gm x 0 0 from rfl,
    show Gm (x ∘ pi24) 1 1 = Gm x 2 2 from rfl,
    show Gm (x ∘ pi24) 0 1 = Gm x 0 2 from rfl,
    show Gm (x ∘ pi24) 0 2 = Gm x 0 1 from rfl,
    show Gm (x ∘ pi24) 1 2 = Gm x 2 1 from rfl, hs21]

/-- Narrowed `ChainTailG11b_rem3`: eliminates `c2_025 = 0` / `c2_025' = 0` via `(N4)` + `v025_026_contra`
and exposes `0 < ⟪F.N 1, V025 x⟫` / `0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫`. -/
@[expose] public def ChainTailG11b_rem4 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    BoxL2 x F → BoxR2 x F →
    (LC126Fail x F ∨ LC126Tie x F) →
    (⟪F.N 7, V025 x⟫ < 0 ∨ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0) →
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) →
    (0 < ⟪F.N 5, V025 x⟫ ∨ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫) →
    ((0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
      ((c1_025 x < 0 ∧ 0 < S5_num x) ∨
       (c2_025 x < 0 ∧ 0 < S4'_num x) ∨
       LC025Tie x F)) ∨
     (0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x) ∨
       (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x) ∨
       LC025Tie (x ∘ pi24) (sym24 F)))) →
    False

public theorem chainTailG11b_rem3_of_rem4 (h11b : ChainTailG11b_rem4) :
    ChainTailG11b_rem3 := by
  intro x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos hdisj
  have hO := hCR.1
  have hC := cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
  have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
  have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
  rcases hdisj with ⟨hf5, hf7, hRest⟩ | ⟨hf5', hf7', hRest'⟩
  · have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' (yf_p52' F hC) hR2.1
    rcases hRest with hc1 | hc2 | hc2z | htie
    · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos (Or.inl ⟨hf1, hf5, hf7, Or.inl hc1⟩)
    · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos (Or.inl ⟨hf1, hf5, hf7, Or.inr (Or.inl hc2)⟩)
    · by_cases htie : LC025Tie x F
      · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos (Or.inl ⟨hf1, hf5, hf7, Or.inr (Or.inr htie)⟩)
      · by_cases hc1 : c1_025 x < 0
        · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
            (Or.inl ⟨hf1, hf5, hf7, Or.inl ⟨hc1, c1_neg_forces_s5_pos F hO hC hc1⟩⟩)
        · push Not at hc1
          have h4v_le := c2_zero_forces_n4_V025_nonpos F hO hC hc1 hc2z hL2.1
          rcases eq_or_lt_of_le h4v_le with h4z | h4lt
          · exact htie (Or.inr (Or.inl h4z))
          · exact v025_026_contra hCR hf1 hf5 h4lt hf7 htie
    · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos (Or.inl ⟨hf1, hf5, hf7, Or.inr (Or.inr htie)⟩)
  · have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
      g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52' (sym24 F) hC')
        (by rw [hsym4, hpi]; exact hL2.1)
    rcases hRest' with hc1' | hc2' | hc2z' | htie'
    · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos (Or.inr ⟨hf1', hf5', hf7', Or.inl hc1'⟩)
    · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos (Or.inr ⟨hf1', hf5', hf7', Or.inr (Or.inl hc2')⟩)
    · by_cases htie' : LC025Tie (x ∘ pi24) (sym24 F)
      · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos (Or.inr ⟨hf1', hf5', hf7', Or.inr (Or.inr htie')⟩)
      · by_cases hc1' : c1_025 (x ∘ pi24) < 0
        · have hs4p : 0 < S4'_num x := by
            rw [← s4p_of_s5_pi24' F]
            exact c1_neg_forces_s5_pos (sym24 F) hO' hC' hc1'
          exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
            (Or.inr ⟨hf1', hf5', hf7', Or.inl ⟨hc1', hs4p⟩⟩)
        · push Not at hc1'
          have h4vp_le := c2_zero_forces_n4_V025_nonpos (sym24 F) hO' hC' hc1' hc2z' hR2.1
          rcases eq_or_lt_of_le h4vp_le with h4z' | h4lt'
          · exact htie' (Or.inr (Or.inl h4z'))
          · exact v025_026_contra_pi24 hCR hFC' hf1' hf5' h4lt' hf7' htie'
    · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos (Or.inr ⟨hf1', hf5', hf7', Or.inr (Or.inr htie')⟩)

/-- Narrowed `ChainTailG12_12a_rem3`: eliminates `c2_025 = 0` / `c2_025' = 0` via `(N4)` + `v025_026_contra`
and exposes `0 < ⟪F.N 1, V025 x⟫` / `0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫`. -/
@[expose] public def ChainTailG12_12a_rem4 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((BoxL1 x F ∧ BoxR2 x F ∧ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧
      ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x) ∨
       (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x) ∨
       LC025Tie (x ∘ pi24) (sym24 F) ∨
       (⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ≤ 0 ∧ 0 < ⟪F.N 4, V126 x⟫ ∧
        ⟪F.N 2, V126 x⟫ ≤ 0 ∧ 0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧
        0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫))) ∨
     (BoxL2 x F ∧ BoxR1 x F ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
      0 < ⟪F.N 1, V025 x⟫ ∧
      ((c1_025 x < 0 ∧ 0 < S5_num x) ∨
       (c2_025 x < 0 ∧ 0 < S4'_num x) ∨
       LC025Tie x F ∨
       (⟪F.N 5, V025 x⟫ ≤ 0 ∧ 0 < ⟪F.N 2, V126 x⟫ ∧
        ⟪F.N 4, V126 x⟫ ≤ 0 ∧ 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧
        0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪F.N 1, V025 x⟫)))) → False

public theorem chainTailG12_12a_rem3_of_rem4 (h12a : ChainTailG12_12a_rem4) :
    ChainTailG12_12a_rem3 := by
  intro x F s t hCR hFC' hFail126 hdisj
  have hO := hCR.1
  have hC := cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
  have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
  have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
  rcases hdisj with ⟨hL1, hR2, hDown, hRest⟩ | ⟨hL2, hR1, hDown, hRest⟩
  · have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
      g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52' (sym24 F) hC')
        (by rw [hsym4, hpi]; exact hL1.1)
    rcases hRest with hc1 | hc2 | hc2z' | htie' | hrem
    · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, hf1', Or.inl hc1⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, hf1', Or.inr (Or.inl hc2)⟩)
    · by_cases htie' : LC025Tie (x ∘ pi24) (sym24 F)
      · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, hf1', Or.inr (Or.inr (Or.inl htie'))⟩)
      · by_cases hc1' : c1_025 (x ∘ pi24) < 0
        · have hs4p : 0 < S4'_num x := by
            rw [← s4p_of_s5_pi24' F]
            exact c1_neg_forces_s5_pos (sym24 F) hO' hC' hc1'
          exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, hf1', Or.inl ⟨hc1', hs4p⟩⟩)
        · push Not at hc1'
          by_cases hf5' : 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫
          · have h4vp_le := c2_zero_forces_n4_V025_nonpos (sym24 F) hO' hC' hc1' hc2z' hR2.1
            rcases eq_or_lt_of_le h4vp_le with h4z' | h4lt'
            · exact htie' (Or.inr (Or.inl h4z'))
            · exact v025_026_contra_pi24 hCR hFC' hf1' hf5' h4lt' hDown htie'
          · push Not at hf5'
            have hf4pos : 0 < ⟪F.N 4, V126 x⟫ := by
              by_contra h4le; push Not at h4le
              exact absurd (g9a_126_up_at_V4 F hO hC (yf_p41' F hC) h4le) (not_lt.mpr hf5')
            have hf2le : ⟪F.N 2, V126 x⟫ ≤ 0 := by
              by_contra h2gt; push Not at h2gt
              exact lc126_uu_empty F hO hC ⟨h2gt, hf4pos⟩
            have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' (yf_p52' F hC) hR2.1
            have hf5 : 0 < ⟪F.N 5, V025 x⟫ := g9a_126_up_at_V5 F hO hC (yf_p52' F hC) hf2le
            exact h12a x F s t hCR hFC' hFail126
              (Or.inl ⟨hL1, hR2, hDown, hf1', Or.inr (Or.inr (Or.inr ⟨hf5', hf4pos, hf2le, hf1, hf5, hf1'⟩))⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, hf1', Or.inr (Or.inr (Or.inl htie'))⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, hf1', Or.inr (Or.inr (Or.inr hrem))⟩)
  · have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' (yf_p52' F hC) hR1.1
    rcases hRest with hc1 | hc2 | hc2z | htie | hrem
    · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, hf1, Or.inl hc1⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, hf1, Or.inr (Or.inl hc2)⟩)
    · by_cases htie : LC025Tie x F
      · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, hf1, Or.inr (Or.inr (Or.inl htie))⟩)
      · by_cases hc1 : c1_025 x < 0
        · exact h12a x F s t hCR hFC' hFail126
            (Or.inr ⟨hL2, hR1, hDown, hf1, Or.inl ⟨hc1, c1_neg_forces_s5_pos F hO hC hc1⟩⟩)
        · push Not at hc1
          by_cases hf5 : 0 < ⟪F.N 5, V025 x⟫
          · have h4v_le := c2_zero_forces_n4_V025_nonpos F hO hC hc1 hc2z hL2.1
            rcases eq_or_lt_of_le h4v_le with h4z | h4lt
            · exact htie (Or.inr (Or.inl h4z))
            · exact v025_026_contra hCR hf1 hf5 h4lt hDown htie
          · push Not at hf5
            have hf2pos : 0 < ⟪F.N 2, V126 x⟫ := by
              by_contra h2le; push Not at h2le
              exact absurd (g9a_126_up_at_V5 F hO hC (yf_p52' F hC) h2le) (not_lt.mpr hf5)
            have hf4le : ⟪F.N 4, V126 x⟫ ≤ 0 := by
              by_contra h4gt; push Not at h4gt
              exact lc126_uu_empty F hO hC ⟨hf2pos, h4gt⟩
            have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
              g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52' (sym24 F) hC')
                (by rw [hsym4, hpi]; exact hL2.1)
            have hf5' : 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ :=
              g9a_126_up_at_V4 F hO hC (yf_p41' F hC) hf4le
            exact h12a x F s t hCR hFC' hFail126
              (Or.inr ⟨hL2, hR1, hDown, hf1, Or.inr (Or.inr (Or.inr ⟨hf5, hf2pos, hf4le, hf1', hf5', hf1⟩))⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, hf1, Or.inr (Or.inr (Or.inl htie))⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, hf1, Or.inr (Or.inr (Or.inr hrem))⟩)

/-- Narrowed `ChainTailG12_12b_rem2`: eliminates `c2_025 = 0` / `c2_025' = 0` via `(N4)` + `v025_026_contra`
and exposes `0 < ⟪F.N 1, V025 x⟫` / `0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫`. -/
@[expose] public def ChainTailG12_12b_rem3 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((BoxL1 x F ∧ BoxR2 x F ∧ 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧
      0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      ((0 ≤ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ ∧ A025 (x ∘ pi24) < delta012 (x ∘ pi24)) ∨
       (⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
        ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x) ∨
         (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x) ∨
         LC025Tie (x ∘ pi24) (sym24 F))))) ∨
     (BoxL2 x F ∧ BoxR1 x F ∧ 0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧
      ((0 ≤ ⟪F.N 7, V025 x⟫ ∧ A025 x < delta012 x) ∨
       (⟪F.N 7, V025 x⟫ < 0 ∧
        ((c1_025 x < 0 ∧ 0 < S5_num x) ∨
         (c2_025 x < 0 ∧ 0 < S4'_num x) ∨
         LC025Tie x F))))) → False

public theorem chainTailG12_12b_rem2_of_rem3 (h12b : ChainTailG12_12b_rem3) :
    ChainTailG12_12b_rem2 := by
  intro x F s t hCR hFC' hFail126 hdisj
  have hO := hCR.1
  have hC := cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
  have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
  have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
  rcases hdisj with ⟨hL1, hR2, hf5', hRest'⟩ | ⟨hL2, hR1, hf5, hRest⟩
  · have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
      g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52' (sym24 F) hC')
        (by rw [hsym4, hpi]; exact hL1.1)
    rcases hRest' with hf7p_nn | ⟨hf7p_lt, hSub'⟩
    · exact h12b x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hf1', hf5', Or.inl hf7p_nn⟩)
    · rcases hSub' with hc1' | hc2' | hc2z' | htie'
      · exact h12b x F s t hCR hFC' hFail126
          (Or.inl ⟨hL1, hR2, hf1', hf5', Or.inr ⟨hf7p_lt, Or.inl hc1'⟩⟩)
      · exact h12b x F s t hCR hFC' hFail126
          (Or.inl ⟨hL1, hR2, hf1', hf5', Or.inr ⟨hf7p_lt, Or.inr (Or.inl hc2')⟩⟩)
      · by_cases htie' : LC025Tie (x ∘ pi24) (sym24 F)
        · exact h12b x F s t hCR hFC' hFail126
            (Or.inl ⟨hL1, hR2, hf1', hf5', Or.inr ⟨hf7p_lt, Or.inr (Or.inr htie')⟩⟩)
        · by_cases hc1' : c1_025 (x ∘ pi24) < 0
          · have hs4p : 0 < S4'_num x := by
              rw [← s4p_of_s5_pi24' F]
              exact c1_neg_forces_s5_pos (sym24 F) hO' hC' hc1'
            exact h12b x F s t hCR hFC' hFail126
              (Or.inl ⟨hL1, hR2, hf1', hf5', Or.inr ⟨hf7p_lt, Or.inl ⟨hc1', hs4p⟩⟩⟩)
          · push Not at hc1'
            have h4vp_le := c2_zero_forces_n4_V025_nonpos (sym24 F) hO' hC' hc1' hc2z' hR2.1
            rcases eq_or_lt_of_le h4vp_le with h4z' | h4lt'
            · exact htie' (Or.inr (Or.inl h4z'))
            · exact v025_026_contra_pi24 hCR hFC' hf1' hf5' h4lt' hf7p_lt htie'
      · exact h12b x F s t hCR hFC' hFail126
          (Or.inl ⟨hL1, hR2, hf1', hf5', Or.inr ⟨hf7p_lt, Or.inr (Or.inr htie')⟩⟩)
  · have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' (yf_p52' F hC) hR1.1
    rcases hRest with hf7_nn | ⟨hf7_lt, hSub⟩
    · exact h12b x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hf1, hf5, Or.inl hf7_nn⟩)
    · rcases hSub with hc1 | hc2 | hc2z | htie
      · exact h12b x F s t hCR hFC' hFail126
          (Or.inr ⟨hL2, hR1, hf1, hf5, Or.inr ⟨hf7_lt, Or.inl hc1⟩⟩)
      · exact h12b x F s t hCR hFC' hFail126
          (Or.inr ⟨hL2, hR1, hf1, hf5, Or.inr ⟨hf7_lt, Or.inr (Or.inl hc2)⟩⟩)
      · by_cases htie : LC025Tie x F
        · exact h12b x F s t hCR hFC' hFail126
            (Or.inr ⟨hL2, hR1, hf1, hf5, Or.inr ⟨hf7_lt, Or.inr (Or.inr htie)⟩⟩)
        · by_cases hc1 : c1_025 x < 0
          · exact h12b x F s t hCR hFC' hFail126
              (Or.inr ⟨hL2, hR1, hf1, hf5, Or.inr ⟨hf7_lt, Or.inl ⟨hc1, c1_neg_forces_s5_pos F hO hC hc1⟩⟩⟩)
          · push Not at hc1
            have h4v_le := c2_zero_forces_n4_V025_nonpos F hO hC hc1 hc2z hL2.1
            rcases eq_or_lt_of_le h4v_le with h4z | h4lt
            · exact htie (Or.inr (Or.inl h4z))
            · exact v025_026_contra hCR hf1 hf5 h4lt hf7_lt htie
      · exact h12b x F s t hCR hFC' hFail126
          (Or.inr ⟨hL2, hR1, hf1, hf5, Or.inr ⟨hf7_lt, Or.inr (Or.inr htie)⟩⟩)

/-- Assembles `CoreRest` from the `HT240`-narrowed leaf goals. -/
public theorem coreRest_of_tails7
    (hG10DU : ChainTailG10DU_leaf2) (hG11b : ChainTailG11b_rem4)
    (hG12a : ChainTailG12_12a_rem4) (hG12b : ChainTailG12_12b_rem3)
    (hG13 : ChainTailG13_leaf2) :
    CoreRest :=
  coreRest_of_tails6 hG10DU
    (chainTailG11b_rem3_of_rem4 hG11b)
    (chainTailG12_12a_rem3_of_rem4 hG12a)
    (chainTailG12_12b_rem2_of_rem3 hG12b)
    hG13

end Minimality.ChainTails7
