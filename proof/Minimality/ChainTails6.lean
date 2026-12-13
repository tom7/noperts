module

public import Minimality.ChainTails5

/-!
# ChainTails6 — `A326` Leaf Narrowing (`HT239`)

Formalizes `A326`:
1. `g11b_opp_kill`: 6-line zero-division kill of both opposite-view branches of
   `ChainTailG11b_rem2'` from `PD + OB1 + CbarIn + BoxL2 + BoxR2`.
2. `g11b_n4_V012_tie_collapse`: `046`-tie collapse via `(N4)`:
   `(w2 / f) * (n4 · V025) = c1_025 * (n4 · V012) - D01 * b * c2_025`.
   Under `0 ≤ c1_025`, `0 ≤ c2_025`, and `n4 · V012 ≤ 0`, both `n4 · V012 = 0`
   (when `0 < c2_025`, yielding `n4 · V025 < 0` -> `v025_026_contra`) and
   `n4 · V025 = 0` collapse to `c2_025 = 0` (or `LC025Tie`).
3. `ChainTailG11b_rem3`, `ChainTailG12_12a_rem3`, `ChainTailG12_12b_rem2`,
   `ChainTailG13_leaf2`, `ChainTailG10DU_leaf2`, and `coreRest_of_tails6`.
-/

namespace Minimality.ChainTails6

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

private theorem yf_p30 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 3
  have h0 : Yf x 3 0 = oblX0 x 3 := by simp [Yf, hob]
  rw [h0]; exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

private theorem yf_p41 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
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

private theorem yf_p52 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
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

private theorem o3_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 3
  have h0 : Yf x 3 0 = oblX0 x 3 := by simp [Yf, hob]
  have h1 : Yf x 3 1 = oblX2 x 3 := by simp [Yf, hob]
  have h2 : Yf x 3 2 = oblX6 x 3 := by simp [Yf, hob]
  have ho3 : 0 < (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by rw [h0, h1, h2]; exact hC.1
  exact (div_pos_iff.mp ho3).elim (fun ⟨h, _⟩ => h) (fun ⟨_, h⟩ => absurd (yf_p30 F) (not_lt.mpr h.le))

private theorem o4_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) : 0 < Yf x 4 0 + Yf x 4 2 - 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 4
  have h0 : Yf x 4 0 = oblX0 x 4 := by simp [Yf, hob]
  have h1 : Yf x 4 1 = oblX2 x 4 := by simp [Yf, hob]
  have h2 : Yf x 4 2 = oblX6 x 4 := by simp [Yf, hob]
  have ho4 : 0 < (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 := by rw [h0, h1, h2]; exact hC.2.1
  exact (div_pos_iff.mp ho4).elim (fun ⟨h, _⟩ => h) (fun ⟨_, h⟩ => absurd (yf_p41 F hC) (not_lt.mpr h.le))

private theorem o5_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) : 0 < Yf x 5 0 + Yf x 5 1 - 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 5
  have h0 : Yf x 5 0 = oblX0 x 5 := by simp [Yf, hob]
  have h1 : Yf x 5 1 = oblX2 x 5 := by simp [Yf, hob]
  have h2 : Yf x 5 2 = oblX6 x 5 := by simp [Yf, hob]
  have ho5 : 0 < (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by rw [h0, h1, h2]; exact hC.2.2.1
  exact (div_pos_iff.mp ho5).elim (fun ⟨h, _⟩ => h) (fun ⟨_, h⟩ => absurd (yf_p52 F hC) (not_lt.mpr h.le))

private theorem yf_pi24_5_4' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Yf (x ∘ pi24) 5 0 = Yf x 4 0 ∧
    Yf (x ∘ pi24) 5 1 = Yf x 4 2 ∧
    Yf (x ∘ pi24) 5 2 = Yf x 4 1 := by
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
  exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩

private theorem yf_pi24_3_3' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Yf (x ∘ pi24) 3 0 = Yf x 3 0 ∧
    Yf (x ∘ pi24) 3 1 = Yf x 3 2 ∧
    Yf (x ∘ pi24) 3 2 = Yf x 3 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hE' := Minimality.T24.TailCerts.frameE_det_ne_of_fac (sym24 F)
  have hu' := Minimality.Frame.frame_eq (x ∘ pi24) 1 0 2 6 hE' 3
  have hv := Minimality.Frame.frame_eq x 1 0 2 6 hE 3
  have hemb : Minimality.RimCell.emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 3) =
      Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x 3) := by
    have h1x : (x ∘ pi24) 1 = x 1 := rfl
    have h3x : (x ∘ pi24) 3 = x 3 := rfl
    rw [h3x, h1x] at hu'
    exact add_left_cancel (hu'.symm.trans hv)
  have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 3) =
      Matrix.mulVec (frameE x 1 0 2 6) (Yf x 3) := congrArg WithLp.ofLp hemb
  let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) 3 0, Yf (x ∘ pi24) 3 2, Yf (x ∘ pi24) 3 1]
  have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
      Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 3) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
      Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
  have hzu : z = Yf x 3 := by
    have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩

private theorem gm_det_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < detG3 (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) := by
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

private theorem n4_V012_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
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

private theorem n7_V012_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Yf x 3 0 * ⟪F.N 7, V012 x⟫ = (-F.f 7 (x 1)) *
      (Yf x 3 0 * (Gm x 0 0 - Gm x 0 1) -
        (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 - Gm x 0 1)) := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have ev73 : F.f 7 (x 3) - F.f 7 (x 1) =
      Yf x 3 0 * (F.f 7 (x 0) - F.f 7 (x 1)) + Yf x 3 1 * (F.f 7 (x 2) - F.f 7 (x 1)) +
        Yf x 3 2 * (F.f 7 (x 6) - F.f 7 (x 1)) := by
    have h3 := Minimality.Frame.frame_eq x 1 0 2 6 hE 3
    have hsub : x 3 - x 1 =
        Yf x 3 0 • (x 0 - x 1) + Yf x 3 1 • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h3
    have hdot := congrArg (fun v => ⟪F.N 7, v⟫) hsub
    simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev73
  have h70 : Yf x 3 0 * ⟪F.N 7, x 0 - x 1⟫ =
      -(Yf x 3 1 + Yf x 3 2 - 1) * (-F.f 7 (x 1)) := by
    rw [F.inner_sub]; linear_combination -ev73
  have h72 : ⟪F.N 7, x 2 - x 1⟫ = -F.f 7 (x 1) := by
    rw [F.inner_sub, F.zero 7 2 (by decide), zero_sub]
  have hdot : ⟪F.N 7, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) * ⟪F.N 7, x 0 - x 1⟫ +
      (Gm x 0 0 - Gm x 0 1) * ⟪F.N 7, x 2 - x 1⟫ := by
    rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [hdot, h72]; linear_combination (Gm x 1 1 - Gm x 0 1) * h70

private theorem n5_V025_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hf : Yf x 5 2 ≠ 0) :
    ⟪F.N 5, V025 x⟫ = (-F.f 5 (x 0)) *
      ((Gm x 1 1 - Gm x 0 1) * (Yf x 5 0 + Yf x 5 1 - 1) +
        Yf x 5 2 * ((-Gm x 0 2) - (-Gm x 1 2))) := by
  have hN5 : ⟪F.N 5, V025 x⟫ = (-F.f 5 (x 0)) * (Yf x 5 2 * (A025 x * o5_of x + delta012 x)) := by
    rw [V025, Minimality.TailR0Cells.emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 5 0 1, F.zero 5 1 (by decide), sub_zero,
      F.inner_sub 5 2 1, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self,
      F.inner_sub 5 6 1, F.zero 5 6 (by decide), F.zero 5 1 (by decide), sub_self]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hN5, o5_of, A025, delta012]
  have hmul : Yf x 5 2 * ((Gm x 1 1 - Gm x 0 1) * ((Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2) +
      ((-Gm x 0 2) - (-Gm x 1 2))) =
      (Gm x 1 1 - Gm x 0 1) * (Yf x 5 0 + Yf x 5 1 - 1) +
        Yf x 5 2 * ((-Gm x 0 2) - (-Gm x 1 2)) := by
    field_simp [hf]
  rw [hmul]

private theorem n7_V025_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hf : Yf x 5 2 ≠ 0) :
    Yf x 3 0 * ⟪F.N 7, V025 x⟫ = (-F.f 7 (x 1)) *
      (-( (Yf x 5 0 + Yf x 5 1 - 1 + Yf x 5 2) *
          (Yf x 3 0 * (Gm x 0 0 - Gm x 0 1) - (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 - Gm x 0 1)) +
          Yf x 5 2 * (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) *
            ((Gm x 1 1 - Gm x 0 1) - ((-Gm x 0 2) - (-Gm x 1 2))) )) := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have ev73 : F.f 7 (x 3) - F.f 7 (x 1) =
      Yf x 3 0 * (F.f 7 (x 0) - F.f 7 (x 1)) + Yf x 3 1 * (F.f 7 (x 2) - F.f 7 (x 1)) +
        Yf x 3 2 * (F.f 7 (x 6) - F.f 7 (x 1)) := by
    have h3 := Minimality.Frame.frame_eq x 1 0 2 6 hE 3
    have hsub : x 3 - x 1 =
        Yf x 3 0 • (x 0 - x 1) + Yf x 3 1 • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h3
    have hdot := congrArg (fun v => ⟪F.N 7, v⟫) hsub
    simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev73
  have h70 : Yf x 3 0 * ⟪F.N 7, x 0 - x 1⟫ =
      -(Yf x 3 1 + Yf x 3 2 - 1) * (-F.f 7 (x 1)) := by
    rw [F.inner_sub]; linear_combination -ev73
  have h72 : ⟪F.N 7, x 2 - x 1⟫ = -F.f 7 (x 1) := by
    rw [F.inner_sub, F.zero 7 2 (by decide), zero_sub]
  have h76 : ⟪F.N 7, x 6 - x 1⟫ = -F.f 7 (x 1) := by
    rw [F.inner_sub, F.zero 7 6 (by decide), zero_sub]
  have hdot : ⟪F.N 7, V025 x⟫ =
      -(Yf x 5 2 * (A025 x * o5_of x + delta012 x)) * ⟪F.N 7, x 0 - x 1⟫ -
      (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) * ⟪F.N 7, x 2 - x 1⟫ -
      (Yf x 5 2 * (A025 x + B025 x)) * ⟪F.N 7, x 6 - x 1⟫ := by
    rw [V025, Minimality.TailR0Cells.emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have ho5 : Yf x 5 2 * o5_of x = Yf x 5 0 + Yf x 5 1 - 1 := by
    rw [o5_of]; field_simp [hf]
  have hmul : Yf x 3 0 * ⟪F.N 7, V025 x⟫ =
      -(Yf x 5 2 * (A025 x * o5_of x + delta012 x)) * (Yf x 3 0 * ⟪F.N 7, x 0 - x 1⟫) -
      Yf x 3 0 * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) * (-F.f 7 (x 1)) -
      Yf x 3 0 * (Yf x 5 2 * (A025 x + B025 x)) * (-F.f 7 (x 1)) := by
    rw [h72, h76] at hdot
    linear_combination Yf x 3 0 * hdot
  rw [h70] at hmul
  rw [hmul]
  dsimp only [A025, B025, delta012]
  linear_combination (-F.f 7 (x 1)) *
    ((Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 - Gm x 0 1) - Yf x 3 0 * (Gm x 0 0 - Gm x 0 1)) * ho5

private theorem g11b_opp_steps1to5
    (g00 g11 g22 u01 u02 u12 p b f O3 O4 O5 : ℝ)
    (hg00 : 0 < g00) (hg11 : 0 < g11) (hg22 : 0 < g22)
    (hu01 : 0 ≤ u01) (hu02 : 0 ≤ u02) (hu12 : 0 ≤ u12)
    (hdet : 0 < detG3 g00 g11 g22 u01 u02 u12)
    (hp : 0 < p) (hb : 0 < b) (hf : 0 < f)
    (hO3 : 0 < O3) (hO4 : 0 < O4) (hO5 : 0 < O5) (hCb : b * f < O4 * O5)
    (hF4_le : b * (g11 + u01) - O4 * (g00 + u01) ≤ 0)
    (hF7_pos : 0 < p * (g00 + u01) - O3 * (g11 + u01))
    (hN5p_le : (g22 + u02) * O4 + b * (u01 - u12) ≤ 0)
    (hn7V5_nn : 0 ≤ -((O5 + f) * (p * (g00 + u01) - O3 * (g11 + u01)) +
        f * (p + O3) * ((g11 + u01) - (u02 - u12)))) :
    0 < u12 ∧
    0 < g00 * g22 - u02 ^ 2 ∧
    f * (g22 + u02) < O5 * u12 ∧
    g00 * u12 + (g00 * g22 - u02 ^ 2) < (g00 + u01) * (g22 + u02) - (g11 + u01) * (g00 + u02) ∧
    (g22 + u02) * u12 < g00 * g22 - u02 ^ 2 := by
  set A := g11 + u01
  set B := g00 + u01
  set Ap := g22 + u02
  set Bp := g00 + u02
  set delta := u02 - u12
  set M11 := g00 * g22 - u02 ^ 2
  set M22 := g00 * g11 - u01 ^ 2
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 < B := by dsimp [B]; linarith
  have hAp : 0 < Ap := by dsimp [Ap]; linarith
  have hBp : 0 < Bp := by dsimp [Bp]; linarith
  have hM11 : 0 < M11 := by
    have hmul : g11 * M11 = detG3 g00 g11 g22 u01 u02 u12 +
        u01 * (g22 * u01 + u02 * u12) + u12 * (g00 * u12 + u01 * u02) := by
      dsimp only [M11, detG3]; ring
    have hp1 : 0 ≤ g22 * u01 + u02 * u12 := add_nonneg (mul_nonneg hg22.le hu01) (mul_nonneg hu02 hu12)
    have hp2 : 0 ≤ g00 * u12 + u01 * u02 := add_nonneg (mul_nonneg hg00.le hu12) (mul_nonneg hu01 hu02)
    have hrhs : 0 < g11 * M11 := by
      rw [hmul]; linarith [mul_nonneg hu01 hp1, mul_nonneg hu12 hp2]
    exact pos_of_mul_pos_right hrhs hg11.le
  have hM22 : 0 < M22 := by
    have hmul : g22 * M22 = detG3 g00 g11 g22 u01 u02 u12 +
        u02 * (g11 * u02 + u01 * u12) + u12 * (g00 * u12 + u01 * u02) := by
      dsimp only [M22, detG3]; ring
    have hp1 : 0 ≤ g11 * u02 + u01 * u12 := add_nonneg (mul_nonneg hg11.le hu02) (mul_nonneg hu01 hu12)
    have hp2 : 0 ≤ g00 * u12 + u01 * u02 := add_nonneg (mul_nonneg hg00.le hu12) (mul_nonneg hu01 hu02)
    have hrhs : 0 < g22 * M22 := by
      rw [hmul]; linarith [mul_nonneg hu02 hp1, mul_nonneg hu12 hp2]
    exact pos_of_mul_pos_right hrhs hg22.le
  -- Step 1: A < delta
  have hA_lt_delta : A < delta := by
    by_contra hle; push Not at hle
    have h1 : 0 < (O5 + f) * (p * B - O3 * A) := mul_pos (by linarith) hF7_pos
    have h2 : 0 ≤ f * (p + O3) * (A - delta) :=
      mul_nonneg (mul_pos hf (by linarith)).le (sub_nonneg.mpr hle)
    linarith
  have hu02_gt : g11 + u01 + u12 < u02 := by
    dsimp [A, delta] at hA_lt_delta; linarith
  -- Step 2: O5 * u12 > f * Ap
  have hbu12 : Ap * O4 ≤ b * (u12 - u01) := by dsimp [Ap]; linarith
  have hu12_pos : 0 < u12 := by
    have h1 : 0 < b * (u12 - u01) := lt_of_lt_of_le (mul_pos hAp hO4) hbu12
    have h2 : 0 < u12 - u01 := pos_of_mul_pos_right h1 hb.le
    linarith
  have hO5u12 : f * Ap < O5 * u12 := by
    have h1 : Ap * (b * f) < Ap * (O4 * O5) := mul_lt_mul_of_pos_left hCb hAp
    have h2 : Ap * O4 * O5 ≤ b * (u12 - u01) * O5 := mul_le_mul_of_nonneg_right hbu12 hO5.le
    have h0 : 0 ≤ b * u01 * O5 := mul_nonneg (mul_nonneg hb.le hu01) hO5.le
    have h3 : b * (u12 - u01) * O5 ≤ b * u12 * O5 := by linarith
    have h4 : b * (f * Ap) < b * (O5 * u12) := by linarith
    exact lt_of_mul_lt_mul_left h4 hb.le
  -- Step 3: B * Ap - A * Bp > g00 * u12 + M11
  have hBA_diff : g00 * u12 + M11 < B * Ap - A * Bp := by
    have hid : B * Ap - A * Bp = g00 * (u02 - g11 - u01) + (g00 * g22 - g11 * u02) + u01 * g22 := by
      dsimp [A, B, Ap, Bp]; ring
    rw [hid]
    have h1 : g00 * u12 < g00 * (u02 - g11 - u01) := mul_lt_mul_of_pos_left (by linarith) hg00
    have h2 : M11 < g00 * g22 - g11 * u02 := by
      dsimp [M11]
      have h3 : g11 * u02 < u02 * u02 := mul_lt_mul_of_pos_right (by linarith) (by linarith)
      linarith
    have h4 : 0 ≤ u01 * g22 := mul_nonneg hu01 hg22.le
    linarith
  -- Step 4: M22 * Ap ≤ B * (g00 * u12 + u01 * u02) and B * u12 ≤ g00 * u12 + u01 * u02
  have hBu12 : B * u01 + Ap * A ≤ B * u12 := by
    have h1 : b * A ≤ O4 * B := by dsimp [A, B]; linarith
    have h2 : b * (Ap * A) ≤ O4 * (B * Ap) := by
      have : b * (Ap * A) = Ap * (b * A) := by ring
      have : O4 * (B * Ap) = Ap * (O4 * B) := by ring
      nlinarith [mul_le_mul_of_nonneg_left h1 hAp.le]
    have h3 : Ap * O4 * B ≤ b * (u12 - u01) * B := mul_le_mul_of_nonneg_right hbu12 hB.le
    have h4 : b * (B * u01 + Ap * A) ≤ b * (B * u12) := by linarith
    exact le_of_mul_le_mul_left h4 hb
  have hstep4a : M22 * Ap ≤ B * (g00 * u12 + u01 * u02) := by
    have hid : B * (g00 * u12 + u01 * u02) - M22 * Ap =
        g00 * (B * u12 - B * u01 - Ap * A) + u01 * B * (Ap + Bp) := by
      dsimp [M22, A, B, Ap, Bp]; ring
    have h1 : 0 ≤ g00 * (B * u12 - B * u01 - Ap * A) := mul_nonneg hg00.le (by linarith)
    have h2 : 0 ≤ u01 * B * (Ap + Bp) := mul_nonneg (mul_nonneg hu01 hB.le) (by linarith)
    linarith
  have hstep4b : B * u12 ≤ g00 * u12 + u01 * u02 := by
    have hid : g00 * u12 + u01 * u02 - B * u12 = u01 * (u02 - u12) := by dsimp [B]; ring
    have h1 : 0 ≤ u01 * (u02 - u12) := mul_nonneg hu01 (by linarith)
    linarith
  -- Step 5: M11 > Ap * u12
  have hM11_gt : Ap * u12 < M11 := by
    have hsq : (g00 * u12 + u01 * u02) ^ 2 < M11 * M22 := by
      have hid : M11 * M22 - (g00 * u12 + u01 * u02) ^ 2 = g00 * detG3 g00 g11 g22 u01 u02 u12 := by
        dsimp only [M11, M22, detG3]; ring
      have hpos : 0 < g00 * detG3 g00 g11 g22 u01 u02 u12 := mul_pos hg00 hdet
      linarith
    have hmul_le : M22 * (Ap * u12) ≤ (g00 * u12 + u01 * u02) ^ 2 := by
      have h3 : 0 ≤ B * (g00 * u12 + u01 * u02) :=
        mul_nonneg hB.le (add_nonneg (mul_nonneg hg00.le hu12_pos.le) (mul_nonneg hu01 hu02))
      have h4 : (M22 * Ap) * (B * u12) ≤ (B * (g00 * u12 + u01 * u02)) * (g00 * u12 + u01 * u02) :=
        mul_le_mul hstep4a hstep4b (mul_nonneg hB.le hu12_pos.le) h3
      have h5 : B * (M22 * (Ap * u12)) ≤ B * (g00 * u12 + u01 * u02) ^ 2 := by
        calc B * (M22 * (Ap * u12)) = (M22 * Ap) * (B * u12) := by ring
          _ ≤ (B * (g00 * u12 + u01 * u02)) * (g00 * u12 + u01 * u02) := h4
          _ = B * (g00 * u12 + u01 * u02) ^ 2 := by ring
      exact le_of_mul_le_mul_left h5 hB
    have h6 : M22 * (Ap * u12) < M22 * M11 := lt_of_le_of_lt hmul_le (by linarith)
    exact lt_of_mul_lt_mul_left h6 hM22.le
  exact ⟨hu12_pos, hM11, hO5u12, hBA_diff, hM11_gt⟩

private theorem g11b_opp_kill_alg
    (g00 g11 g22 u01 u02 u12 p b f O3 O4 O5 : ℝ)
    (hg00 : 0 < g00) (hg11 : 0 < g11) (hg22 : 0 < g22)
    (hu01 : 0 ≤ u01) (hu02 : 0 ≤ u02) (hu12 : 0 ≤ u12)
    (hdet : 0 < detG3 g00 g11 g22 u01 u02 u12)
    (hp : 0 < p) (hb : 0 < b) (hf : 0 < f)
    (hO3 : 0 < O3) (hO4 : 0 < O4) (hO5 : 0 < O5) (hCb : b * f < O4 * O5)
    (hF4_le : b * (g11 + u01) - O4 * (g00 + u01) ≤ 0)
    (hF7_pos : 0 < p * (g00 + u01) - O3 * (g11 + u01))
    (hFp7_pos : 0 < p * (g00 + u02) - O3 * (g22 + u02))
    (hN5_pos : 0 < (g11 + u01) * O5 + f * (u02 - u12))
    (hN5p_le : (g22 + u02) * O4 + b * (u01 - u12) ≤ 0)
    (hn7V5_nn : 0 ≤ -((O5 + f) * (p * (g00 + u01) - O3 * (g11 + u01)) +
        f * (p + O3) * ((g11 + u01) - (u02 - u12)))) : False := by
  obtain ⟨hu12_pos, hM11, hO5u12, hBA_diff, hM11_gt⟩ :=
    g11b_opp_steps1to5 g00 g11 g22 u01 u02 u12 p b f O3 O4 O5
      hg00 hg11 hg22 hu01 hu02 hu12 hdet hp hb hf hO3 hO4 hO5 hCb
      hF4_le hF7_pos hN5p_le hn7V5_nn
  set A := g11 + u01
  set B := g00 + u01
  set Ap := g22 + u02
  set Bp := g00 + u02
  set delta := u02 - u12
  set M11 := g00 * g22 - u02 ^ 2
  have hA : 0 < A := add_pos_of_pos_of_nonneg hg11 hu01
  have hB : 0 < B := add_pos_of_pos_of_nonneg hg00 hu01
  have hAp : 0 < Ap := add_pos_of_pos_of_nonneg hg22 hu02
  have hBp : 0 < Bp := add_pos_of_pos_of_nonneg hg00 hu02
  -- Step 6: Contradiction
  set E_num := O5 * (B * Ap - A * Bp) + f * (Ap * (B + A - delta) - Bp * delta)
  have hE_gt : 0 < E_num := by
    have hmul : f * Ap * (g00 * u12 + M11) < O5 * u12 * (B * Ap - A * Bp) := by
      have h2 : 0 < g00 * u12 + M11 := add_pos (mul_pos hg00 hu12_pos) hM11
      exact mul_lt_mul hO5u12 hBA_diff.le h2 (mul_pos hO5 hu12_pos).le
    have hmul2 : f * Ap * (g00 * u12 + Ap * u12) < f * Ap * (g00 * u12 + M11) :=
      mul_lt_mul_of_pos_left (by linarith) (mul_pos hf hAp)
    have hmul3 : u12 * (f * Ap * (g00 + Ap)) < u12 * (O5 * (B * Ap - A * Bp)) := by
      calc u12 * (f * Ap * (g00 + Ap)) = f * Ap * (g00 * u12 + Ap * u12) := by ring
        _ < O5 * u12 * (B * Ap - A * Bp) := lt_trans hmul2 hmul
        _ = u12 * (O5 * (B * Ap - A * Bp)) := by ring
    have hlt : f * Ap * (g00 + Ap) < O5 * (B * Ap - A * Bp) :=
      lt_of_mul_lt_mul_left hmul3 hu12_pos.le
    have hid : E_num - (O5 * (B * Ap - A * Bp) - f * Ap * (g00 + Ap)) =
        f * ((M11 + u12 * Bp) + Ap * (g22 + u12) + Ap * (B + A)) := by
      dsimp [E_num, M11, A, B, Ap, Bp, delta]; ring
    have hdiff_pos : 0 < E_num - (O5 * (B * Ap - A * Bp) - f * Ap * (g00 + Ap)) := by
      rw [hid]
      have hterm1 : 0 < M11 + u12 * Bp := add_pos_of_pos_of_nonneg hM11 (mul_nonneg hu12 hBp.le)
      have hterm2 : 0 < Ap * (g22 + u12) := mul_pos hAp (add_pos hg22 hu12_pos)
      have hterm3 : 0 < Ap * (B + A) := mul_pos hAp (add_pos hB hA)
      exact mul_pos hf (add_pos (add_pos hterm1 hterm2) hterm3)
    linarith
  have hid6b : Ap * (-(-((O5 + f) * (p * B - O3 * A) + f * (p + O3) * (A - delta)))) =
      p * E_num + (A * O5 + f * delta) * (p * Bp - O3 * Ap) := by
    dsimp [E_num, A, B, Ap, Bp, delta]; ring
  have hcontra : 0 < Ap * (-(-((O5 + f) * (p * B - O3 * A) + f * (p + O3) * (A - delta)))) := by
    rw [hid6b]
    exact add_pos (mul_pos hp hE_gt) (mul_pos hN5_pos hFp7_pos)
  have hle : Ap * (-(-((O5 + f) * (p * B - O3 * A) + f * (p + O3) * (A - delta)))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hAp.le (neg_nonpos.mpr hn7V5_nn)
  linarith

/-- **`[A326 Sec. 1]`:** 6-line zero-division kill of the opposite-view branch of
`ChainTailG11b_rem2'` from `PD + OB1 + CbarIn + BoxL2 + BoxR2`. -/
public theorem g11b_opp_kill {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x)
    (hL2 : BoxL2 x F) (hR2 : BoxR2 x F)
    (hCb : Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1))
    (hf5 : 0 < ⟪F.N 5, V025 x⟫)
    (hf7_nn : 0 ≤ ⟪F.N 7, V025 x⟫)
    (hf5p_le : ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ≤ 0) : False := by
  have hp : 0 < Yf x 3 0 := yf_p30 F
  have hb : 0 < Yf x 4 1 := yf_p41 F hC
  have hf : 0 < Yf x 5 2 := yf_p52 F hC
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
  have hdet := gm_det_pos F
  have hF4_le : Yf x 4 1 * (Gm x 1 1 + -Gm x 0 1) -
      (Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 + -Gm x 0 1) ≤ 0 := by
    have h4 := n4_V012_eq F
    have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
    have h1 : (-F.f 4 (x 1)) * (Yf x 4 1 * (Gm x 1 1 - Gm x 0 1) -
        (Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 - Gm x 0 1)) ≤ 0 := by
      rw [← h4]; exact mul_nonpos_of_nonneg_of_nonpos hb.le hL2.1
    by_contra hlt; push Not at hlt
    linarith [mul_pos hk4 (by linarith : 0 < Yf x 4 1 * (Gm x 1 1 - Gm x 0 1) -
      (Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 - Gm x 0 1))]
  have hF7_pos : 0 < Yf x 3 0 * (Gm x 0 0 + -Gm x 0 1) -
      (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 + -Gm x 0 1) := by
    have h7 := n7_V012_eq F
    have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
    have hmul : 0 < (-F.f 7 (x 1)) * (Yf x 3 0 * (Gm x 0 0 - Gm x 0 1) -
        (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 - Gm x 0 1)) := by
      rw [← h7]; exact mul_pos hp hL2.2
    have hpos := pos_of_mul_pos_right hmul hk7.le
    linarith
  have hFp7_pos : 0 < Yf x 3 0 * (Gm x 0 0 + -Gm x 0 2) -
      (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 2 2 + -Gm x 0 2) := by
    have h7' := n7_V012_eq (sym24 F)
    have hk7' : 0 < -(sym24 F).f 7 ((x ∘ pi24) 1) := neg_pos.mpr ((sym24 F).neg 7 1 (by decide))
    obtain ⟨h30, h31, h32⟩ := yf_pi24_3_3' F
    have hg00' : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := rfl
    have hg11' : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := rfl
    have hg01' : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := rfl
    have hmul : 0 < Yf (x ∘ pi24) 3 0 * ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ := by
      rw [h30]; exact mul_pos hp hR2.2
    rw [h7', h30, h31, h32, hg00', hg11', hg01'] at hmul
    have hpos := pos_of_mul_pos_right hmul hk7'.le
    linarith
  have hN5_pos : 0 < (Gm x 1 1 + -Gm x 0 1) * (Yf x 5 0 + Yf x 5 1 - 1) +
      Yf x 5 2 * (-Gm x 0 2 - -Gm x 1 2) := by
    have h5 := n5_V025_eq F hf.ne'
    have hk5 : 0 < -F.f 5 (x 0) := neg_pos.mpr (F.neg 5 0 (by decide))
    rw [h5] at hf5
    have hpos := pos_of_mul_pos_right hf5 hk5.le
    linarith
  have hN5p_le : (Gm x 2 2 + -Gm x 0 2) * (Yf x 4 0 + Yf x 4 2 - 1) +
      Yf x 4 1 * (-Gm x 0 1 - -Gm x 1 2) ≤ 0 := by
    have h5' := n5_V025_eq (sym24 F) (by rw [(yf_pi24_5_4' F).2.2]; exact hb.ne')
    have hk5' : 0 < -(sym24 F).f 5 ((x ∘ pi24) 0) := neg_pos.mpr ((sym24 F).neg 5 0 (by decide))
    obtain ⟨h50, h51, h52⟩ := yf_pi24_5_4' F
    have hg11' : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := rfl
    have hg01' : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := rfl
    have hg02' : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := rfl
    have hg12' : Gm (x ∘ pi24) 1 2 = Gm x 1 2 := by
      have h12 : Gm (x ∘ pi24) 1 2 = Gm x 2 1 := rfl
      rw [h12]
      simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
    rw [h5', h50, h51, h52, hg11', hg01', hg02', hg12'] at hf5p_le
    by_contra hlt; push Not at hlt
    linarith [mul_pos hk5' (by linarith : 0 < (Gm x 2 2 - Gm x 0 2) * (Yf x 4 0 + Yf x 4 2 - 1) +
      Yf x 4 1 * (-Gm x 0 1 - -Gm x 1 2))]
  have hn7V5_nn : 0 ≤ -(((Yf x 5 0 + Yf x 5 1 - 1) + Yf x 5 2) *
      (Yf x 3 0 * (Gm x 0 0 + -Gm x 0 1) - (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 + -Gm x 0 1)) +
      Yf x 5 2 * (Yf x 3 0 + (Yf x 3 1 + Yf x 3 2 - 1)) *
        ((Gm x 1 1 + -Gm x 0 1) - (-Gm x 0 2 - -Gm x 1 2))) := by
    have h7 := n7_V025_eq F hf.ne'
    have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
    have hmul : 0 ≤ Yf x 3 0 * ⟪F.N 7, V025 x⟫ :=
      mul_nonneg hp.le hf7_nn
    rw [h7] at hmul
    by_contra hlt; push Not at hlt
    have hneg : -((Yf x 5 0 + Yf x 5 1 - 1 + Yf x 5 2) *
        (Yf x 3 0 * (Gm x 0 0 - Gm x 0 1) - (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 - Gm x 0 1)) +
        Yf x 5 2 * (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) *
          ((Gm x 1 1 - Gm x 0 1) - (-Gm x 0 2 - -Gm x 1 2))) < 0 := by linarith
    linarith [mul_neg_of_pos_of_neg hk7 hneg]
  exact g11b_opp_kill_alg (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2)
    (Yf x 3 0) (Yf x 4 1) (Yf x 5 2) (Yf x 3 1 + Yf x 3 2 - 1) (Yf x 4 0 + Yf x 4 2 - 1)
    (Yf x 5 0 + Yf x 5 1 - 1) hg00 hg11 hg22 hu01 hu02 hu12 hdet hp hb hf
    (o3_pos F hC) (o4_pos F hC) (o5_pos F hC)
    hCb hF4_le hF7_pos hFp7_pos hN5_pos hN5p_le hn7V5_nn

/-! ### Part 2: `A326` Sec. 2 `(A)` `046`-tie collapse via `(N4)` -/

private theorem n4_V025_alg (g00 g11 g22 u01 u02 u12 b f O4 O5 : ℝ)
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

private theorem n4_V025_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hf : Yf x 5 2 ≠ 0) :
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

/-- **`[A326 Sec. 2 (A)]`:** Under `OB1 x`, `CbarIn x`, `0 ≤ c1_025 x`, `0 ≤ c2_025 x`, and
`⟪F.N 4, V012 x⟫ ≤ 0`:
1. `(⟪F.N 4, V012 x⟫ = 0 ∧ 0 < c2_025 x) → ⟪F.N 4, V025 x⟫ < 0`;
2. `⟪F.N 4, V025 x⟫ = 0 → c2_025 x = 0`. -/
public theorem g11b_n4_V012_tie_collapse {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x)
    (hc1 : 0 ≤ c1_025 x) (hc2 : 0 ≤ c2_025 x) (hF4_le : ⟪F.N 4, V012 x⟫ ≤ 0) :
    ((⟪F.N 4, V012 x⟫ = 0 ∧ 0 < c2_025 x) → ⟪F.N 4, V025 x⟫ < 0) ∧
    (⟪F.N 4, V025 x⟫ = 0 → c2_025 x = 0) := by
  have hb : 0 < Yf x 4 1 := yf_p41 F hC
  have hf : 0 < Yf x 5 2 := yf_p52 F hC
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
  have hdet := gm_det_pos F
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
  have hD01 : 0 < (Gm x 1 1 + (-Gm x 0 1)) + (Gm x 0 0 + (-Gm x 0 1)) := by linarith
  have hw2 : 0 < w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) := by
    dsimp only [w2G]; linarith [mul_nonneg hA.le hu02, mul_nonneg hB.le hu12]
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hid : w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) *
      (Yf x 4 1 * ⟪F.N 4, V025 x⟫) =
      Yf x 5 2 * (-F.f 4 (x 1)) *
        (c1_025 x * (Yf x 4 1 * (Gm x 1 1 - Gm x 0 1) -
            (Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 - Gm x 0 1)) -
         ((Gm x 1 1 + (-Gm x 0 1)) + (Gm x 0 0 + (-Gm x 0 1))) * Yf x 4 1 * c2_025 x) := by
    rw [n4_V025_eq F hf.ne']
    have halg := n4_V025_alg (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2)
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
    have h4 := n4_V012_eq F
    have hmul : Yf x 4 1 * ⟪F.N 4, V012 x⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le hF4_le
    rw [h4] at hmul
    by_contra hlt; push Not at hlt
    linarith [mul_pos hk4 hlt]
  constructor
  · rintro ⟨h4z, hc2_pos⟩
    have hsc_z : Yf x 4 1 * (Gm x 1 1 - Gm x 0 1) -
        (Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 - Gm x 0 1) = 0 := by
      have h4 := n4_V012_eq F
      have hmul : Yf x 4 1 * ⟪F.N 4, V012 x⟫ = 0 := by rw [h4z, mul_zero]
      rw [h4] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hk4.ne'
    rw [hsc_z, mul_zero, zero_sub] at hid
    have hrhs_neg : Yf x 5 2 * (-F.f 4 (x 1)) *
        -(((Gm x 1 1 + (-Gm x 0 1)) + (Gm x 0 0 + (-Gm x 0 1))) * Yf x 4 1 * c2_025 x) < 0 := by
      have h1 : 0 < Yf x 5 2 * (-F.f 4 (x 1)) := mul_pos hf hk4
      have h2 : 0 < ((Gm x 1 1 + (-Gm x 0 1)) + (Gm x 0 0 + (-Gm x 0 1))) * Yf x 4 1 * c2_025 x :=
        mul_pos (mul_pos hD01 hb) hc2_pos
      nlinarith
    have hlhs_neg : w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) *
        (Yf x 4 1 * ⟪F.N 4, V025 x⟫) < 0 := by linarith
    by_contra hnn; push Not at hnn
    have hlhs_nn : 0 ≤ w2G (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) *
        (Yf x 4 1 * ⟪F.N 4, V025 x⟫) :=
      mul_nonneg hw2.le (mul_nonneg hb.le hnn)
    linarith
  · intro h4v_z
    rw [h4v_z, mul_zero, mul_zero] at hid
    have hzero : c1_025 x * (Yf x 4 1 * (Gm x 1 1 - Gm x 0 1) -
          (Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 - Gm x 0 1)) -
        ((Gm x 1 1 + (-Gm x 0 1)) + (Gm x 0 0 + (-Gm x 0 1))) * Yf x 4 1 * c2_025 x = 0 :=
      (mul_eq_zero.mp hid.symm).resolve_left (mul_pos hf hk4).ne'
    have hterm1 : c1_025 x * (Yf x 4 1 * (Gm x 1 1 - Gm x 0 1) -
        (Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 - Gm x 0 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc1 hsc_le
    have hterm2 : 0 ≤ ((Gm x 1 1 + (-Gm x 0 1)) + (Gm x 0 0 + (-Gm x 0 1))) * Yf x 4 1 * c2_025 x :=
      mul_nonneg (mul_pos hD01 hb).le hc2
    have hprod_z : ((Gm x 1 1 + (-Gm x 0 1)) + (Gm x 0 0 + (-Gm x 0 1))) * Yf x 4 1 * c2_025 x = 0 := by
      linarith
    exact (mul_eq_zero.mp hprod_z).resolve_left (mul_pos hD01 hb).ne'

/-! ### Part 3: Narrowed `A326` leaf definitions & `coreRest_of_tails6` -/

/-- **`[A326 ChainTailG11b_rem3]`:** Narrowed `ChainTailG11b_rem2'` with both opposite-view
branches killed (`g11b_opp_kill`) and `⟪N4, V012⟫ = 0` / `⟪N4, V025⟫ = 0` collapsed to
`c2_025 = 0 ∨ LC025Tie` (`g11b_n4_V012_tie_collapse`). -/
@[expose] public def ChainTailG11b_rem3 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    BoxL2 x F → BoxR2 x F →
    (LC126Fail x F ∨ LC126Tie x F) →
    (⟪F.N 7, V025 x⟫ < 0 ∨ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0) →
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) →
    (0 < ⟪F.N 5, V025 x⟫ ∨ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫) →
    ((0 < ⟪F.N 5, V025 x⟫ ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
      ((c1_025 x < 0 ∧ 0 < S5_num x) ∨
       (c2_025 x < 0 ∧ 0 < S4'_num x) ∨
       c2_025 x = 0 ∨ LC025Tie x F)) ∨
     (0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x) ∨
       (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x) ∨
       c2_025 (x ∘ pi24) = 0 ∨ LC025Tie (x ∘ pi24) (sym24 F)))) →
    False

private theorem s4p_of_s5_pi24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    S5_num (x ∘ pi24) = S4'_num x := by
  obtain ⟨h50, h51, h52⟩ := yf_pi24_5_4' F
  have hs21 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
  dsimp only [S5_num, S4'_num]
  rw [h50, h51, h52, show Gm (x ∘ pi24) 0 0 = Gm x 0 0 from rfl,
    show Gm (x ∘ pi24) 1 1 = Gm x 2 2 from rfl, show Gm (x ∘ pi24) 0 1 = Gm x 0 2 from rfl,
    show Gm (x ∘ pi24) 0 2 = Gm x 0 1 from rfl, show Gm (x ∘ pi24) 1 2 = Gm x 2 1 from rfl,
    hs21]

public theorem chainTailG11b_rem2'_of_rem3 (h11b : ChainTailG11b_rem3) :
    ChainTailG11b_rem2' := by
  intro x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos hdisj
  have hO := hCR.1
  have hC := cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
  have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
  have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
  rcases hdisj with ⟨hf5, hf7, hRest⟩ | ⟨hf5', hf7', hRest'⟩ | ⟨hf5, hf7_nn, _, hf5p_le⟩ |
      ⟨hf5', hf7p_nn, _, hf5_le⟩
  · rcases hRest with hc1 | hc2 | hn4 | hn4v | htie
    · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
        (Or.inl ⟨hf5, hf7, Or.inl ⟨hc1, c1_neg_forces_s5_pos F hO hC hc1⟩⟩)
    · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
        (Or.inl ⟨hf5, hf7, Or.inr (Or.inl ⟨hc2, c2_neg_forces_s4p_pos F hO hC hc2⟩)⟩)
    · by_cases htie : LC025Tie x F
      · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
          (Or.inl ⟨hf5, hf7, Or.inr (Or.inr (Or.inr htie))⟩)
      · by_cases hc1 : c1_025 x < 0
        · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
            (Or.inl ⟨hf5, hf7, Or.inl ⟨hc1, c1_neg_forces_s5_pos F hO hC hc1⟩⟩)
        · by_cases hc2 : c2_025 x < 0
          · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
              (Or.inl ⟨hf5, hf7, Or.inr (Or.inl ⟨hc2, c2_neg_forces_s4p_pos F hO hC hc2⟩)⟩)
          · push Not at hc1 hc2
            rcases eq_or_lt_of_le hc2 with hc2z | hc2pos
            · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
                (Or.inl ⟨hf5, hf7, Or.inr (Or.inr (Or.inl hc2z.symm))⟩)
            · have hf4_lt := (g11b_n4_V012_tie_collapse F hO hC hc1 hc2 hL2.1).1 ⟨hn4, hc2pos⟩
              have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' (yf_p52 F hC) hR2.1
              exact v025_026_contra hCR hf1 hf5 hf4_lt hf7 htie
    · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
        (Or.inl ⟨hf5, hf7, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn4v))))⟩)
    · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
        (Or.inl ⟨hf5, hf7, Or.inr (Or.inr (Or.inr htie))⟩)
  · rcases hRest' with hc1' | hc2' | hn4' | hn4v' | htie'
    · have hs4p : 0 < S4'_num x := by
        rw [← s4p_of_s5_pi24 F]
        exact c1_neg_forces_s5_pos (sym24 F) hO' hC' hc1'
      exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
        (Or.inr ⟨hf5', hf7', Or.inl ⟨hc1', hs4p⟩⟩)
    · have hs5 : 0 < S5_num x := by
        have heq : c2_025 (x ∘ pi24) = c1_025 x := by
          rw [c2_025_eq_c1_pi24 (sym24 F), hpi]
        rw [heq] at hc2'
        exact c1_neg_forces_s5_pos F hO hC hc2'
      exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
        (Or.inr ⟨hf5', hf7', Or.inr (Or.inl ⟨hc2', hs5⟩)⟩)
    · by_cases htie' : LC025Tie (x ∘ pi24) (sym24 F)
      · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
          (Or.inr ⟨hf5', hf7', Or.inr (Or.inr (Or.inr htie'))⟩)
      · by_cases hc1' : c1_025 (x ∘ pi24) < 0
        · have hs4p : 0 < S4'_num x := by
            rw [← s4p_of_s5_pi24 F]
            exact c1_neg_forces_s5_pos (sym24 F) hO' hC' hc1'
          exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
            (Or.inr ⟨hf5', hf7', Or.inl ⟨hc1', hs4p⟩⟩)
        · by_cases hc2' : c2_025 (x ∘ pi24) < 0
          · have hs5 : 0 < S5_num x := by
              have heq : c2_025 (x ∘ pi24) = c1_025 x := by
                rw [c2_025_eq_c1_pi24 (sym24 F), hpi]
              rw [heq] at hc2'
              exact c1_neg_forces_s5_pos F hO hC hc2'
            exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
              (Or.inr ⟨hf5', hf7', Or.inr (Or.inl ⟨hc2', hs5⟩)⟩)
          · push Not at hc1' hc2'
            rcases eq_or_lt_of_le hc2' with hc2z' | hc2pos'
            · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
                (Or.inr ⟨hf5', hf7', Or.inr (Or.inr (Or.inl hc2z'.symm))⟩)
            · have hf4p_lt := (g11b_n4_V012_tie_collapse (sym24 F) hO' hC' hc1' hc2' hR2.1).1
                ⟨hn4', hc2pos'⟩
              have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
                g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52 (sym24 F) hC')
                  (by rw [hsym4, hpi]; exact hL2.1)
              exact v025_026_contra_pi24 hCR hFC' hf1' hf5' hf4p_lt hf7' htie'
    · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
        (Or.inr ⟨hf5', hf7', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn4v'))))⟩)
    · exact h11b x F s t hCR hFC' hL2 hR2 hFail126 hDown hCb h5pos
        (Or.inr ⟨hf5', hf7', Or.inr (Or.inr (Or.inr htie'))⟩)
  · exact g11b_opp_kill F hO hC hL2 hR2 hCb hf5 hf7_nn hf5p_le
  · have hL2' : BoxL2 (x ∘ pi24) (sym24 F) := hR2
    have hsym5 : (sym24 (sym24 F)).N 5 = F.N 5 := rfl
    have hsym7 : (sym24 (sym24 F)).N 7 = F.N 7 := rfl
    have hR2' : BoxR2 (x ∘ pi24) (sym24 F) := by
      show BoxL2 ((x ∘ pi24) ∘ pi24) (sym24 (sym24 F))
      exact ⟨by rw [hsym4, hpi]; exact hL2.1, by rw [hsym7, hpi]; exact hL2.2⟩
    have hf5_le' : ⟪(sym24 (sym24 F)).N 5, V025 ((x ∘ pi24) ∘ pi24)⟫ ≤ 0 := by
      rw [hsym5, hpi]; exact hf5_le
    have hCb' : Yf (x ∘ pi24) 4 1 * Yf (x ∘ pi24) 5 2 <
        (Yf (x ∘ pi24) 4 0 + Yf (x ∘ pi24) 4 2 - 1) *
          (Yf (x ∘ pi24) 5 0 + Yf (x ∘ pi24) 5 1 - 1) := by
      obtain ⟨h50, h51, h52⟩ := yf_pi24_5_4' F
      obtain ⟨h40, h41, h42⟩ := yf_pi24_5_4' (sym24 F)
      have h40' : Yf (x ∘ pi24) 4 0 = Yf x 5 0 := by
        simpa [hpi] using h40.symm
      have h41' : Yf (x ∘ pi24) 4 1 = Yf x 5 2 := by
        simpa [hpi] using h42.symm
      have h42' : Yf (x ∘ pi24) 4 2 = Yf x 5 1 := by
        simpa [hpi] using h41.symm
      rw [h40', h41', h42', h50, h51, h52]
      linarith
    exact g11b_opp_kill (sym24 F) hO' hC' hL2' hR2' hCb' hf5' hf7p_nn hf5_le'

/-- **`[A326 Sec. 3 (A)]`:** Narrowed `ChainTailG12_12a_rem2` collapsing `⟪N4, V012⟫ = 0` to
`c2_025 = 0 ∨ LC025Tie` via `g11b_n4_V012_tie_collapse`. -/
@[expose] public def ChainTailG12_12a_rem3 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((BoxL1 x F ∧ BoxR2 x F ∧ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x) ∨
       (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x) ∨
       c2_025 (x ∘ pi24) = 0 ∨
       LC025Tie (x ∘ pi24) (sym24 F) ∨
       (⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ≤ 0 ∧ 0 < ⟪F.N 4, V126 x⟫ ∧
        ⟪F.N 2, V126 x⟫ ≤ 0 ∧ 0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧
        0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫))) ∨
     (BoxL2 x F ∧ BoxR1 x F ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
      ((c1_025 x < 0 ∧ 0 < S5_num x) ∨
       (c2_025 x < 0 ∧ 0 < S4'_num x) ∨
       c2_025 x = 0 ∨
       LC025Tie x F ∨
       (⟪F.N 5, V025 x⟫ ≤ 0 ∧ 0 < ⟪F.N 2, V126 x⟫ ∧
        ⟪F.N 4, V126 x⟫ ≤ 0 ∧ 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧
        0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪F.N 1, V025 x⟫)))) → False

public theorem chainTailG12_12a_rem2_of_rem3 (h12a : ChainTailG12_12a_rem3) :
    ChainTailG12_12a_rem2 := by
  intro x F s t hCR hFC' hFail126 hdisj
  have hO := hCR.1
  have hC := cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
  have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
  have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
  rcases hdisj with ⟨hL1, hR2, hDown, hRest⟩ | ⟨hL2, hR1, hDown, hRest⟩
  · rcases hRest with hc1 | hc2 | hn4' | htie' | hrem
    · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inl hc1⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inl hc2)⟩)
    · by_cases htie' : LC025Tie (x ∘ pi24) (sym24 F)
      · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inr (Or.inl htie')))⟩)
      · by_cases hc1' : c1_025 (x ∘ pi24) < 0
        · have hs4p : 0 < S4'_num x := by
            rw [← s4p_of_s5_pi24 F]
            exact c1_neg_forces_s5_pos (sym24 F) hO' hC' hc1'
          exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inl ⟨hc1', hs4p⟩⟩)
        · by_cases hc2' : c2_025 (x ∘ pi24) < 0
          · have hs5 : 0 < S5_num x := by
              have heq : c2_025 (x ∘ pi24) = c1_025 x := by
                rw [c2_025_eq_c1_pi24 (sym24 F), hpi]
              rw [heq] at hc2'
              exact c1_neg_forces_s5_pos F hO hC hc2'
            exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inl ⟨hc2', hs5⟩)⟩)
          · push Not at hc1' hc2'
            rcases eq_or_lt_of_le hc2' with hc2z' | hc2pos'
            · exact h12a x F s t hCR hFC' hFail126
                (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inl hc2z'.symm))⟩)
            · by_cases hf5' : 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫
              · have hf4p_lt := (g11b_n4_V012_tie_collapse (sym24 F) hO' hC' hc1' hc2' hR2.1).1
                  ⟨hn4', hc2pos'⟩
                have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
                  g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52 (sym24 F) hC')
                    (by rw [hsym4, hpi]; exact hL1.1)
                exact v025_026_contra_pi24 hCR hFC' hf1' hf5' hf4p_lt hDown htie'
              · push Not at hf5'
                have hf4pos : 0 < ⟪F.N 4, V126 x⟫ := by
                  by_contra h4le; push Not at h4le
                  exact absurd (g9a_126_up_at_V4 F hO hC (yf_p41 F hC) h4le) (not_lt.mpr hf5')
                have hf2le : ⟪F.N 2, V126 x⟫ ≤ 0 := by
                  by_contra h2gt; push Not at h2gt
                  exact lc126_uu_empty F hO hC ⟨h2gt, hf4pos⟩
                have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' (yf_p52 F hC) hR2.1
                have hf5 : 0 < ⟪F.N 5, V025 x⟫ := g9a_126_up_at_V5 F hO hC (yf_p52 F hC) hf2le
                have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
                  g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52 (sym24 F) hC')
                    (by rw [hsym4, hpi]; exact hL1.1)
                exact h12a x F s t hCR hFC' hFail126
                  (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨hf5', hf4pos, hf2le, hf1, hf5, hf1'⟩)))⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inr (Or.inl htie')))⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inr (Or.inr hrem)))⟩)
  · rcases hRest with hc1 | hc2 | hn4 | htie | hrem
    · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, Or.inl hc1⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inl hc2)⟩)
    · by_cases htie : LC025Tie x F
      · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inr (Or.inr (Or.inl htie)))⟩)
      · by_cases hc1 : c1_025 x < 0
        · exact h12a x F s t hCR hFC' hFail126
            (Or.inr ⟨hL2, hR1, hDown, Or.inl ⟨hc1, c1_neg_forces_s5_pos F hO hC hc1⟩⟩)
        · by_cases hc2 : c2_025 x < 0
          · exact h12a x F s t hCR hFC' hFail126
              (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inl ⟨hc2, c2_neg_forces_s4p_pos F hO hC hc2⟩)⟩)
          · push Not at hc1 hc2
            rcases eq_or_lt_of_le hc2 with hc2z | hc2pos
            · exact h12a x F s t hCR hFC' hFail126
                (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inr (Or.inl hc2z.symm))⟩)
            · by_cases hf5 : 0 < ⟪F.N 5, V025 x⟫
              · have hf4_lt := (g11b_n4_V012_tie_collapse F hO hC hc1 hc2 hL2.1).1 ⟨hn4, hc2pos⟩
                have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' (yf_p52 F hC) hR1.1
                exact v025_026_contra hCR hf1 hf5 hf4_lt hDown htie
              · push Not at hf5
                have hf2pos : 0 < ⟪F.N 2, V126 x⟫ := by
                  by_contra h2le; push Not at h2le
                  exact absurd (g9a_126_up_at_V5 F hO hC (yf_p52 F hC) h2le) (not_lt.mpr hf5)
                have hf4le : 0 ≥ ⟪F.N 4, V126 x⟫ := by
                  by_contra h4gt; push Not at h4gt
                  exact lc126_uu_empty F hO hC ⟨hf2pos, h4gt⟩
                have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
                  g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52 (sym24 F) hC')
                    (by rw [hsym4, hpi]; exact hL2.1)
                have hf5' : 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ :=
                  g9a_126_up_at_V4 F hO hC (yf_p41 F hC) hf4le
                have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' (yf_p52 F hC) hR1.1
                exact h12a x F s t hCR hFC' hFail126
                  (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨hf5, hf2pos, hf4le, hf1', hf5', hf1⟩)))⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inr (Or.inr (Or.inl htie)))⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inr (Or.inr (Or.inr hrem)))⟩)

/-- **`[A326 Sec. 3 (B)]`:** Under `CbarIn x`, `0 < ⟪F.N 7, V012 x⟫`, and `0 ≤ ⟪F.N 7, V025 x⟫`,
`A025 x < delta012 x` strictly. -/
public theorem g12b_n7_nonneg_forces_A_lt_delta {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x)
    (hF7 : 0 < ⟪F.N 7, V012 x⟫) (hf7_nn : 0 ≤ ⟪F.N 7, V025 x⟫) :
    A025 x < delta012 x := by
  have hp : 0 < Yf x 3 0 := yf_p30 F
  have hf : 0 < Yf x 5 2 := yf_p52 F hC
  have hO3 : 0 < Yf x 3 1 + Yf x 3 2 - 1 := o3_pos F hC
  have hO5 : 0 < Yf x 5 0 + Yf x 5 1 - 1 := o5_pos F hC
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have hF7_pos : 0 < Yf x 3 0 * (Gm x 0 0 - Gm x 0 1) -
      (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 - Gm x 0 1) := by
    have h7 := n7_V012_eq F
    have hmul : 0 < Yf x 3 0 * ⟪F.N 7, V012 x⟫ := mul_pos hp hF7
    rw [h7] at hmul
    exact pos_of_mul_pos_right hmul hk7.le
  have hn7_nn : 0 ≤ -( (Yf x 5 0 + Yf x 5 1 - 1 + Yf x 5 2) *
      (Yf x 3 0 * (Gm x 0 0 - Gm x 0 1) - (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 - Gm x 0 1)) +
      Yf x 5 2 * (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) *
        ((Gm x 1 1 - Gm x 0 1) - ((-Gm x 0 2) - (-Gm x 1 2))) ) := by
    have h7 := n7_V025_eq F hf.ne'
    have hmul : 0 ≤ Yf x 3 0 * ⟪F.N 7, V025 x⟫ := mul_nonneg hp.le hf7_nn
    rw [h7] at hmul
    by_contra hlt; push Not at hlt
    linarith [mul_neg_of_pos_of_neg hk7 hlt]
  have hpos1 : 0 < (Yf x 5 0 + Yf x 5 1 - 1 + Yf x 5 2) *
      (Yf x 3 0 * (Gm x 0 0 - Gm x 0 1) - (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 - Gm x 0 1)) :=
    mul_pos (by linarith) hF7_pos
  have hneg2 : Yf x 5 2 * (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) *
      ((Gm x 1 1 - Gm x 0 1) - ((-Gm x 0 2) - (-Gm x 1 2))) < 0 := by linarith
  have hpos_coeff : 0 < Yf x 5 2 * (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) :=
    mul_pos hf (by linarith)
  have hdiff : (Gm x 1 1 - Gm x 0 1) - ((-Gm x 0 2) - (-Gm x 1 2)) < 0 := by
    by_contra hnn; push Not at hnn
    linarith [mul_nonneg hpos_coeff.le hnn]
  dsimp only [A025, delta012]; linarith

/-- **`[A326 Sec. 3 (B)]`:** Narrowed `ChainTailG12_12b_rem'` adding `A025 < delta012` on the
`0 ≤ ⟪N7, V025⟫` branch, `0 < S5_num` / `0 < S4'_num` on `c1 < 0` / `c2 < 0`, and collapsing
`⟪N4, V012⟫ = 0` / `⟪N4, V025⟫ = 0` to `c2_025 = 0 ∨ LC025Tie`. -/
@[expose] public def ChainTailG12_12b_rem2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((BoxL1 x F ∧ BoxR2 x F ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      ((0 ≤ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ ∧ A025 (x ∘ pi24) < delta012 (x ∘ pi24)) ∨
       (⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
        ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x) ∨
         (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x) ∨
         c2_025 (x ∘ pi24) = 0 ∨ LC025Tie (x ∘ pi24) (sym24 F))))) ∨
     (BoxL2 x F ∧ BoxR1 x F ∧ 0 < ⟪F.N 5, V025 x⟫ ∧
      ((0 ≤ ⟪F.N 7, V025 x⟫ ∧ A025 x < delta012 x) ∨
       (⟪F.N 7, V025 x⟫ < 0 ∧
        ((c1_025 x < 0 ∧ 0 < S5_num x) ∨
         (c2_025 x < 0 ∧ 0 < S4'_num x) ∨
         c2_025 x = 0 ∨ LC025Tie x F))))) → False

public theorem chainTailG12_12b_rem'_of_rem2 (h12b : ChainTailG12_12b_rem2) :
    ChainTailG12_12b_rem' := by
  intro x F s t hCR hFC' hFail126 hdisj
  have hO := hCR.1
  have hC := cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
  have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
  have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
  rcases hdisj with ⟨hL1, hR2, hf5', hRest'⟩ | ⟨hL2, hR1, hf5, hRest⟩
  · rcases hRest' with hf7p_nn | ⟨hf7p_lt, hSub'⟩
    · have hAd := g12b_n7_nonneg_forces_A_lt_delta (sym24 F) hC' hR2.2 hf7p_nn
      exact h12b x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hf5', Or.inl ⟨hf7p_nn, hAd⟩⟩)
    · rcases hSub' with hc1' | hc2' | hn4' | hn4v' | htie'
      · have hs4p : 0 < S4'_num x := by
          rw [← s4p_of_s5_pi24 F]
          exact c1_neg_forces_s5_pos (sym24 F) hO' hC' hc1'
        exact h12b x F s t hCR hFC' hFail126
          (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hf7p_lt, Or.inl ⟨hc1', hs4p⟩⟩⟩)
      · have hs5 : 0 < S5_num x := by
          have heq : c2_025 (x ∘ pi24) = c1_025 x := by
            rw [c2_025_eq_c1_pi24 (sym24 F), hpi]
          rw [heq] at hc2'
          exact c1_neg_forces_s5_pos F hO hC hc2'
        exact h12b x F s t hCR hFC' hFail126
          (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hf7p_lt, Or.inr (Or.inl ⟨hc2', hs5⟩)⟩⟩)
      · by_cases htie' : LC025Tie (x ∘ pi24) (sym24 F)
        · exact h12b x F s t hCR hFC' hFail126
            (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hf7p_lt, Or.inr (Or.inr (Or.inr htie'))⟩⟩)
        · by_cases hc1' : c1_025 (x ∘ pi24) < 0
          · have hs4p : 0 < S4'_num x := by
              rw [← s4p_of_s5_pi24 F]
              exact c1_neg_forces_s5_pos (sym24 F) hO' hC' hc1'
            exact h12b x F s t hCR hFC' hFail126
              (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hf7p_lt, Or.inl ⟨hc1', hs4p⟩⟩⟩)
          · by_cases hc2' : c2_025 (x ∘ pi24) < 0
            · have hs5 : 0 < S5_num x := by
                have heq : c2_025 (x ∘ pi24) = c1_025 x := by
                  rw [c2_025_eq_c1_pi24 (sym24 F), hpi]
                rw [heq] at hc2'
                exact c1_neg_forces_s5_pos F hO hC hc2'
              exact h12b x F s t hCR hFC' hFail126
                (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hf7p_lt, Or.inr (Or.inl ⟨hc2', hs5⟩)⟩⟩)
            · push Not at hc1' hc2'
              rcases eq_or_lt_of_le hc2' with hc2z' | hc2pos'
              · exact h12b x F s t hCR hFC' hFail126
                  (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hf7p_lt, Or.inr (Or.inr (Or.inl hc2z'.symm))⟩⟩)
              · have hf4p_lt := (g11b_n4_V012_tie_collapse (sym24 F) hO' hC' hc1' hc2' hR2.1).1
                  ⟨hn4', hc2pos'⟩
                have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
                  g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52 (sym24 F) hC')
                    (by rw [hsym4, hpi]; exact hL1.1)
                exact v025_026_contra_pi24 hCR hFC' hf1' hf5' hf4p_lt hf7p_lt htie'
      · exact h12b x F s t hCR hFC' hFail126
          (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hf7p_lt, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn4v'))))⟩⟩)
      · exact h12b x F s t hCR hFC' hFail126
          (Or.inl ⟨hL1, hR2, hf5', Or.inr ⟨hf7p_lt, Or.inr (Or.inr (Or.inr htie'))⟩⟩)
  · rcases hRest with hf7_nn | ⟨hf7_lt, hSub⟩
    · have hAd := g12b_n7_nonneg_forces_A_lt_delta F hC hL2.2 hf7_nn
      exact h12b x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hf5, Or.inl ⟨hf7_nn, hAd⟩⟩)
    · rcases hSub with hc1 | hc2 | hn4 | hn4v | htie
      · exact h12b x F s t hCR hFC' hFail126
          (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hf7_lt, Or.inl ⟨hc1, c1_neg_forces_s5_pos F hO hC hc1⟩⟩⟩)
      · exact h12b x F s t hCR hFC' hFail126
          (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hf7_lt, Or.inr (Or.inl ⟨hc2, c2_neg_forces_s4p_pos F hO hC hc2⟩)⟩⟩)
      · by_cases htie : LC025Tie x F
        · exact h12b x F s t hCR hFC' hFail126
            (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hf7_lt, Or.inr (Or.inr (Or.inr htie))⟩⟩)
        · by_cases hc1 : c1_025 x < 0
          · exact h12b x F s t hCR hFC' hFail126
              (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hf7_lt, Or.inl ⟨hc1, c1_neg_forces_s5_pos F hO hC hc1⟩⟩⟩)
          · by_cases hc2 : c2_025 x < 0
            · exact h12b x F s t hCR hFC' hFail126
                (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hf7_lt, Or.inr (Or.inl ⟨hc2, c2_neg_forces_s4p_pos F hO hC hc2⟩)⟩⟩)
            · push Not at hc1 hc2
              rcases eq_or_lt_of_le hc2 with hc2z | hc2pos
              · exact h12b x F s t hCR hFC' hFail126
                  (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hf7_lt, Or.inr (Or.inr (Or.inl hc2z.symm))⟩⟩)
              · have hf4_lt := (g11b_n4_V012_tie_collapse F hO hC hc1 hc2 hL2.1).1 ⟨hn4, hc2pos⟩
                have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' (yf_p52 F hC) hR1.1
                exact v025_026_contra hCR hf1 hf5 hf4_lt hf7_lt htie
      · exact h12b x F s t hCR hFC' hFail126
          (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hf7_lt, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn4v))))⟩⟩)
      · exact h12b x F s t hCR hFC' hFail126
          (Or.inr ⟨hL2, hR1, hf5, Or.inr ⟨hf7_lt, Or.inr (Or.inr (Or.inr htie))⟩⟩)

/-- **`[A326 Sec. 3 (C)]`:** Narrowed `ChainTailG13_leaf` adding the double `μ`-overflow
consequences `(S5_num x ≤ 0 ∧ S4'_num x ≤ 0) → 0 < c1_025 x ∧ 0 < c2_025 x` and
`(S5_num x < 0 ∧ S4'_num x < 0) → 0 ≤ S3''_num x`. -/
@[expose] public def ChainTailG13_leaf2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    (0 ≤ S5_num x ∨ 0 ≤ S4'_num x ∨ 0 ≤ S3''_num x) →
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) →
    (S5_num x ≤ 0 → H3_num x < 0 ∧ H4_num x < 0 ∧ 0 < c1_025 x) →
    (S4'_num x ≤ 0 → H3_num (x ∘ pi24) < 0 ∧ H4_num (x ∘ pi24) < 0 ∧ 0 < c1_025 (x ∘ pi24)) →
    ((S5_num x ≤ 0 ∧ S4'_num x ≤ 0) → 0 < c1_025 x ∧ 0 < c2_025 x) →
    ((S5_num x < 0 ∧ S4'_num x < 0) → 0 ≤ S3''_num x) →
    ((BoxL3 x F ∧ ⟪F.N 7, V012 x⟫ < 0 ∧ ((0 ≤ S5_num x ∧ H3_num x < H4_num x ∧ H4_num x < 0) → 1 < s)) ∨
     (BoxR3 x F ∧ ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ < 0 ∧
      ((0 ≤ S4'_num x ∧ H3_num (x ∘ pi24) < H4_num (x ∘ pi24) ∧ H4_num (x ∘ pi24) < 0) → 1 < t)) ∨
     (BoxL1b x F ∧ (H3_num x ≤ 0 ∨ H4_num x ≤ 0)) ∨
     (BoxR1b x F ∧ (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0))) →
    (LC012Fail x F ∨ LC012Tie x F) →
    (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
    (LC126Fail x F ∨ LC126Tie x F) → False

public theorem chainTailG13_leaf_of_leaf2 (h13 : ChainTailG13_leaf2) :
    ChainTailG13_leaf := by
  intro x F s t hCR hFC' hS hCb hg1 hg2 hBox h012 h012' h126
  have hboth : (S5_num x ≤ 0 ∧ S4'_num x ≤ 0) → 0 < c1_025 x ∧ 0 < c2_025 x :=
    fun ⟨hs5, hs4⟩ => ⟨(hg1 hs5).2.2, by rw [c2_025_eq_c1_pi24 F]; exact (hg2 hs4).2.2⟩
  have hstrict : (S5_num x < 0 ∧ S4'_num x < 0) → 0 ≤ S3''_num x := by
    rintro ⟨hs5, hs4⟩
    rcases hS with h | h | h
    · exact absurd h (not_le.mpr hs5)
    · exact absurd h (not_le.mpr hs4)
    · exact h
  exact h13 x F s t hCR hFC' hS hCb hg1 hg2 hboth hstrict hBox h012 h012' h126

/-- **`[A326 Sec. 3 (D)]`:** Narrowed `ChainTailG10DU_leaf` tightening `0 ≤ ⟪N4, V025⟫ ∨ LC025Tie`
to `0 < ⟪N4, V025⟫ ∨ LC025Tie` (since `⟪N4, V025⟫ = 0` is in `LC025Tie`). -/
@[expose] public def ChainTailG10DU_leaf2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    BoxL1a x F → BoxR1a x F →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((⟪F.N 2, V126 x⟫ ≤ 0 ∧ (LC025Fail x F ∨ LC025Tie x F) ∧
      0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧
      ((H3_num x ≤ 0 ∨ H4_num x ≤ 0) ∨
       (0 < S5_num x ∧ 0 < H3_num x ∧ 0 < H4_num x ∧
        (0 ≤ ⟪F.N 7, V025 x⟫ ∨ (⟪F.N 7, V025 x⟫ < 0 ∧ (0 < ⟪F.N 4, V025 x⟫ ∨ LC025Tie x F)))))) ∨
     (⟪F.N 4, V126 x⟫ ≤ 0 ∧ (LC025Fail (x ∘ pi24) (sym24 F) ∨ LC025Tie (x ∘ pi24) (sym24 F)) ∧
      0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      ((H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0) ∨
       (0 < S4'_num x ∧ 0 < H3_num (x ∘ pi24) ∧ 0 < H4_num (x ∘ pi24) ∧
        (0 ≤ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ ∨
         (⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
          (0 < ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ ∨ LC025Tie (x ∘ pi24) (sym24 F)))))))) → False

public theorem chainTailG10DU_leaf_of_leaf2 (h10 : ChainTailG10DU_leaf2) :
    ChainTailG10DU_leaf := by
  intro x F s t hCR hFC' hL1a hR1a h126 hdisj
  rcases hdisj with ⟨h2le, h025, hf1, hf5, hSub⟩ | ⟨h4le, h025', hf1', hf5', hSub'⟩
  · rcases hSub with hH | ⟨hs5, h3, h4, hf7⟩
    · exact h10 x F s t hCR hFC' hL1a hR1a h126 (Or.inl ⟨h2le, h025, hf1, hf5, Or.inl hH⟩)
    · rcases hf7 with hf7_nn | ⟨hf7_lt, h4v⟩
      · exact h10 x F s t hCR hFC' hL1a hR1a h126
          (Or.inl ⟨h2le, h025, hf1, hf5, Or.inr ⟨hs5, h3, h4, Or.inl hf7_nn⟩⟩)
      · have h4v' : 0 < ⟪F.N 4, V025 x⟫ ∨ LC025Tie x F := by
          rcases h4v with h4nn | htie
          · rcases eq_or_lt_of_le h4nn with h4z | h4pos
            · exact Or.inr (Or.inr (Or.inl h4z.symm))
            · exact Or.inl h4pos
          · exact Or.inr htie
        exact h10 x F s t hCR hFC' hL1a hR1a h126
          (Or.inl ⟨h2le, h025, hf1, hf5, Or.inr ⟨hs5, h3, h4, Or.inr ⟨hf7_lt, h4v'⟩⟩⟩)
  · rcases hSub' with hH' | ⟨hs4, h3', h4', hf7'⟩
    · exact h10 x F s t hCR hFC' hL1a hR1a h126 (Or.inr ⟨h4le, h025', hf1', hf5', Or.inl hH'⟩)
    · rcases hf7' with hf7_nn' | ⟨hf7_lt', h4v'⟩
      · exact h10 x F s t hCR hFC' hL1a hR1a h126
          (Or.inr ⟨h4le, h025', hf1', hf5', Or.inr ⟨hs4, h3', h4', Or.inl hf7_nn'⟩⟩)
      · have h4v'' : 0 < ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ ∨ LC025Tie (x ∘ pi24) (sym24 F) := by
          rcases h4v' with h4nn' | htie'
          · rcases eq_or_lt_of_le h4nn' with h4z' | h4pos'
            · exact Or.inr (Or.inr (Or.inl h4z'.symm))
            · exact Or.inl h4pos'
          · exact Or.inr htie'
        exact h10 x F s t hCR hFC' hL1a hR1a h126
          (Or.inr ⟨h4le, h025', hf1', hf5', Or.inr ⟨hs4, h3', h4', Or.inr ⟨hf7_lt', h4v''⟩⟩⟩)

/-- Assembles `CoreRest` from the `A326`-narrowed leaf goals. -/
public theorem coreRest_of_tails6
    (hG10DU : ChainTailG10DU_leaf2) (hG11b : ChainTailG11b_rem3)
    (hG12a : ChainTailG12_12a_rem3) (hG12b : ChainTailG12_12b_rem2)
    (hG13 : ChainTailG13_leaf2) :
    CoreRest :=
  coreRest_of_tails'''''
    (chainTailG10DU_leaf_of_leaf2 hG10DU)
    (chainTailG11b_rem2'_of_rem3 hG11b)
    (chainTailG12_12a_rem2_of_rem3 hG12a)
    (chainTailG12_12b_rem'_of_rem2 hG12b)
    (chainTailG13_leaf_of_leaf2 hG13)

end Minimality.ChainTails6
