module

public import Minimality.ChainTails7

/-!
# ChainTails8 — `A327` `G12_12a` Opposite-View Reuse (`HT241`)

Formalizes `A327` Sec. 1 `G12a_OPP_REUSE`:
1. `g12a_opp_kill_of_A_lt_delta`: reuses `A326` Sec. 1 Steps 2–6 (which only need
   `⟪F.N 4, V012 x⟫ ≤ 0` from `BoxL1`, `BoxR2`, `b * f < O4 * O5`, `0 < ⟪F.N 5, V025 x⟫`,
   `⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ≤ 0`, and `A025 x < delta012 x`) to deduce
   `⟪F.N 7, V025 x⟫ < 0` strictly.
2. `ChainTailG12_12a_rem5`: narrows `ChainTailG12_12a_rem4` by adding
   `(Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) →
     A025 x < delta012 x → ⟪F.N 7, V025 x⟫ < 0)` (and `pi24` mirror) on the `⟪N5, V025⟫ ≤ 0`
   branches.
3. `coreRest_of_tails8`: assembles `CoreRest` from `ChainTailG10DU_leaf2`,
   `ChainTailG11b_rem4`, `ChainTailG12_12a_rem5`, `ChainTailG12_12b_rem3`, and
   `ChainTailG13_leaf2`.
-/

namespace Minimality.ChainTails8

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
open Minimality.ChainTails6 Minimality.ChainTails7

private theorem yf_pi24_5_4'' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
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

private theorem yf_pi24_3_3'' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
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

private theorem yf_p30' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 3
  have h0 : Yf x 3 0 = oblX0 x 3 := by simp [Yf, hob]
  rw [h0]; exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

private theorem yf_p41'' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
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

private theorem yf_p52'' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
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

private theorem o3_pos' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 3
  have h0 : Yf x 3 0 = oblX0 x 3 := by simp [Yf, hob]
  have h1 : Yf x 3 1 = oblX2 x 3 := by simp [Yf, hob]
  have h2 : Yf x 3 2 = oblX6 x 3 := by simp [Yf, hob]
  have ho3 : 0 < (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by rw [h0, h1, h2]; exact hC.1
  exact (div_pos_iff.mp ho3).elim (fun ⟨h, _⟩ => h) (fun ⟨_, h⟩ => absurd (yf_p30' F) (not_lt.mpr h.le))

private theorem o4_pos' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) : 0 < Yf x 4 0 + Yf x 4 2 - 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 4
  have h0 : Yf x 4 0 = oblX0 x 4 := by simp [Yf, hob]
  have h1 : Yf x 4 1 = oblX2 x 4 := by simp [Yf, hob]
  have h2 : Yf x 4 2 = oblX6 x 4 := by simp [Yf, hob]
  have ho4 : 0 < (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 := by rw [h0, h1, h2]; exact hC.2.1
  exact (div_pos_iff.mp ho4).elim (fun ⟨h, _⟩ => h) (fun ⟨_, h⟩ => absurd (yf_p41'' F hC) (not_lt.mpr h.le))

private theorem o5_pos' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) : 0 < Yf x 5 0 + Yf x 5 1 - 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 5
  have h0 : Yf x 5 0 = oblX0 x 5 := by simp [Yf, hob]
  have h1 : Yf x 5 1 = oblX2 x 5 := by simp [Yf, hob]
  have h2 : Yf x 5 2 = oblX6 x 5 := by simp [Yf, hob]
  have ho5 : 0 < (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by rw [h0, h1, h2]; exact hC.2.2.1
  exact (div_pos_iff.mp ho5).elim (fun ⟨h, _⟩ => h) (fun ⟨_, h⟩ => absurd (yf_p52'' F hC) (not_lt.mpr h.le))

private theorem n4_V012_eq'' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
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

private theorem n7_V012_eq'' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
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

private theorem n5_V025_eq'' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hf : Yf x 5 2 ≠ 0) :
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

private theorem n7_V025_eq'' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hf : Yf x 5 2 ≠ 0) :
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

private theorem g12a_opp_steps2to5
    (g00 g11 g22 u01 u02 u12 b f O4 O5 : ℝ)
    (hg00 : 0 < g00) (hg11 : 0 < g11) (hg22 : 0 < g22)
    (hu01 : 0 ≤ u01) (hu02 : 0 ≤ u02) (hu12 : 0 ≤ u12)
    (hdet : 0 < detG3 g00 g11 g22 u01 u02 u12)
    (hb : 0 < b) (_hf : 0 < f)
    (hO4 : 0 < O4) (hO5 : 0 < O5) (hCb : b * f < O4 * O5)
    (hF4_le : b * (g11 + u01) - O4 * (g00 + u01) ≤ 0)
    (hN5p_le : (g22 + u02) * O4 + b * (u01 - u12) ≤ 0)
    (hA_lt_delta : g11 + u01 < u02 - u12) :
    0 < u12 ∧
    0 < g00 * g22 - u02 ^ 2 ∧
    f * (g22 + u02) < O5 * u12 ∧
    g00 * u12 + (g00 * g22 - u02 ^ 2) < (g00 + u01) * (g22 + u02) - (g11 + u01) * (g00 + u02) ∧
    (g22 + u02) * u12 < g00 * g22 - u02 ^ 2 := by
  set A := g11 + u01
  set B := g00 + u01
  set Ap := g22 + u02
  set Bp := g00 + u02
  set M11 := g00 * g22 - u02 ^ 2
  set M22 := g00 * g11 - u01 ^ 2
  have hA : 0 < A := add_pos_of_pos_of_nonneg hg11 hu01
  have hB : 0 < B := add_pos_of_pos_of_nonneg hg00 hu01
  have hAp : 0 < Ap := add_pos_of_pos_of_nonneg hg22 hu02
  have hBp : 0 < Bp := add_pos_of_pos_of_nonneg hg00 hu02
  have hM11 : 0 < M11 := by
    have hmul : g11 * M11 = detG3 g00 g11 g22 u01 u02 u12 +
        u01 * (g22 * u01 + u02 * u12) + u12 * (g00 * u12 + u01 * u02) := by
      dsimp only [M11, detG3]; ring
    have hp1 : 0 ≤ g22 * u01 + u02 * u12 := add_nonneg (mul_nonneg hg22.le hu01) (mul_nonneg hu02 hu12)
    have hp2 : 0 ≤ g00 * u12 + u01 * u02 := add_nonneg (mul_nonneg hg00.le hu12) (mul_nonneg hu01 hu02)
    have hrhs : 0 < g11 * M11 := by rw [hmul]; linarith [mul_nonneg hu01 hp1, mul_nonneg hu12 hp2]
    exact pos_of_mul_pos_right hrhs hg11.le
  have hM22 : 0 < M22 := by
    have hmul : g22 * M22 = detG3 g00 g11 g22 u01 u02 u12 +
        u02 * (g11 * u02 + u01 * u12) + u12 * (g00 * u12 + u01 * u02) := by
      dsimp only [M22, detG3]; ring
    have hp1 : 0 ≤ g11 * u02 + u01 * u12 := add_nonneg (mul_nonneg hg11.le hu02) (mul_nonneg hu01 hu12)
    have hp2 : 0 ≤ g00 * u12 + u01 * u02 := add_nonneg (mul_nonneg hg00.le hu12) (mul_nonneg hu01 hu02)
    have hrhs : 0 < g22 * M22 := by rw [hmul]; linarith [mul_nonneg hu02 hp1, mul_nonneg hu12 hp2]
    exact pos_of_mul_pos_right hrhs hg22.le
  have hu02_gt : g11 + u01 + u12 < u02 := by linarith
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
  have hBu12 : B * u01 + Ap * A ≤ B * u12 := by
    have h1 : b * A ≤ O4 * B := by dsimp [A, B]; linarith
    have h3 : Ap * O4 * B ≤ b * (u12 - u01) * B := mul_le_mul_of_nonneg_right hbu12 hB.le
    have h4 : b * (B * u01 + Ap * A) ≤ b * (B * u12) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hAp.le]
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

private theorem g12a_opp_steps2to6_alg
    (g00 g11 g22 u01 u02 u12 p b f O3 O4 O5 : ℝ)
    (hg00 : 0 < g00) (hg11 : 0 < g11) (hg22 : 0 < g22)
    (hu01 : 0 ≤ u01) (hu02 : 0 ≤ u02) (hu12 : 0 ≤ u12)
    (hdet : 0 < detG3 g00 g11 g22 u01 u02 u12)
    (hp : 0 < p) (hb : 0 < b) (hf : 0 < f)
    (hO4 : 0 < O4) (hO5 : 0 < O5) (hCb : b * f < O4 * O5)
    (hF4_le : b * (g11 + u01) - O4 * (g00 + u01) ≤ 0)
    (hFp7_pos : 0 < p * (g00 + u02) - O3 * (g22 + u02))
    (hN5_pos : 0 < (g11 + u01) * O5 + f * (u02 - u12))
    (hN5p_le : (g22 + u02) * O4 + b * (u01 - u12) ≤ 0)
    (hA_lt_delta : g11 + u01 < u02 - u12)
    (hn7V5_nn : 0 ≤ -((O5 + f) * (p * (g00 + u01) - O3 * (g11 + u01)) +
        f * (p + O3) * ((g11 + u01) - (u02 - u12)))) : False := by
  obtain ⟨hu12_pos, hM11, hO5u12, hBA_diff, hM11_gt⟩ :=
    g12a_opp_steps2to5 g00 g11 g22 u01 u02 u12 b f O4 O5
      hg00 hg11 hg22 hu01 hu02 hu12 hdet hb hf hO4 hO5 hCb hF4_le hN5p_le hA_lt_delta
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

/-- **`[A327 Sec. 1 G12a_OPP_REUSE]`:** On `OB1 x`, `CbarIn x`, `⟪F.N 4, V012 x⟫ ≤ 0`,
`BoxR2 x F`, `b * f < O4 * O5`, `0 < ⟪F.N 5, V025 x⟫`, `⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ≤ 0`,
if `A025 x < delta012 x` then `⟪F.N 7, V025 x⟫ < 0` strictly. -/
public theorem g12a_opp_kill_of_A_lt_delta {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x)
    (hF4 : ⟪F.N 4, V012 x⟫ ≤ 0) (hR2 : BoxR2 x F)
    (hCb : Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1))
    (hf5 : 0 < ⟪F.N 5, V025 x⟫)
    (hf5p_le : ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ≤ 0)
    (hAd : A025 x < delta012 x) :
    ⟪F.N 7, V025 x⟫ < 0 := by
  by_contra h7_nn; push Not at h7_nn
  have hp := yf_p30' F
  have hb := yf_p41'' F hC
  have hf := yf_p52'' F hC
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
  have hF4_le : Yf x 4 1 * (Gm x 1 1 + -Gm x 0 1) -
      (Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 + -Gm x 0 1) ≤ 0 := by
    have h4 := n4_V012_eq'' F
    have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
    have h1 : (-F.f 4 (x 1)) * (Yf x 4 1 * (Gm x 1 1 - Gm x 0 1) -
        (Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 - Gm x 0 1)) ≤ 0 := by
      rw [← h4]; exact mul_nonpos_of_nonneg_of_nonpos hb.le hF4
    by_contra hlt; push Not at hlt
    linarith [mul_pos hk4 (by linarith : 0 < Yf x 4 1 * (Gm x 1 1 - Gm x 0 1) -
      (Yf x 4 0 + Yf x 4 2 - 1) * (Gm x 0 0 - Gm x 0 1))]
  have hFp7_pos : 0 < Yf x 3 0 * (Gm x 0 0 + -Gm x 0 2) -
      (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 2 2 + -Gm x 0 2) := by
    have h7' := n7_V012_eq'' (sym24 F)
    have hk7' : 0 < -(sym24 F).f 7 ((x ∘ pi24) 1) := neg_pos.mpr ((sym24 F).neg 7 1 (by decide))
    obtain ⟨h30, h31, h32⟩ := yf_pi24_3_3'' F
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
    have h5 := n5_V025_eq'' F hf.ne'
    have hk5 : 0 < -F.f 5 (x 0) := neg_pos.mpr (F.neg 5 0 (by decide))
    rw [h5] at hf5
    have hpos := pos_of_mul_pos_right hf5 hk5.le
    linarith
  have hN5p_le : (Gm x 2 2 + -Gm x 0 2) * (Yf x 4 0 + Yf x 4 2 - 1) +
      Yf x 4 1 * (-Gm x 0 1 - -Gm x 1 2) ≤ 0 := by
    have h5' := n5_V025_eq'' (sym24 F) (by rw [(yf_pi24_5_4'' F).2.2]; exact hb.ne')
    have hk5' : 0 < -(sym24 F).f 5 ((x ∘ pi24) 0) := neg_pos.mpr ((sym24 F).neg 5 0 (by decide))
    obtain ⟨h50, h51, h52⟩ := yf_pi24_5_4'' F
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
  have hA_lt_delta : Gm x 1 1 + -Gm x 0 1 < -Gm x 0 2 - -Gm x 1 2 := by
    dsimp only [A025, delta012] at hAd; linarith
  have hn7V5_nn : 0 ≤ -(((Yf x 5 0 + Yf x 5 1 - 1) + Yf x 5 2) *
      (Yf x 3 0 * (Gm x 0 0 + -Gm x 0 1) - (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 + -Gm x 0 1)) +
      Yf x 5 2 * (Yf x 3 0 + (Yf x 3 1 + Yf x 3 2 - 1)) *
        ((Gm x 1 1 + -Gm x 0 1) - (-Gm x 0 2 - -Gm x 1 2))) := by
    have h7 := n7_V025_eq'' F hf.ne'
    have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
    have hmul : 0 ≤ Yf x 3 0 * ⟪F.N 7, V025 x⟫ := mul_nonneg hp.le h7_nn
    rw [h7] at hmul
    by_contra hlt; push Not at hlt
    have hneg : -((Yf x 5 0 + Yf x 5 1 - 1 + Yf x 5 2) *
        (Yf x 3 0 * (Gm x 0 0 - Gm x 0 1) - (Yf x 3 1 + Yf x 3 2 - 1) * (Gm x 1 1 - Gm x 0 1)) +
        Yf x 5 2 * (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) *
          ((Gm x 1 1 - Gm x 0 1) - (-Gm x 0 2 - -Gm x 1 2))) < 0 := by linarith
    linarith [mul_neg_of_pos_of_neg hk7 hneg]
  exact g12a_opp_steps2to6_alg (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2)
    (Yf x 3 0) (Yf x 4 1) (Yf x 5 2) (Yf x 3 1 + Yf x 3 2 - 1) (Yf x 4 0 + Yf x 4 2 - 1)
    (Yf x 5 0 + Yf x 5 1 - 1) hg00 hg11 hg22 hu01 hu02 hu12 hdet hp hb hf (o4_pos' F hC) (o5_pos' F hC)
    hCb hF4_le hFp7_pos hN5_pos hN5p_le hA_lt_delta hn7V5_nn

/-- **`[A327 Sec. 1 G12a_OPP_REUSE]`:** Narrowed `ChainTailG12_12a_rem4` adding
`(Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) →
  A025 x < delta012 x → ⟪F.N 7, V025 x⟫ < 0)` (and `pi24` mirror) on the `⟪N5, V025⟫ ≤ 0`
branches. -/
@[expose] public def ChainTailG12_12a_rem5 : Prop :=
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
        0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧
        ((Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) ∧
          A025 x < delta012 x) → ⟪F.N 7, V025 x⟫ < 0)))) ∨
     (BoxL2 x F ∧ BoxR1 x F ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
      0 < ⟪F.N 1, V025 x⟫ ∧
      ((c1_025 x < 0 ∧ 0 < S5_num x) ∨
       (c2_025 x < 0 ∧ 0 < S4'_num x) ∨
       LC025Tie x F ∨
       (⟪F.N 5, V025 x⟫ ≤ 0 ∧ 0 < ⟪F.N 2, V126 x⟫ ∧
        ⟪F.N 4, V126 x⟫ ≤ 0 ∧ 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧
        0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪F.N 1, V025 x⟫ ∧
        ((Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) ∧
          A025 (x ∘ pi24) < delta012 (x ∘ pi24)) →
         ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0))))) → False

public theorem chainTailG12_12a_rem4_of_rem5 (h12a : ChainTailG12_12a_rem5) :
    ChainTailG12_12a_rem4 := by
  intro x F s t hCR hFC' hFail126 hdisj
  have hO := hCR.1
  have hC := cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
  have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
  have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
  have hsym5 : (sym24 (sym24 F)).N 5 = F.N 5 := rfl
  have hsym7 : (sym24 (sym24 F)).N 7 = F.N 7 := rfl
  rcases hdisj with ⟨hL1, hR2, hDown, hf1', hRest⟩ | ⟨hL2, hR1, hDown, hf1, hRest⟩
  · rcases hRest with hc1 | hc2 | htie' | ⟨hf5', hf4pos, hf2le, hf1, hf5, hf1''⟩
    · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, hf1', Or.inl hc1⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, hf1', Or.inr (Or.inl hc2)⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, hf1', Or.inr (Or.inr (Or.inl htie'))⟩)
    · have h7 : (Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) ∧
          A025 x < delta012 x) → ⟪F.N 7, V025 x⟫ < 0 :=
        fun ⟨hCb, hAd⟩ => g12a_opp_kill_of_A_lt_delta F hO hC hL1.1 hR2 hCb hf5 hf5' hAd
      exact h12a x F s t hCR hFC' hFail126
        (Or.inl ⟨hL1, hR2, hDown, hf1', Or.inr (Or.inr (Or.inr ⟨hf5', hf4pos, hf2le, hf1, hf5, hf1'', h7⟩))⟩)
  · rcases hRest with hc1 | hc2 | htie | ⟨hf5, hf2pos, hf4le, hf1', hf5', hf1''⟩
    · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, hf1, Or.inl hc1⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, hf1, Or.inr (Or.inl hc2)⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inr ⟨hL2, hR1, hDown, hf1, Or.inr (Or.inr (Or.inl htie))⟩)
    · have h7' : (Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) ∧
          A025 (x ∘ pi24) < delta012 (x ∘ pi24)) → ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 := by
        rintro ⟨hCb, hAd'⟩
        have hR2' : BoxR2 (x ∘ pi24) (sym24 F) := by
          show BoxL2 ((x ∘ pi24) ∘ pi24) (sym24 (sym24 F))
          exact ⟨by rw [hsym4, hpi]; exact hL2.1, by rw [hsym7, hpi]; exact hL2.2⟩
        have hf5_le' : ⟪(sym24 (sym24 F)).N 5, V025 ((x ∘ pi24) ∘ pi24)⟫ ≤ 0 := by
          rw [hsym5, hpi]; exact hf5
        have hCb' : Yf (x ∘ pi24) 4 1 * Yf (x ∘ pi24) 5 2 <
            (Yf (x ∘ pi24) 4 0 + Yf (x ∘ pi24) 4 2 - 1) *
              (Yf (x ∘ pi24) 5 0 + Yf (x ∘ pi24) 5 1 - 1) := by
          obtain ⟨h50, h51, h52⟩ := yf_pi24_5_4'' F
          obtain ⟨h40, h41, h42⟩ := yf_pi24_5_4'' (sym24 F)
          have h40' : Yf (x ∘ pi24) 4 0 = Yf x 5 0 := by simpa [hpi] using h40.symm
          have h41' : Yf (x ∘ pi24) 4 1 = Yf x 5 2 := by simpa [hpi] using h42.symm
          have h42' : Yf (x ∘ pi24) 4 2 = Yf x 5 1 := by simpa [hpi] using h41.symm
          rw [h40', h41', h42', h50, h51, h52]
          linarith
        exact g12a_opp_kill_of_A_lt_delta (sym24 F) hO' hC' hR1.1 hR2' hCb' hf5' hf5_le' hAd'
      exact h12a x F s t hCR hFC' hFail126
        (Or.inr ⟨hL2, hR1, hDown, hf1, Or.inr (Or.inr (Or.inr ⟨hf5, hf2pos, hf4le, hf1', hf5', hf1'', h7'⟩))⟩)

/-- Assembles `CoreRest` from the `HT241` (`A327`)-narrowed leaf goals. -/
public theorem coreRest_of_tails8
    (hG10DU : ChainTailG10DU_leaf2) (hG11b : ChainTailG11b_rem4)
    (hG12a : ChainTailG12_12a_rem5) (hG12b : ChainTailG12_12b_rem3)
    (hG13 : ChainTailG13_leaf2) :
    CoreRest :=
  coreRest_of_tails7 hG10DU hG11b (chainTailG12_12a_rem4_of_rem5 hG12a) hG12b hG13

end Minimality.ChainTails8
