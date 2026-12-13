module

public import Minimality.ChainTails8

/-!
# ChainTails9 — `A328` & `A329`: `G0a` (`LC012Fail ∨ LC012Tie`) inside `G11b / G12a / G12b`, `[ID-V5]`, and `H_4(x5) < H_4(x2)` (`HT243`)

1. `g0a_of_coreRest`: derives `LC012Fail x F ∨ LC012Tie x F` (and `pi24` mirror) from
   `CoreRestDomain x F s t` and `¬ FacetCellF (sym24 F)` via `lc012_or_fail_core`.
2. `g0a_boxL1_facings`: on `BoxL1 x F`, `LC012Fail x F ∨ LC012Tie x F` forces
   `LC012Tie x F ∨ (0 < ⟪F.N 3, V012 x⟫ ∧ 0 < ⟪F.N 8, V012 x⟫)`.
3. `id_v5` / `id_v4`: `A328` universal 1-line ring identity `-⟪n, V025 x⟫ = O5 * ⟪n, V012 x⟫ +
   f * (⟪n, x 0 - x 1⟫ - ⟪n, x 2 - x 1⟫) * delta + f * D01 * ⟪n, x 6 - x 1⟫` (and `pi24` mirror).
4. `a329_h4_x5_x2_id`: `A329` exact ring identity for `H_4(x5) < H_4(x2)` on `0-6-2-5`:
   `M11 * ⟪x 2 - x 5, V025 (x ∘ pi24)⟫ = (Yf x 5 1 - 1) * b * D02 * detG + S4'_num x * (w1 + H'5_num)`.
5. `ChainTailG11b_rem5`, `ChainTailG12_12a_rem6`, `ChainTailG12_12b_rem4`, and `coreRest_of_tails9`.
-/

namespace Minimality.ChainTails9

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
open Minimality.ChainTails6 Minimality.ChainTails7 Minimality.ChainTails8

private theorem yf_p41''' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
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

private theorem yf_p52''' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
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

private theorem yf_pi24_5_4''' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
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

/-- Derives `(LC012Fail x F ∨ LC012Tie x F)` and its `pi24` mirror from `CoreRestDomain`
and `¬ FacetCellF (sym24 F)`. -/
public theorem g0a_of_coreRest {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hFC' : ¬ FacetCellF (sym24 F)) :
    (LC012Fail x F ∨ LC012Tie x F) ∧
    (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) := by
  have hO := hCR.1
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have h012 : LC012Fail x F ∨ LC012Tie x F := by
    rcases lc012_or_fail_core hO hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
        hCR.2.1.1.2.1 with hL | hLex | hFail | hTie
    · exact False.elim (hCR.2.2.1 hL)
    · exact False.elim (hCR.2.1.1.2.2.2.1 hLex)
    · exact Or.inl hFail
    · exact Or.inr hTie
  have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
      t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    change x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
    rw [hCR.2.2.2.2.2.2.1]; abel
  have h012' : LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F) := by
    rcases lc012_or_fail_core hO' hCR.2.2.2.2.2.1 hCR.2.2.2.2.1 hx3' hFC' with hL | hLex | hFail | hTie
    · exact False.elim (hCR.2.2.1 (lcTriAny_sym F hL))
    · exact False.elim (hCR.2.1.1.2.2.2.1 (lexAny_sym F hLex))
    · exact Or.inl hFail
    · exact Or.inr hTie
  exact ⟨h012, h012'⟩

/-- **`[A329 Sec. 1]`:** On `BoxL1 x F`, `LC012Fail x F ∨ LC012Tie x F` forces
`LC012Tie x F ∨ (0 < ⟪F.N 3, V012 x⟫ ∧ 0 < ⟪F.N 8, V012 x⟫)` (0345 UP and 346 UP at `V012`). -/
public theorem g0a_boxL1_facings {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hL1 : BoxL1 x F) (h012 : LC012Fail x F ∨ LC012Tie x F) :
    LC012Tie x F ∨ (0 < ⟪F.N 3, V012 x⟫ ∧ 0 < ⟪F.N 8, V012 x⟫) := by
  rcases h012 with hFail | hTie
  · rw [lc012Fail_iff x F] at hFail
    rcases hFail with h | h | h | h | h | h | h | h
    · exact False.elim (not_lt.mpr hL1.1 h.2.1)
    · exact False.elim (not_lt.mpr hL1.2 h.2.2.2.1)
    · exact False.elim (not_lt.mpr hL1.2 h.2.2.2.1)
    · exact False.elim (not_lt.mpr hL1.1 h.2.1)
    · exact Or.inr ⟨h.1, h.2.2.2.2.1⟩
    · exact Or.inr ⟨h.1, h.2.2.2.2.1⟩
    · exact False.elim (not_lt.mpr hL1.1 h.2.1)
    · exact False.elim (not_lt.mpr hL1.2 h.2.2.2.1)
  · exact Or.inl hTie

/-- **`[A328 ID-V5]`:** Universal 1-line ring identity at `V025 x` for any `n : ℝ³`. -/
public theorem id_v5 {x : Fin 7 → ℝ³} (n : ℝ³) (hf : Yf x 5 2 ≠ 0) :
    -⟪n, V025 x⟫ =
      (Yf x 5 0 + Yf x 5 1 - 1) * ⟪n, V012 x⟫ +
      Yf x 5 2 * (⟪n, x 0 - x 1⟫ - ⟪n, x 2 - x 1⟫) * delta012 x +
      Yf x 5 2 * (A025 x + B025 x) * ⟪n, x 6 - x 1⟫ := by
  have ho5 : Yf x 5 2 * o5_of x = Yf x 5 0 + Yf x 5 1 - 1 := by
    rw [o5_of]; field_simp [hf]
  have hV012 : ⟪n, V012 x⟫ = A025 x * ⟪n, x 0 - x 1⟫ + B025 x * ⟪n, x 2 - x 1⟫ := by
    rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rfl
  have hV025 : ⟪n, V025 x⟫ =
      -(Yf x 5 2 * (A025 x * o5_of x + delta012 x)) * ⟪n, x 0 - x 1⟫ -
      (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) * ⟪n, x 2 - x 1⟫ -
      (Yf x 5 2 * (A025 x + B025 x)) * ⟪n, x 6 - x 1⟫ := by
    rw [V025, Minimality.TailR0Cells.emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hV025, hV012]
  linear_combination (A025 x * ⟪n, x 0 - x 1⟫ + B025 x * ⟪n, x 2 - x 1⟫) * ho5

/-- **`[A328 ID-V4]`:** `pi24` mirror of `id_v5` at `V025 (x ∘ pi24)`. -/
public theorem id_v4 {x : Fin 7 → ℝ³} (n : ℝ³) (hf' : Yf (x ∘ pi24) 5 2 ≠ 0) :
    -⟪n, V025 (x ∘ pi24)⟫ =
      (Yf (x ∘ pi24) 5 0 + Yf (x ∘ pi24) 5 1 - 1) * ⟪n, V012 (x ∘ pi24)⟫ +
      Yf (x ∘ pi24) 5 2 * (⟪n, x 0 - x 1⟫ - ⟪n, x 6 - x 1⟫) * delta012 (x ∘ pi24) +
      Yf (x ∘ pi24) 5 2 * (A025 (x ∘ pi24) + B025 (x ∘ pi24)) * ⟪n, x 2 - x 1⟫ := by
  have h := id_v5 (x := x ∘ pi24) n hf'
  have h01 : (x ∘ pi24) 0 - (x ∘ pi24) 1 = x 0 - x 1 := rfl
  have h21 : (x ∘ pi24) 2 - (x ∘ pi24) 1 = x 6 - x 1 := rfl
  have h61 : (x ∘ pi24) 6 - (x ∘ pi24) 1 = x 2 - x 1 := rfl
  rw [h01, h21, h61] at h
  exact h

private theorem a329_h4_x5_x2_alg
    (g00 g11 g22 u01 u02 u12 a b c d e f : ℝ) (hb : b ≠ 0) :
    let Ap := g22 + u02
    let Bp := g00 + u02
    let D02 := Ap + Bp
    let M11 := g00 * g22 - u02 ^ 2
    let deltap := u01 - u12
    let O4 := a + c - 1
    let o4 := O4 / b
    let detG := detG3 g00 g11 g22 u01 u02 u12
    let w1 := w1G g00 g11 g22 u01 u02 u12
    let S4p := M11 * O4 - b * (Ap * u01 + Bp * u12)
    let Hp5 := M11 * (d + f - 1) - e * (Ap * u01 + Bp * u12)
    let v25_0 := -d
    let v25_1 := 1 - e
    let v25_2 := -f
    let v4_0 := -(b * (Ap * o4 + deltap))
    let v4_1 := -(b * (Ap + Bp))
    let v4_2 := -(b * (Bp * o4 - deltap))
    let gdot :=
      v25_0 * (g00 * v4_0 - u01 * v4_1 - u02 * v4_2) +
      v25_1 * (-u01 * v4_0 + g11 * v4_1 - u12 * v4_2) +
      v25_2 * (-u02 * v4_0 - u12 * v4_1 + g22 * v4_2)
    M11 * gdot = (e - 1) * b * D02 * detG + S4p * (w1 + Hp5) := by
  dsimp only [detG3, w1G]
  field_simp [hb]; ring

/-- **`[A329 Sec. 2]`:** Exact 1-line ring identity for `H_4(x5) < H_4(x2)` on `0-6-2-5`:
`M11 * ⟪x 2 - x 5, V025 (x ∘ pi24)⟫ = (Yf x 5 1 - 1) * b * D02 * detG + S4'_num x * (w1 + H'5_num)`. -/
public theorem a329_h4_x5_x2_id {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) :
    let g00 := Gm x 0 0
    let g11 := Gm x 1 1
    let g22 := Gm x 2 2
    let u01 := -Gm x 0 1
    let u02 := -Gm x 0 2
    let u12 := -Gm x 1 2
    let M11 := g00 * g22 - u02 ^ 2
    let D02 := (g22 + u02) + (g00 + u02)
    let w1 := w1G g00 g11 g22 u01 u02 u12
    let Hp5 := M11 * (Yf x 5 0 + Yf x 5 2 - 1) - Yf x 5 1 * ((g22 + u02) * u01 + (g00 + u02) * u12)
    M11 * ⟪x 2 - x 5, V025 (x ∘ pi24)⟫ =
      (Yf x 5 1 - 1) * Yf x 4 1 * D02 * detG3 g00 g11 g22 u01 u02 u12 +
      S4'_num x * (w1 + Hp5) := by
  have hb := yf_p41''' F hC
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have h5 := Minimality.Frame.frame_eq x 1 0 2 6 hE 5
  have hx5 : x 5 - x 1 =
      Yf x 5 0 • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
    rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h5
  have hx25 : x 2 - x 5 =
      (-Yf x 5 0) • (x 0 - x 1) + (1 - Yf x 5 1) • (x 2 - x 1) + (-Yf x 5 2) • (x 6 - x 1) := by
    rw [show x 2 - x 5 = (x 2 - x 1) - (x 5 - x 1) by abel, hx5]
    module
  have hV4 : V025 (x ∘ pi24) =
      (-(Yf (x ∘ pi24) 5 2 * (A025 (x ∘ pi24) * o5_of (x ∘ pi24) + delta012 (x ∘ pi24)))) • (x 0 - x 1) +
      (-(Yf (x ∘ pi24) 5 2 * (A025 (x ∘ pi24) + B025 (x ∘ pi24)))) • (x 2 - x 1) +
      (-(Yf (x ∘ pi24) 5 2 * (B025 (x ∘ pi24) * o5_of (x ∘ pi24) - delta012 (x ∘ pi24)))) • (x 6 - x 1) := by
    rw [V025, Minimality.TailR0Cells.emb_frameE_eq]
    have h01 : (x ∘ pi24) 0 - (x ∘ pi24) 1 = x 0 - x 1 := rfl
    have h21 : (x ∘ pi24) 2 - (x ∘ pi24) 1 = x 6 - x 1 := rfl
    have h61 : (x ∘ pi24) 6 - (x ∘ pi24) 1 = x 2 - x 1 := rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h01, h21, h61]
    abel
  obtain ⟨h50, h51, h52⟩ := yf_pi24_5_4''' F
  have hs10 : Gm x 1 0 = Gm x 0 1 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 1) 0).symm
  have hs20 : Gm x 2 0 = Gm x 0 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 0).symm
  have hs21 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
  have hinner : ⟪x 2 - x 5, V025 (x ∘ pi24)⟫ =
      (-Yf x 5 0) * (Gm x 0 0 * (-(Yf x 4 1 * ((Gm x 2 2 + -Gm x 0 2) * ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) + (-Gm x 0 1 - -Gm x 1 2)))) -
        (-Gm x 0 1) * (-(Yf x 4 1 * ((Gm x 2 2 + -Gm x 0 2) + (Gm x 0 0 + -Gm x 0 2)))) -
        (-Gm x 0 2) * (-(Yf x 4 1 * ((Gm x 0 0 + -Gm x 0 2) * ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) - (-Gm x 0 1 - -Gm x 1 2))))) +
      (1 - Yf x 5 1) * (-(-Gm x 0 1) * (-(Yf x 4 1 * ((Gm x 2 2 + -Gm x 0 2) * ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) + (-Gm x 0 1 - -Gm x 1 2)))) +
        Gm x 1 1 * (-(Yf x 4 1 * ((Gm x 2 2 + -Gm x 0 2) + (Gm x 0 0 + -Gm x 0 2)))) -
        (-Gm x 1 2) * (-(Yf x 4 1 * ((Gm x 0 0 + -Gm x 0 2) * ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) - (-Gm x 0 1 - -Gm x 1 2))))) +
      (-Yf x 5 2) * (-(-Gm x 0 2) * (-(Yf x 4 1 * ((Gm x 2 2 + -Gm x 0 2) * ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) + (-Gm x 0 1 - -Gm x 1 2)))) -
        (-Gm x 1 2) * (-(Yf x 4 1 * ((Gm x 2 2 + -Gm x 0 2) + (Gm x 0 0 + -Gm x 0 2)))) +
        Gm x 2 2 * (-(Yf x 4 1 * ((Gm x 0 0 + -Gm x 0 2) * ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) - (-Gm x 0 1 - -Gm x 1 2))))) := by
    rw [hx25, hV4]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    have hg00 : ⟪x 0 - x 1, x 0 - x 1⟫ = Gm x 0 0 := rfl
    have hg01 : ⟪x 0 - x 1, x 2 - x 1⟫ = Gm x 0 1 := rfl
    have hg02 : ⟪x 0 - x 1, x 6 - x 1⟫ = Gm x 0 2 := rfl
    have hg10 : ⟪x 2 - x 1, x 0 - x 1⟫ = Gm x 0 1 := by
      simpa [Gm, frameGram] using hs10
    have hg11 : ⟪x 2 - x 1, x 2 - x 1⟫ = Gm x 1 1 := rfl
    have hg12 : ⟪x 2 - x 1, x 6 - x 1⟫ = Gm x 1 2 := rfl
    have hg20 : ⟪x 6 - x 1, x 0 - x 1⟫ = Gm x 0 2 := by
      simpa [Gm, frameGram] using hs20
    have hg21 : ⟪x 6 - x 1, x 2 - x 1⟫ = Gm x 1 2 := by
      simpa [Gm, frameGram] using hs21
    have hg22 : ⟪x 6 - x 1, x 6 - x 1⟫ = Gm x 2 2 := rfl
    rw [hg00, hg01, hg02, hg10, hg11, hg12, hg20, hg21, hg22]
    dsimp only [A025, B025, o5_of, delta012]
    rw [h50, h51, h52]
    have hg11' : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := rfl
    have hg00' : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := rfl
    have hg01' : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := rfl
    have hg02' : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := rfl
    have hg12' : Gm (x ∘ pi24) 1 2 = Gm x 1 2 := by
      have h12 : Gm (x ∘ pi24) 1 2 = Gm x 2 1 := rfl
      rw [h12]; exact hs21
    rw [hg11', hg00', hg01', hg02', hg12']
    ring
  rw [hinner]
  exact a329_h4_x5_x2_alg (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2)
    (Yf x 4 0) (Yf x 4 1) (Yf x 4 2) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) hb.ne'

/-- Narrowed `ChainTailG11b_rem4`: adds `(LC012Fail x F ∨ LC012Tie x F)` and its `pi24` mirror
via `g0a_of_coreRest`. -/
@[expose] public def ChainTailG11b_rem5 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    BoxL2 x F → BoxR2 x F →
    (LC012Fail x F ∨ LC012Tie x F) →
    (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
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

public theorem chainTailG11b_rem4_of_rem5 (h11b : ChainTailG11b_rem5) :
    ChainTailG11b_rem4 := by
  intro x F s t hCR hFC' hL2 hR2 h126 hDown hCb h5pos hdisj
  obtain ⟨h012, h012'⟩ := g0a_of_coreRest hCR hFC'
  exact h11b x F s t hCR hFC' hL2 hR2 h012 h012' h126 hDown hCb h5pos hdisj

/-- Narrowed `ChainTailG12_12a_rem5`: adds `(LC012Fail x F ∨ LC012Tie x F)` and its `pi24` mirror,
plus `0345` UP and `346` UP at `V012` (resp. `V016`) on the `BoxL1` (resp. `BoxR1`) branch via `g0a_boxL1_facings`. -/
@[expose] public def ChainTailG12_12a_rem6 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    (LC012Fail x F ∨ LC012Tie x F) →
    (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((BoxL1 x F ∧ BoxR2 x F ∧
      (LC012Tie x F ∨ (0 < ⟪F.N 3, V012 x⟫ ∧ 0 < ⟪F.N 8, V012 x⟫)) ∧
      ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧
      ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x) ∨
       (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x) ∨
       LC025Tie (x ∘ pi24) (sym24 F) ∨
       (⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ≤ 0 ∧ 0 < ⟪F.N 4, V126 x⟫ ∧
        ⟪F.N 2, V126 x⟫ ≤ 0 ∧ 0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧
        0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧
        ((Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) ∧
          A025 x < delta012 x) → ⟪F.N 7, V025 x⟫ < 0)))) ∨
     (BoxL2 x F ∧ BoxR1 x F ∧
      (LC012Tie (x ∘ pi24) (sym24 F) ∨
        (0 < ⟪(sym24 F).N 3, V012 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 8, V012 (x ∘ pi24)⟫)) ∧
      ⟪F.N 7, V025 x⟫ < 0 ∧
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

public theorem chainTailG12_12a_rem5_of_rem6 (h12a : ChainTailG12_12a_rem6) :
    ChainTailG12_12a_rem5 := by
  intro x F s t hCR hFC' h126 hdisj
  obtain ⟨h012, h012'⟩ := g0a_of_coreRest hCR hFC'
  rcases hdisj with ⟨hL1, hR2, hRest⟩ | ⟨hL2, hR1, hRest⟩
  · exact h12a x F s t hCR hFC' h012 h012' h126 (Or.inl ⟨hL1, hR2, g0a_boxL1_facings hL1 h012, hRest⟩)
  · exact h12a x F s t hCR hFC' h012 h012' h126 (Or.inr ⟨hL2, hR1, g0a_boxL1_facings hR1 h012', hRest⟩)

/-- Narrowed `ChainTailG12_12b_rem3`: adds `(LC012Fail x F ∨ LC012Tie x F)` and its `pi24` mirror,
plus `0345` UP and `346` UP at `V012` (resp. `V016`) on the `BoxL1` (resp. `BoxR1`) branch via `g0a_boxL1_facings`. -/
@[expose] public def ChainTailG12_12b_rem4 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    (LC012Fail x F ∨ LC012Tie x F) →
    (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((BoxL1 x F ∧ BoxR2 x F ∧
      (LC012Tie x F ∨ (0 < ⟪F.N 3, V012 x⟫ ∧ 0 < ⟪F.N 8, V012 x⟫)) ∧
      0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧
      0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      ((0 ≤ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ ∧ A025 (x ∘ pi24) < delta012 (x ∘ pi24)) ∨
       (⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
        ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x) ∨
         (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x) ∨
         LC025Tie (x ∘ pi24) (sym24 F))))) ∨
     (BoxL2 x F ∧ BoxR1 x F ∧
      (LC012Tie (x ∘ pi24) (sym24 F) ∨
        (0 < ⟪(sym24 F).N 3, V012 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 8, V012 (x ∘ pi24)⟫)) ∧
      0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧
      ((0 ≤ ⟪F.N 7, V025 x⟫ ∧ A025 x < delta012 x) ∨
       (⟪F.N 7, V025 x⟫ < 0 ∧
        ((c1_025 x < 0 ∧ 0 < S5_num x) ∨
         (c2_025 x < 0 ∧ 0 < S4'_num x) ∨
         LC025Tie x F))))) → False

public theorem chainTailG12_12b_rem3_of_rem4 (h12b : ChainTailG12_12b_rem4) :
    ChainTailG12_12b_rem3 := by
  intro x F s t hCR hFC' h126 hdisj
  obtain ⟨h012, h012'⟩ := g0a_of_coreRest hCR hFC'
  rcases hdisj with ⟨hL1, hR2, hRest'⟩ | ⟨hL2, hR1, hRest⟩
  · exact h12b x F s t hCR hFC' h012 h012' h126 (Or.inl ⟨hL1, hR2, g0a_boxL1_facings hL1 h012, hRest'⟩)
  · exact h12b x F s t hCR hFC' h012 h012' h126 (Or.inr ⟨hL2, hR1, g0a_boxL1_facings hR1 h012', hRest⟩)

/-- Assembles `CoreRest` from the `HT243` (`A328` / `A329`)-narrowed leaf goals. -/
public theorem coreRest_of_tails9
    (hG10DU : ChainTailG10DU_leaf2) (hG11b : ChainTailG11b_rem5)
    (hG12a : ChainTailG12_12a_rem6) (hG12b : ChainTailG12_12b_rem4)
    (hG13 : ChainTailG13_leaf2) :
    CoreRest :=
  coreRest_of_tails8 hG10DU
    (chainTailG11b_rem4_of_rem5 hG11b)
    (chainTailG12_12a_rem5_of_rem6 hG12a)
    (chainTailG12_12b_rem3_of_rem4 hG12b)
    hG13

end Minimality.ChainTails9
