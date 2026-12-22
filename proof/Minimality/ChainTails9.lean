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
    let w1 := w1G g00 g22 u01 u02 u12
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
