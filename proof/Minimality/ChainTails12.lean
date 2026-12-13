module

public import Minimality.ChainTails10

/-!
# ChainTails12 — `A338` `S5_num ≥ 0` kills `m12` & `s_26` hinge identity (`HT256`)

1. `h012_5_sub_2_eq`: exact identity `M22_012 x * (h012 x 5 - h012 x 2) = S5_num x` on
   `F : S0xFac 9 s0x_S24 x` with `M22_012 x ≠ 0`.
2. `s5_nonneg_not_m12` and `s4p_nonneg_not_m12`: `0 ≤ S5_num x` unconditionally kills the `(m12)`
   disjunct of `LC012BoxL2Fail x F` on `OB1 x`; symmetrically `0 ≤ S4'_num x` kills `(m12)` at
   `(x ∘ pi24, sym24 F)`.
3. `hingeH_s26_x6_eq_x2` and `hingeH_s26_sub_x6`: `A338 Sec. 2` exact `0-2` hinge-crossing
   identities at `s_26 = (1 + μ) / (K + μ * (1 + μ))`.
4. `LC012BoxL2Fail_noM12`, `ChainTailG11b_rem7`, and `chainTailG11b_rem6_of_rem7`.
-/

namespace Minimality.ChainTails12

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
open Minimality.ChainTails9 Minimality.ChainTails10

/-- **`[A338 Sec. 1]`:** Exact identity `M22_012 x * (h012 x 5 - h012 x 2) = S5_num x`
whenever `M22_012 x ≠ 0`. -/
public theorem h012_5_sub_2_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hM : M22_012 x ≠ 0) :
    M22_012 x * (h012 x 5 - h012 x 2) = S5_num x := by
  have h2 := (h012_026 F hM).2.1
  have h5 := h012_eq F hM 5
  rw [h2, h5, mu012_eq]
  have hM' : Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ≠ 0 := by
    rw [← M22_012_eq]; exact hM
  rw [M22_012_eq]
  dsimp only [S5_num]
  field_simp [hM']
  ring

/-- **`[A338 Sec. 1]`:** On `OB1 x` with `0 ≤ S5_num x`, the `(m12)` disjunct of
`LC012BoxL2Fail x F` is impossible. -/
public theorem s5_nonneg_not_m12 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hS5 : 0 ≤ S5_num x) :
    ¬ (⟪F.N 3, V012 x⟫ < 0 ∧ ⟪F.N 4, V012 x⟫ < 0 ∧ 0 < ⟪F.N 6, V012 x⟫ ∧
        0 < ⟪F.N 7, V012 x⟫ ∧ ⟪F.N 8, V012 x⟫ < 0 ∧
        ((h012 x 2 < h012 x 6 ∧ h012 x 3 < h012 x 6 ∧
          h012 x 3 < h012 x 5 ∧ h012 x 2 < h012 x 5) ∨
         (h012 x 6 < h012 x 2 ∧ h012 x 6 < h012 x 3 ∧
          h012 x 5 < h012 x 3 ∧ h012 x 5 < h012 x 2))) := by
  intro hm12
  obtain ⟨_hA, _hB, hM22, hmu⟩ := v012_pos_of_ob1 F hO
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM22
  have hMne : M22_012 x ≠ 0 := hMpos.ne'
  obtain ⟨_, h2, h6⟩ := h012_026 F hMne
  have hmu_nn : 0 ≤ mu012 x := by rw [mu012_eq]; exact hmu
  have h6le : h012 x 6 ≤ 0 := by rw [h6]; linarith
  have h5sub2 : 0 ≤ h012 x 5 - h012 x 2 := by
    have hmul : 0 ≤ M22_012 x * (h012 x 5 - h012 x 2) := by
      rw [h012_5_sub_2_eq F hMne]; exact hS5
    exact nonneg_of_mul_nonneg_right hmul hMpos
  rcases hm12.2.2.2.2.2 with hup | hdn
  · linarith [hup.1, h2, h6le]
  · linarith [hdn.2.2.2, h5sub2]

private theorem yf_pi24_5_4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Yf (x ∘ pi24) 5 0 = Yf x 4 0 ∧ Yf (x ∘ pi24) 5 1 = Yf x 4 2 ∧
      Yf (x ∘ pi24) 5 2 = Yf x 4 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hE' := Minimality.T24.TailCerts.frameE_det_ne_of_fac (sym24 F)
  have hu' := Minimality.Frame.frame_eq (x ∘ pi24) 1 0 2 6 hE' 5
  have hv := Minimality.Frame.frame_eq x 1 0 2 6 hE 4
  have hemb : Minimality.RimCell.emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) =
      Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x 4) := by
    have huv : (x ∘ pi24) 5 = x 4 := rfl
    have h1x : (x ∘ pi24) 1 = x 1 := rfl
    rw [huv, h1x] at hu'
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
  have hzu : z = Yf x 4 := by
    have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
    have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩

private theorem s5_pi24_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    S5_num (x ∘ pi24) = S4'_num x := by
  obtain ⟨h50, h51, h52⟩ := yf_pi24_5_4 F
  have hs21 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
  dsimp only [S5_num, S4'_num]
  rw [h50, h51, h52, show Gm (x ∘ pi24) 0 0 = Gm x 0 0 from rfl,
    show Gm (x ∘ pi24) 1 1 = Gm x 2 2 from rfl, show Gm (x ∘ pi24) 0 1 = Gm x 0 2 from rfl,
    show Gm (x ∘ pi24) 0 2 = Gm x 0 1 from rfl, show Gm (x ∘ pi24) 1 2 = Gm x 2 1 from rfl,
    hs21]

/-- **`[A338 Sec. 1]` (`pi24` mirror):** On `OB1 x` with `0 ≤ S4'_num x`, the `(m12)` disjunct
of `LC012BoxL2Fail (x ∘ pi24) (sym24 F)` is impossible. -/
public theorem s4p_nonneg_not_m12 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hS4 : 0 ≤ S4'_num x) :
    ¬ (⟪(sym24 F).N 3, V012 (x ∘ pi24)⟫ < 0 ∧ ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ < 0 ∧
        0 < ⟪(sym24 F).N 6, V012 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ ∧
        ⟪(sym24 F).N 8, V012 (x ∘ pi24)⟫ < 0 ∧
        ((h012 (x ∘ pi24) 2 < h012 (x ∘ pi24) 6 ∧ h012 (x ∘ pi24) 3 < h012 (x ∘ pi24) 6 ∧
          h012 (x ∘ pi24) 3 < h012 (x ∘ pi24) 5 ∧ h012 (x ∘ pi24) 2 < h012 (x ∘ pi24) 5) ∨
         (h012 (x ∘ pi24) 6 < h012 (x ∘ pi24) 2 ∧ h012 (x ∘ pi24) 6 < h012 (x ∘ pi24) 3 ∧
          h012 (x ∘ pi24) 5 < h012 (x ∘ pi24) 3 ∧ h012 (x ∘ pi24) 5 < h012 (x ∘ pi24) 2))) := by
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hS5' : 0 ≤ S5_num (x ∘ pi24) := by rw [s5_pi24_eq F]; exact hS4
  exact s5_nonneg_not_m12 (sym24 F) hO' hS5'

/-- `A338 Sec. 2` normalized `0-2` hinge height `H_s(u, v, w) = (1 - s * μ) * (u + v - μ * w) + s * K * w`. -/
@[expose] public noncomputable def hingeH (K mu s u v w : ℝ) : ℝ :=
  (1 - s * mu) * (u + v - mu * w) + s * K * w

/-- **`[A338 Sec. 2]`:** At `s_26 = (1 + μ) / (K + μ * (1 + μ))`, `H_{s_26}(x6) = H_{s_26}(x2)`. -/
public theorem hingeH_s26_x6_eq_x2 {K mu : ℝ} (hd : K + mu * (1 + mu) ≠ 0) :
    let s26 := (1 + mu) / (K + mu * (1 + mu))
    hingeH K mu s26 0 0 1 = hingeH K mu s26 0 1 0 := by
  dsimp only [hingeH]
  field_simp [hd]
  ring

/-- **`[A338 Sec. 2]`:** At `s_26 = (1 + μ) / (K + μ * (1 + μ))`,
`H_{s_26}(u, v, w) - H_{s_26}(x6) = (K / (K + μ * (1 + μ))) * (u + v + w - 1)`. -/
public theorem hingeH_s26_sub_x6 {K mu u v w : ℝ} (hd : K + mu * (1 + mu) ≠ 0) :
    let s26 := (1 + mu) / (K + mu * (1 + mu))
    hingeH K mu s26 u v w - hingeH K mu s26 0 0 1 =
      (K / (K + mu * (1 + mu))) * (u + v + w - 1) := by
  dsimp only [hingeH]
  field_simp [hd]
  ring

/-- The 2 remaining `LC012Fail` disjuncts compatible with `BoxL2 x F` after eliminating `(m12)`:
`(m13) 0-2-6-3-4` and `(m28) 0-2-6-4-3-5`. -/
@[expose] public def LC012BoxL2Fail_noM12 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  let h := h012 x
  let V := V012 x
  -- (m13) 0-2-6-3-4: (2, 6, 3, 4)
  (0 < ⟪F.N 3, V⟫ ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫ ∧ ⟪F.N 8, V⟫ < 0 ∧
    ((h 2 < h 6 ∧ h 3 < h 6 ∧ h 3 < h 4 ∧ h 2 < h 4) ∨ (h 6 < h 2 ∧ h 6 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 2))) ∨
  -- (m28) 0-2-6-4-3-5: reverse of (2, 5, 3, 4, 6)
  (⟪F.N 3, V⟫ < 0 ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫ ∧ 0 < ⟪F.N 8, V⟫ ∧
    (((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 4 ∧ h 2 < h 4) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 2)) ∨
     ((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 2)) ∨
     ((h 2 < h 5 ∧ h 4 < h 5 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2)) ∨
     ((h 2 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 3 < h 2 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2)) ∨
     ((h 5 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 5 < h 6) ∨ (h 3 < h 5 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 5))))

/-- Narrowed `ChainTailG11b_rem7`: removes `(m12)` from `LC012BoxL2Fail x F` whenever
`0 < S5_num x` and from `LC012BoxL2Fail (x ∘ pi24) (sym24 F)` whenever `0 < S4'_num x`. -/
@[expose] public def ChainTailG11b_rem7 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    BoxL2 x F → BoxR2 x F →
    (LC012Tie x F ∨ LC012BoxL2Fail x F) →
    (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail (x ∘ pi24) (sym24 F)) →
    (LC126Fail x F ∨ LC126Tie x F) →
    (⟪F.N 7, V025 x⟫ < 0 ∨ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0) →
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) →
    (0 < ⟪F.N 5, V025 x⟫ ∨ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫) →
    ((0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
      (LC025Tie x F ∨ (0 < ⟪F.N 4, V025 x⟫ ∧ ⟪F.N 6, V025 x⟫ < 0 ∧ LC025Down7Fail x F)) ∧
      ((c1_025 x < 0 ∧ 0 < S5_num x ∧ (LC012Tie x F ∨ LC012BoxL2Fail_noM12 x F)) ∨
       (c2_025 x < 0 ∧ 0 < S4'_num x ∧
         (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail_noM12 (x ∘ pi24) (sym24 F))) ∨
       LC025Tie x F)) ∨
     (0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      (LC025Tie (x ∘ pi24) (sym24 F) ∨
        (0 < ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ ∧ ⟪(sym24 F).N 6, V025 (x ∘ pi24)⟫ < 0 ∧
         LC025Down7Fail (x ∘ pi24) (sym24 F))) ∧
      ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x ∧
         (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail_noM12 (x ∘ pi24) (sym24 F))) ∨
       (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x ∧ (LC012Tie x F ∨ LC012BoxL2Fail_noM12 x F)) ∨
       LC025Tie (x ∘ pi24) (sym24 F)))) →
    False

private theorem noM12_of_s5 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hO : OB1 x) (hS5 : 0 < S5_num x)
    (h012 : LC012Tie x F ∨ LC012BoxL2Fail x F) :
    LC012Tie x F ∨ LC012BoxL2Fail_noM12 x F := by
  rcases h012 with hTie | hFail
  · exact Or.inl hTie
  · rcases hFail with hm12 | hm13 | hm28
    · exact False.elim (s5_nonneg_not_m12 F hO hS5.le hm12)
    · exact Or.inr (Or.inl hm13)
    · exact Or.inr (Or.inr hm28)

private theorem noM12_of_s4p {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hO : OB1 x) (hS4 : 0 < S4'_num x)
    (h012' : LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail (x ∘ pi24) (sym24 F)) :
    LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail_noM12 (x ∘ pi24) (sym24 F) := by
  rcases h012' with hTie' | hFail'
  · exact Or.inl hTie'
  · rcases hFail' with hm12' | hm13' | hm28'
    · exact False.elim (s4p_nonneg_not_m12 F hO hS4.le hm12')
    · exact Or.inr (Or.inl hm13')
    · exact Or.inr (Or.inr hm28')

public theorem chainTailG11b_rem6_of_rem7 (h11b : ChainTailG11b_rem7) :
    ChainTailG11b_rem6 := by
  intro x F s t hCR hFC' hL2 hR2 h012 h012' h126 hDown hCb h5pos hdisj
  rcases hdisj with ⟨hf1, hf5, hf7, hRim, hRest⟩ | ⟨hf1', hf5', hf7', hRim', hRest'⟩
  · refine h11b x F s t hCR hFC' hL2 hR2 h012 h012' h126 hDown hCb h5pos
      (Or.inl ⟨hf1, hf5, hf7, hRim, ?_⟩)
    rcases hRest with ⟨hc1, hs5⟩ | ⟨hc2, hs4⟩ | hTie
    · exact Or.inl ⟨hc1, hs5, noM12_of_s5 hCR.1 hs5 h012⟩
    · exact Or.inr (Or.inl ⟨hc2, hs4, noM12_of_s4p hCR.1 hs4 h012'⟩)
    · exact Or.inr (Or.inr hTie)
  · refine h11b x F s t hCR hFC' hL2 hR2 h012 h012' h126 hDown hCb h5pos
      (Or.inr ⟨hf1', hf5', hf7', hRim', ?_⟩)
    rcases hRest' with ⟨hc1', hs4⟩ | ⟨hc2', hs5⟩ | hTie'
    · exact Or.inl ⟨hc1', hs4, noM12_of_s4p hCR.1 hs4 h012'⟩
    · exact Or.inr (Or.inl ⟨hc2', hs5, noM12_of_s5 hCR.1 hs5 h012⟩)
    · exact Or.inr (Or.inr hTie')

end Minimality.ChainTails12
