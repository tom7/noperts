module

public import Minimality.ChainTails4

/-!
# ChainTails5 — Algebraic narrowing of `ChainTailG12_12a_rem'` (`HT238`)

Proves:
1. `c2_025_eq_c1_pi24`: `c2_025 x = c1_025 (x ∘ pi24)`.
2. `c1_neg_forces_s5_pos` / `c2_neg_forces_s4p_pos`: from `g13_dual`, `c1_025 x < 0 → 0 < S5_num x`
   and `c2_025 x < 0 → 0 < S4'_num x`.
3. `ChainTailG12_12a_rem2`: strictly narrows `ChainTailG12_12a_rem'` by dropping the redundant
   `⟪N4, V025⟫ = 0` disjunct (subsumed by `LC025Tie`), adding `0 < S5_num` / `0 < S4'_num` on the
   `c1 < 0` / `c2 < 0` branches, and adding `⟪F.N 2, V126 x⟫ ≤ 0 ∧ 0 < ⟪F.N 1, V025 x⟫ ∧
   0 < ⟪F.N 5, V025 x⟫ ∧ 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫` (from `lc126_uu_empty`, `G9a`, `G12a`)
   on the `⟪N5, V025⟫ ≤ 0` branch.
4. `coreRest_of_tails'''''`: assembles `CoreRest` from `ChainTailG10DU_leaf`, `ChainTailG11b_rem2'`,
   `ChainTailG12_12a_rem2`, `ChainTailG12_12b_rem'`, and `ChainTailG13_leaf`.
-/

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Sym Minimality.T24.Kenobi Minimality.T24.Z0
open Minimality.T24.ChamberAssembly
open Minimality.Frame Minimality.CoverOB1 Minimality.TailK2Close
open Minimality.FootView012 Minimality.FootView012b
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
open Minimality.MuReciprocal
open Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
open Minimality.ChainTails3 Minimality.ChainTails4

namespace Minimality.ChainTails5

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

private theorem yf_pi24_5_4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Yf (x ∘ pi24) 5 0 = Yf x 4 0 ∧ Yf (x ∘ pi24) 5 1 = Yf x 4 2 ∧
    Yf (x ∘ pi24) 5 2 = Yf x 4 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hE' := Minimality.T24.TailCerts.frameE_det_ne_of_fac (sym24 F)
  have hu' := Minimality.Frame.frame_eq (x ∘ pi24) 1 0 2 6 hE' 5
  have hv := Minimality.Frame.frame_eq x 1 0 2 6 hE 4
  have hemb : Minimality.RimCell.emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) =
      Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x 4) := by
    have h1x : (x ∘ pi24) 1 = x 1 := rfl
    have h5x : (x ∘ pi24) 5 = x 4 := rfl
    rw [h5x, h1x] at hu'; exact add_left_cancel (hu'.symm.trans hv)
  have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) =
      Matrix.mulVec (frameE x 1 0 2 6) (Yf x 4) := congrArg WithLp.ofLp hemb
  let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) 5 0, Yf (x ∘ pi24) 5 2, Yf (x ∘ pi24) 5 1]
  have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
      Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 5) := by
    ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
      Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
  have hzu : z = Yf x 4 := by
    have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩

private theorem c_alg (g00 g11 g22 u01 u02 u12 o : ℝ) :
    w0G g00 g22 g11 u02 u01 u12 + w1G g00 g22 g11 u02 u01 u12 - o * w2G g00 g22 g11 u02 u01 u12 =
    w0G g00 g11 g22 u01 u02 u12 + w2G g00 g11 g22 u01 u02 u12 - o * w1G g00 g11 g22 u01 u02 u12 := by
  dsimp only [w0G, w1G, w2G]; ring

/-- `c2_025 x = c1_025 (x ∘ pi24)` (`pi24` swaps `H_4(x2)` and `H_5(x6)`). -/
public theorem c2_025_eq_c1_pi24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    c2_025 x = c1_025 (x ∘ pi24) := by
  obtain ⟨h50, h51, h52⟩ := yf_pi24_5_4 F
  have hg00 : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := rfl
  have hg11 : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := rfl
  have hg22 : Gm (x ∘ pi24) 2 2 = Gm x 1 1 := rfl
  have hg01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := rfl
  have hg02 : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := rfl
  have hg12 : Gm (x ∘ pi24) 1 2 = Gm x 2 1 := rfl
  have hs21 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
  dsimp only [c2_025, c1_025]
  rw [o5_of, h50, h51, h52, hg00, hg11, hg22, hg01, hg02, hg12, hs21]
  exact (c_alg (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2)
    ((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1)).symm

/-- From `g13_dual`: `c1_025 x < 0` forces `0 < S5_num x` (`mu < o5`). -/
public theorem c1_neg_forces_s5_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x) (hc1 : c1_025 x < 0) :
    0 < S5_num x := by
  by_contra hle; push Not at hle
  linarith [(g13_dual F hO hC hle).2.2]

/-- From `g13_dual` at `pi24`: `c2_025 x < 0` forces `0 < S4'_num x` (`mu' < o4`). -/
public theorem c2_neg_forces_s4p_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x) (hc2 : c2_025 x < 0) :
    0 < S4'_num x := by
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
  rw [c2_025_eq_c1_pi24 F] at hc2
  have hs5' := c1_neg_forces_s5_pos (sym24 F) hO' hC' hc2
  -- S5_num (x ∘ pi24) = S4'_num x
  obtain ⟨h50, h51, h52⟩ := yf_pi24_5_4 F
  have hg00 : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := rfl
  have hg11 : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := rfl
  have hg01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := rfl
  have hg02 : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := rfl
  have hg12 : Gm (x ∘ pi24) 1 2 = Gm x 2 1 := rfl
  have hs21 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
  dsimp only [S5_num] at hs5'
  rw [h50, h51, h52, hg00, hg11, hg01, hg02, hg12, hs21] at hs5'
  exact hs5'

/-- Strictly narrowed `ChainTailG12_12a_rem2`:
1. Drops the redundant `⟪N4, V025⟫ = 0` disjunct (subsumed by `LC025Tie`).
2. Adds `0 < S5_num` / `0 < S4'_num` on `c1_025 < 0` / `c2_025 < 0` (via `g13_dual`).
3. Adds `⟪F.N 2, V126 x⟫ ≤ 0 ∧ 0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧ 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫`
   (resp. `pi24` mirror) on the `⟪N5, V025⟫ ≤ 0` branch (via `lc126_uu_empty`, `G9a`, `G12a`). -/
@[expose] public def ChainTailG12_12a_rem2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((BoxL1 x F ∧ BoxR2 x F ∧ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x) ∨
       (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x) ∨
       ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ = 0 ∨
       LC025Tie (x ∘ pi24) (sym24 F) ∨
       (⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ≤ 0 ∧ 0 < ⟪F.N 4, V126 x⟫ ∧
        ⟪F.N 2, V126 x⟫ ≤ 0 ∧ 0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧
        0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫))) ∨
     (BoxL2 x F ∧ BoxR1 x F ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
      ((c1_025 x < 0 ∧ 0 < S5_num x) ∨
       (c2_025 x < 0 ∧ 0 < S4'_num x) ∨
       ⟪F.N 4, V012 x⟫ = 0 ∨
       LC025Tie x F ∨
       (⟪F.N 5, V025 x⟫ ≤ 0 ∧ 0 < ⟪F.N 2, V126 x⟫ ∧
        ⟪F.N 4, V126 x⟫ ≤ 0 ∧ 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧
        0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪F.N 1, V025 x⟫)))) → False

public theorem chainTailG12_12a_rem'_of_rem2 (h12a : ChainTailG12_12a_rem2) :
    ChainTailG12_12a_rem' := by
  intro x F s t hCR hFC' hFail126 hdisj
  have hO := hCR.1
  have hC := cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : Minimality.T24.CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).mpr hC
  have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
  have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
  rcases hdisj with ⟨hL1, hR2, hDown, hRest⟩ | ⟨hL2, hR1, hDown, hRest⟩
  · rcases hRest with hc1 | hc2 | hn4 | hn4v | htie | ⟨hf5le, hf4pos⟩
    · have hs4p : 0 < S4'_num x := by
        have hs5' := c1_neg_forces_s5_pos (sym24 F) hO' hC' hc1
        obtain ⟨h50, h51, h52⟩ := yf_pi24_5_4 F
        have hs21 : Gm x 2 1 = Gm x 1 2 := by
          simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
        dsimp only [S5_num] at hs5'
        rw [h50, h51, h52, show Gm (x ∘ pi24) 0 0 = Gm x 0 0 from rfl,
          show Gm (x ∘ pi24) 1 1 = Gm x 2 2 from rfl, show Gm (x ∘ pi24) 0 1 = Gm x 0 2 from rfl,
          show Gm (x ∘ pi24) 0 2 = Gm x 0 1 from rfl, show Gm (x ∘ pi24) 1 2 = Gm x 2 1 from rfl,
          hs21] at hs5'
        exact hs5'
      exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inl ⟨hc1, hs4p⟩⟩)
    · have hs5 : 0 < S5_num x := by
        have hs4p' := c2_neg_forces_s4p_pos (sym24 F) hO' hC' hc2
        -- S4'_num (x ∘ pi24) = S5_num x
        have heq : c2_025 (x ∘ pi24) = c1_025 x := by
          rw [c2_025_eq_c1_pi24 (sym24 F), hpi]
        rw [heq] at hc2
        exact c1_neg_forces_s5_pos F hO hC hc2
      exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inl ⟨hc2, hs5⟩)⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inl hn4))⟩)
    · have htie : LC025Tie (x ∘ pi24) (sym24 F) := Or.inr (Or.inl hn4v)
      exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inr (Or.inl htie)))⟩)
    · exact h12a x F s t hCR hFC' hFail126 (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inr (Or.inl htie)))⟩)
    · have hf2le : ⟪F.N 2, V126 x⟫ ≤ 0 := by
        by_contra h2gt; push Not at h2gt
        exact lc126_uu_empty F hO hC ⟨h2gt, hf4pos⟩
      have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' (yf_p52 F hC) hR2.1
      have hf5 : 0 < ⟪F.N 5, V025 x⟫ := g9a_126_up_at_V5 F hO hC (yf_p52 F hC) hf2le
      have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
        g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52 (sym24 F) hC')
          (by rw [hsym4, hpi]; exact hL1.1)
      exact h12a x F s t hCR hFC' hFail126
        (Or.inl ⟨hL1, hR2, hDown, Or.inr (Or.inr (Or.inr (Or.inr ⟨hf5le, hf4pos, hf2le, hf1, hf5, hf1'⟩)))⟩)
  · rcases hRest with hc1 | hc2 | hn4 | hn4v | htie | ⟨hf5le, hf2pos⟩
    · exact h12a x F s t hCR hFC' hFail126
        (Or.inr ⟨hL2, hR1, hDown, Or.inl ⟨hc1, c1_neg_forces_s5_pos F hO hC hc1⟩⟩)
    · exact h12a x F s t hCR hFC' hFail126
        (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inl ⟨hc2, c2_neg_forces_s4p_pos F hO hC hc2⟩)⟩)
    · exact h12a x F s t hCR hFC' hFail126
        (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inr (Or.inl hn4))⟩)
    · have htie : LC025Tie x F := Or.inr (Or.inl hn4v)
      exact h12a x F s t hCR hFC' hFail126
        (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inr (Or.inr (Or.inl htie)))⟩)
    · exact h12a x F s t hCR hFC' hFail126
        (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inr (Or.inr (Or.inl htie)))⟩)
    · have hf4le : ⟪F.N 4, V126 x⟫ ≤ 0 := by
        by_contra h4gt; push Not at h4gt
        exact lc126_uu_empty F hO hC ⟨hf2pos, h4gt⟩
      have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
        g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) (yf_p52 (sym24 F) hC')
          (by rw [hsym4, hpi]; exact hL2.1)
      have hf5' : 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ := g9a_126_up_at_V4 F hO hC (yf_p41 F hC) hf4le
      have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' (yf_p52 F hC) hR1.1
      exact h12a x F s t hCR hFC' hFail126
        (Or.inr ⟨hL2, hR1, hDown, Or.inr (Or.inr (Or.inr (Or.inr ⟨hf5le, hf2pos, hf4le, hf1', hf5', hf1⟩)))⟩)

/-- Assembles `CoreRest` using `ChainTailG12_12a_rem2` in place of `ChainTailG12_12a_rem'`. -/
public theorem coreRest_of_tails'''''
    (hG10DU : ChainTailG10DU_leaf) (hG11b : ChainTailG11b_rem2')
    (hG12a : ChainTailG12_12a_rem2) (hG12b : ChainTailG12_12b_rem')
    (hG13 : ChainTailG13_leaf) :
    CoreRest :=
  coreRest_of_tails'''' hG10DU hG11b (chainTailG12_12a_rem'_of_rem2 hG12a) hG12b hG13

end Minimality.ChainTails5
