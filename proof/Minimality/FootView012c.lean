module

public import Minimality.FootView012b
public import Minimality.HeadMirrorMid
public import Minimality.TailR0Cells
public import Minimality.GenQuad
public import Minimality.HeadDiagW

namespace Minimality.FootView012c

open scoped RealInnerProductSpace
open Finset Matrix Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT Minimality.T24.Stmt
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym
open Minimality.HeadSelf2 Minimality.TailK2Close Minimality.MidAssembly
open Minimality.HeadCE1 Minimality.HeadCE1Proof Minimality.GenQuad
open Minimality.RimCell Minimality.CoverOB1 Minimality.TailR0Cells Minimality.Frame
open Minimality.FootView012 Minimality.FootView012b Minimality.HeadDiagW
open Minimality.T24.TailCerts

/-! ### 1. Named sub-step obligations (where `FootView012` defs are opaque across modules) -/

/-- `M22_012 x ≠ 0 ∧ 0 ≤ mu012 x` under `OB1 x` and `S0xFac`
(holds by `v012_pos_of_ob1`; `M22_012` and `mu012` are opaque in `FootView012`). -/
public def V012MuNonneg : Prop :=
  ∀ (x : Fin 7 → ℝ³) (_F : S0xFac 9 s0x_S24 x), OB1 x → M22_012 x ≠ 0 ∧ 0 ≤ mu012 x

/-- Lemma 1 facing implication `0 < ⟪F.N 7, V012 x⟫ → 0 ≤ ⟪F.N 8, V012 x⟫` on `c, e ≥ 1` heads
(A307 Lemma 1: `n_8 · (1, λ_r, 0) = Dcls * (λ_r - o3) + (1 - r)*(1 + o3*a - b - c) ≥ 0`). -/
public def V012Lemma1Facing : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
    1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 →
    0 < ⟪F.N 7, V012 x⟫ → 0 ≤ ⟪F.N 8, V012 x⟫

/-- Sub-steps (1) & (2): for `OB1 x`, `¬ Gen.LexAny F`, `¬ FacetCellF F`, `¬ LC012Tie x F`,
the 32-pattern split + cyclic unimodality yields `LC012Fail x F`. -/
public def V012PatternBridge : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x),
    OB1 x → ¬ Gen.LexAny F → ¬ Minimality.T24.Z0.FacetCellF F → ¬ LC012Tie x F → LC012Fail x F

/-! ### 2. Sub-step (3): Full proof of `LC012Fail x F → HeadCE1Exc2 x F` from head facts -/

/-- `b3 x = Yf x 3 1`. -/
public theorem b3_eq_yf31 (x : Fin 7 → ℝ³) : b3 x = Yf x 3 1 := rfl

/-- `b3 (x ∘ pi24) = Yf x 3 2` when `frameE` is invertible. -/
public theorem b3_pi24_eq_yf32 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    b3 (x ∘ pi24) = Yf x 3 2 := by
  have hE := frameE_det_ne_of_fac F
  have hE' := frameE_det_ne_of_fac (sym24 F)
  have h3 := frame_eq (x ∘ pi24) 1 0 2 6 hE' 3
  have h3x := frame_eq x 1 0 2 6 hE 3
  have hp0 : pi24 0 = 0 := rfl
  have hp1 : pi24 1 = 1 := rfl
  have hp2 : pi24 2 = 6 := rfl
  have hp6 : pi24 6 = 2 := rfl
  have hemb : emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 3) =
      emb (frameE x 1 0 2 6) (Yf x 3) := by
    rw [← sub_eq_iff_eq_add'.mpr h3, ← sub_eq_iff_eq_add'.mpr h3x]
    rfl
  have hcol : emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 3) =
      emb (frameE x 1 0 2 6) ![Yf (x ∘ pi24) 3 0, Yf (x ∘ pi24) 3 2, Yf (x ∘ pi24) 3 1] := by
    ext j
    simp only [emb_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE,
      Matrix.of_apply, Function.comp_apply]
    change (x (pi24 0) - x (pi24 1)).ofLp j * Yf (x ∘ pi24) 3 0 +
        (x (pi24 2) - x (pi24 1)).ofLp j * Yf (x ∘ pi24) 3 1 +
        (x (pi24 6) - x (pi24 1)).ofLp j * Yf (x ∘ pi24) 3 2 =
      (x 0 - x 1).ofLp j * Yf (x ∘ pi24) 3 0 +
        (x 2 - x 1).ofLp j * Yf (x ∘ pi24) 3 2 +
        (x 6 - x 1).ofLp j * Yf (x ∘ pi24) 3 1
    rw [hp0, hp1, hp2, hp6]
    ring
  rw [hcol] at hemb
  have hinj := emb_injective hE hemb
  have h1 := congrFun hinj 2
  simpa [b3, Yf, Matrix.cons_val] using h1

/-- Sub-step (3): on any `c, e ≥ 1` head in `CoreRestDomain`, `LC012Fail x F → HeadCE1Exc2 x F`
(deriving `hL`, `h62`, `h63`, `h65`, `hH2_*` from the head facts via `HeadCE1Proof`). -/
public theorem head_lc012Fail_imp_exc2
    (hMu : V012MuNonneg) (hL1p : V012Lemma1Facing)
    {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hb : b3 x ≤ 1) (hb24 : b3 (x ∘ pi24) ≤ 1)
    (hts : t ≤ s) (hc : 1 ≤ Yf x 4 2) (he : 1 ≤ Yf x 5 1)
    (hFail : LC012Fail x F) : HeadCE1Exc2 x F := by
  have hO := hCR.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have H : Minimality.T24.ResidueRows.Facts (Yf x) s t :=
    Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3
  have hst : 1 < s + t := sub_pos.mp H.hst
  have hq1 : Yf x 3 1 ≤ 1 := by simpa [b3_eq_yf31] using hb
  have hr1 : Yf x 3 2 ≤ 1 := by rwa [← b3_pi24_eq_yf32 F]
  obtain ⟨hs1, ht1, _hb1, hf1, _hDcls, _hn62⟩ := head_ce_bounds H hs ht hst hq1 hr1 hc he
  obtain ⟨hMne, hmu⟩ := hMu x F hO
  obtain ⟨_h0eq, h2eq, h6eq⟩ := h012_026 F hMne
  have hL : h012 x 3 - h012 x 2 = s * (h012 x 4 - h012 x 2) + t * (h012 x 5 - h012 x 2) :=
    h012_L F hMne hx3
  have hr_eq : Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
    have h := congr_fun H.hx3 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
      Matrix.cons_val] at h
    linarith
  have hrf : Yf x 5 2 < Yf x 3 2 := by
    have hsc : s ≤ s * Yf x 4 2 := le_mul_of_one_le_right hs.le hc
    have htf : Yf x 5 2 * (1 - t) < 1 - t := mul_lt_of_lt_one_left (by linarith) hf1
    linarith
  have hcf : Yf x 5 2 < Yf x 4 2 := lt_of_lt_of_le hrf (le_trans hr1 hc)
  have hrc : Yf x 3 2 ≤ Yf x 4 2 := le_trans hr1 hc
  have hde_pos : 0 < Yf x 5 0 + Yf x 5 1 := add_pos H.p50 H.p51
  have hpq_pos : 0 < Yf x 3 0 + Yf x 3 1 := add_pos H.p30 H.p31
  obtain ⟨h65', h63'⟩ := lemma2_H1 hf1 hr1 hmu hde_pos hpq_pos
  have h62 : h012 x 6 < h012 x 2 := by rw [h6eq, h2eq]; linarith
  have h63 : h012 x 6 < h012 x 3 := by rw [h6eq, h012_eq F hMne 3]; exact h63'
  have h65 : h012 x 6 < h012 x 5 := by rw [h6eq, h012_eq F hMne 5]; exact h65'
  let o5 := (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2
  have ho5 : Yf x 5 0 + Yf x 5 1 - 1 = o5 * Yf x 5 2 := by
    dsimp [o5]; field_simp [H.p52.ne']
  have hfg : F.f 2 (x 6) - F.f 2 (x 1) = -(o5 * (-F.f 2 (x 1))) := by
    have ev5 := fac_eval_Yf F 2 5
    have z20 := F.zero 2 0 (by decide)
    have z22 := F.zero 2 2 (by decide)
    have z25 := F.zero 2 5 (by decide)
    rw [z25, z20, z22] at ev5
    apply mul_left_cancel₀ H.p52.ne'
    linear_combination -ev5 - (-F.f 2 (x 1)) * ho5
  have hl025_3 : Yf x 3 0 + Yf x 3 1 - 1 < o5 * Yf x 3 2 := by
    have ev3 := fac_eval_Yf F 2 3
    have z20 := F.zero 2 0 (by decide)
    have z22 := F.zero 2 2 (by decide)
    have n21 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    have n23 : F.f 2 (x 3) < 0 := F.neg 2 3 (by decide)
    rw [z20, z22, hfg] at ev3
    have heq : (-F.f 2 (x 1)) * (Yf x 3 0 + Yf x 3 1 - 1) - (-F.f 2 (x 1)) * (o5 * Yf x 3 2) =
        F.f 2 (x 3) := by
      linear_combination -ev3
    have hmul : (-F.f 2 (x 1)) * (Yf x 3 0 + Yf x 3 1 - 1) < (-F.f 2 (x 1)) * (o5 * Yf x 3 2) := by
      linarith
    exact lt_of_mul_lt_mul_left hmul (by linarith)
  have hl025_4 : Yf x 4 0 + Yf x 4 1 - 1 < o5 * Yf x 4 2 := by
    have ev4 := fac_eval_Yf F 2 4
    have z20 := F.zero 2 0 (by decide)
    have z22 := F.zero 2 2 (by decide)
    have n21 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    have n24 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
    rw [z20, z22, hfg] at ev4
    have heq : (-F.f 2 (x 1)) * (Yf x 4 0 + Yf x 4 1 - 1) - (-F.f 2 (x 1)) * (o5 * Yf x 4 2) =
        F.f 2 (x 4) := by
      linear_combination -ev4
    have hmul : (-F.f 2 (x 1)) * (Yf x 4 0 + Yf x 4 1 - 1) < (-F.f 2 (x 1)) * (o5 * Yf x 4 2) := by
      linarith
    exact lt_of_mul_lt_mul_left hmul (by linarith)
  have hLo5 : (Yf x 3 0 + Yf x 3 1 - Yf x 3 2 * o5) - 1 =
      s * (Yf x 4 0 + Yf x 4 1 - Yf x 4 2 * o5 - 1) := by
    have hx0 : Yf x 3 0 = 1 + s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) := by
      have h := congr_fun H.hx3 0
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
        Matrix.cons_val_zero] at h
      linarith
    have hx1 : Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 := by
      have h := congr_fun H.hx3 1
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
        Matrix.cons_val_one, Matrix.cons_val_zero] at h
      linarith
    rw [hx0, hx1, hr_eq]
    have : Yf x 5 0 + Yf x 5 1 - Yf x 5 2 * o5 - 1 = 0 := by linarith
    linear_combination t * this
  have hH2 : h012 x 5 ≤ h012 x 2 →
      h012 x 4 < h012 x 3 ∧ h012 x 3 < h012 x 5 ∧ h012 x 5 ≤ 1 := by
    intro h52
    rw [h2eq, h012_eq F hMne 5] at h52
    rw [h012_eq F hMne 4, h012_eq F hMne 3, h012_eq F hMne 5]
    exact lemma2_H2 h52 ho5 H.p52 hl025_3 hl025_4 hrf hcf hrc hs1 hLo5
  have hL1 : 0 < ⟪F.N 7, V012 x⟫ → 0 ≤ ⟪F.N 8, V012 x⟫ :=
    hL1p x F s t hCR hb hb24 hts hc he
  exact headCE1_exc2_of_fail hs hs1 ht hst hL h62 h63 h65
    (fun h => (hH2 h).2.1) (fun h => lt_trans (hH2 h).1 (hH2 h).2.1) (fun h => (hH2 h).1)
    hL1 hFail

/-! ### 3. Sub-steps (4) & (5): `v012_bridge_head`, `HeadCE1Rup5`, and `headSelf2_of_5` -/

/-- The `V012` bridge theorem: `Gen.LexAny F ∨ HeadCE1Exc2 x F ∨ LC012Tie x F`
on every `c, e ≥ 1` head in `CoreRestDomain` (given `V012PatternBridge`, `V012MuNonneg`, `V012Lemma1Facing`). -/
public theorem v012_bridge_head (hP : V012PatternBridge) (hMu : V012MuNonneg) (hL1 : V012Lemma1Facing) :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
      1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 →
      Gen.LexAny F ∨ HeadCE1Exc2 x F ∨ LC012Tie x F := by
  intro x F s t hCR hb hb24 hts hc he
  by_cases hL : Gen.LexAny F
  · exact Or.inl hL
  · by_cases hT : LC012Tie x F
    · exact Or.inr (Or.inr hT)
    · exact Or.inr (Or.inl (head_lc012Fail_imp_exc2 hMu hL1 hCR hb hb24 hts hc he
        (hP x F hCR.1 hL hCR.2.1.1.2.1 hT)))

/-- The narrowed `HeadCE1` open statement with NO bridge hypotheses (`HeadCE1Rup5`). -/
public def HeadCE1Rup5 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
    1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 →
    (HeadCE1Exc2 x F ∨ LC012Tie x F) →
    (HeadCE1Exc2 (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
    IsRupert (univ.image x)

/-- Final narrowing `headSelf2_of_5`: `HeadCE1Rup5 → (c < 1 ∨ e < 1 → IsRupert) → HeadSelfOpen2`
(given the `V012` bridge and `pi24` mirror bridge). -/
public theorem headSelf2_of_5 (hP : V012PatternBridge) (hMu : V012MuNonneg) (hL1 : V012Lemma1Facing)
    (hMirror : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
      1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 →
      Gen.LexAny (sym24 F) ∨ HeadCE1Exc2 (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F))
    (hR5 : HeadCE1Rup5)
    (h3 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
      (Yf x 4 2 < 1 ∨ Yf x 5 1 < 1) → IsRupert (univ.image x)) :
    HeadSelfOpen2 := by
  intro x F s t hCR hb hb24 hts
  by_cases hc : Yf x 4 2 < 1
  · exact h3 x F s t hCR hb hb24 hts (Or.inl hc)
  · by_cases he : Yf x 5 1 < 1
    · exact h3 x F s t hCR hb hb24 hts (Or.inr he)
    · have hc1 : 1 ≤ Yf x 4 2 := le_of_not_gt hc
      have he1 : 1 ≤ Yf x 5 1 := le_of_not_gt he
      rcases v012_bridge_head hP hMu hL1 x F s t hCR hb hb24 hts hc1 he1 with hL | hE0
      · exact Gen.lexAny_isRupert F (Minimality.H24.SAT.inj_of_fac F) hL
      · rcases hMirror x F s t hCR hb hb24 hts hc1 he1 with hL' | hE1
        · have hRup' := Gen.lexAny_isRupert (sym24 F) (Minimality.H24.SAT.inj_of_fac (sym24 F)) hL'
          have himg : univ.image (x ∘ pi24) = univ.image x := by
            ext v
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
            constructor
            · rintro ⟨i, rfl⟩; exact ⟨pi24 i, rfl⟩
            · rintro ⟨i, rfl⟩; exact ⟨pi24 i, by simp⟩
          rwa [himg] at hRup'
        · exact hR5 x F s t hCR hb hb24 hts hc1 he1 hE0 hE1

/-- `V012MuNonneg` holds: from `FootView012b.v012_pos_of_ob1`. -/
public theorem v012MuNonneg : V012MuNonneg := by
  intro x F hO
  obtain ⟨-, -, hM, hmu⟩ := Minimality.FootView012b.v012_pos_of_ob1 F hO
  refine ⟨?_, ?_⟩
  · rw [Minimality.FootView012.M22_012_eq]; exact hM.ne'
  · rw [Minimality.FootView012.mu012_eq]; exact hmu

/-- Unfold `HeadCE1Rup5` (for other modules). -/
public theorem headCE1Rup5_apply (h : HeadCE1Rup5) :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
      1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 →
      (HeadCE1Exc2 x F ∨ LC012Tie x F) →
      (HeadCE1Exc2 (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
      IsRupert (univ.image x) := h

end Minimality.FootView012c
