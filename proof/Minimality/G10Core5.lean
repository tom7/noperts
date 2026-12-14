module

public import Minimality.G10Core4

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G10Core5: Carbon A388 secs. 0-2 (hand), formalized.

* `h5_gt_one_of_K7`: `1 < h012 x 5` from `K7` (L2 strict), no `S5_num`, no `h4 <> 1`.
* `grand_miracle_w7_weak`: `grand_miracle_w7` with `h5'` weakened to `1 <= h012 (x o pi24) 4`, `t > 0`.
* `cell_x_rupert`, `cell_mirror_rupert`: both cells close with only `K7 x`, `K7 (x o pi24)` (no `S5_num`/`S4'_num`,
  no `h4 <> 1`, no `G10DUH4One`).
* `cell_dgt1_rupert` (A388 sec. 2).
* `G10DUOpenSym`, `chainTailG10DU_leaf2_of_sym`.
-/

namespace Minimality.G10Core5

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2 Minimality.G10Core3
  Minimality.G10Core4
  Minimality.FootView126 Minimality.FootView025 Minimality.ChainTails3 Minimality.ChainTails6
  Minimality.G13CornerProof Minimality.BoxV012Proof Minimality.G13Assembly2

open Minimality.RimBridge24

variable {x : Fin 7 → ℝ³}

/-! ### 0. `h5 > 1` from `K7` by L2 -/

/-- **A388 sec. 0 (x side).**  On `N4.V <= 0` and `K7`: `h012 x 5 > 1`, strictly, from `h4 >= 1`, `h3 > 1`
and strict L2.  No `S5_num`, no `h4 <> 1`. -/
theorem h5_gt_one_of_K7 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hN4 : ⟪F.N 4, V012 x⟫ ≤ 0) (hK : K7 x F) :
    1 < h012 x 5 := by
  have h4ge := h4_ge_one F hCR hR hN4 hK
  have h3 := h3_gt_one F hCR h4ge
  have hch := chamber24_of_hole hCR
  have B := Minimality.G13TieCProof.base_of_ob1 F hCR.1
  have hfr := Minimality.G13TieCProof.fr_of_chamber hch
  rcases Minimality.G13TieProof.l2_strict F B.hMpos.ne' hch hfr with h | h
  · rw [B.hh2] at h; exact h
  · linarith

/-- Weak `h012 (x o pi24) 4 >= 1` (the mirror height needed by `grand_miracle_w7`), from `K7` of the mirror. -/
theorem h5'_ge_one_of_K7 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hb : BoxR1a x F) (hK : K7 (x ∘ pi24) (sym24 F)) :
    1 ≤ h012 (x ∘ pi24) 4 :=
  h4_ge_one (sym24 F) (coreRest_mirror hCR hR) (fun h => hR (isRupert_of_comp_pi24 h)) hb.1.1 hK

/-- `K7` on both sides from the N7 corner alone (no `G10DUH4One`). -/
theorem k7_pair (hN : G10DUN7Corner) {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hL : BoxL1a x F) (hR : BoxR1a x F) :
    K7 x F ∧ K7 (x ∘ pi24) (sym24 F) := by
  have hCR' := coreRest_mirror hCR (notRupert_of_coreRest hCR)
  exact ⟨by by_contra h; exact notRupert_of_coreRest hCR (hN x F s t hCR hL h),
    by by_contra h; exact notRupert_of_coreRest hCR' (hN _ _ _ _ hCR' hR h)⟩

/-! ### 1. `grand_miracle_w7` with weak `h5'` -/

/-- `gm7_real` with `0 < t` and `0 <= P'`. -/
theorem gm7_real_weak {A B A' B' o3 t T0 T1 T2 P P' : ℝ} (hB : 0 < B) (hB' : 0 < B') (ho : 0 < o3)
    (hbox : B ≤ o3 * A) (hbox' : B' ≤ o3 * A') (ht0 : 0 < t) (ht1 : t ≤ o3) (hT0 : T0 ≤ 0)
    (hP : A * T0 + B * T1 = P) (hP' : A' * T0 + B' * T2 = P') (hPp : 0 < P) (hPp' : 0 ≤ P') :
    0 < T0 + t * T1 + (o3 - t) * T2 := by
  have hK : B * B' - t * B' * A - (o3 - t) * B * A' ≤ 0 := by
    have h1 : 0 ≤ t * B' * (o3 * A - B) := mul_nonneg (mul_nonneg ht0.le hB'.le) (by linarith)
    have h2 : 0 ≤ (o3 - t) * B * (o3 * A' - B') :=
      mul_nonneg (mul_nonneg (by linarith) hB.le) (by linarith)
    have e : o3 * (B * B' - t * B' * A - (o3 - t) * B * A') =
        -(t * B' * (o3 * A - B)) - ((o3 - t) * B * (o3 * A' - B')) := by ring
    by_contra h; push Not at h
    nlinarith [mul_pos ho h]
  have hG : B * B' * (T0 + t * T1 + (o3 - t) * T2) =
      t * B' * P + (o3 - t) * B * P' + T0 * (B * B' - t * B' * A - (o3 - t) * B * A') := by
    linear_combination (t * B') * hP + ((o3 - t) * B) * hP'
  have hs : 0 < t * B' * P + (o3 - t) * B * P' := by
    have a1 : 0 < t * B' * P := mul_pos (mul_pos ht0 hB') hPp
    have a2 : 0 ≤ (o3 - t) * B * P' := mul_nonneg (mul_nonneg (by linarith) hB.le) hPp'
    linarith
  have hpos : 0 < B * B' * (T0 + t * T1 + (o3 - t) * T2) := by
    rw [hG]
    have a3 : 0 ≤ T0 * (B * B' - t * B' * A - (o3 - t) * B * A') :=
      mul_nonneg_of_nonpos_of_nonpos hT0 hK
    linarith
  exact (mul_pos_iff_of_pos_left (mul_pos hB hB')).1 hpos

theorem inner_V012_nonneg {y : Fin 7 → ℝ³} (hM : 0 < M22_012 y) (hh0 : h012 y 0 = 1) {i : Fin 7}
    (hi : 1 ≤ h012 y i) : 0 ≤ ⟪y i - y 0, V012 y⟫ := by
  have e : ⟪y i - y 0, V012 y⟫ = ⟪y i - y 1, V012 y⟫ - ⟪y 0 - y 1, V012 y⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have h1 : ⟪y i - y 1, V012 y⟫ = M22_012 y * h012 y i := by
    rw [h012_eq_def]; field_simp
  have h2 : ⟪y 0 - y 1, V012 y⟫ = M22_012 y * h012 y 0 := by
    rw [h012_eq_def]; field_simp
  rw [e, h1, h2, hh0]
  nlinarith

/-- `grand_miracle_w7` with `h012 (x o pi24) 4 >= 1` (weak) and `t > 0` (only `t = 0` needed it strict). -/
theorem grand_miracle_w7_weak (F : S0xFac 9 s0x_S24 x) {s τ : ℝ} (hCR : CoreRestDomain x F s τ)
    (hR : ¬ IsRupert (univ.image x)) (hL1 : BoxL1 x F) (hR1 : BoxR1 x F)
    (hd : Yf x 5 0 ≤ 1) (h5 : 1 < h012 x 5) (h5' : 1 ≤ h012 (x ∘ pi24) 4)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ omega3 x) : zt x t 0 < zt x t 5 := by
  have hCR' := G13Assembly2.coreRest_mirror hCR hR
  have hO := hCR.1
  have hO' := hCR'.1
  have B0 := Minimality.G13TieCProof.base_of_ob1 F hO
  have B1 := Minimality.G13TieCProof.base_of_ob1 (sym24 F) hO'
  obtain ⟨hA, hB, -, -⟩ := v012_pos_of_ob1 F hO
  obtain ⟨hA', hB', -, -⟩ := v012_pos_of_ob1 (sym24 F) hO'
  have hbox := box_n7 F hL1.2
  have hbox'' := box_n7 (sym24 F) (show ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ ≤ 0 from hR1.2)
  have ho3' : omega3 (x ∘ pi24) = omega3 x := omega3_comp_pi24 x
  rw [ho3'] at hbox''
  have e11 : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := rfl
  have e01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := rfl
  have e00 : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := rfl
  have hA'' : 0 < Gm x 2 2 - Gm x 0 2 := hA'
  have hB'' : 0 < Gm x 0 0 - Gm x 0 2 := hB'
  rw [e11, e01, e00] at hbox''
  have ho : 0 < omega3 x := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hA.le]
  have hP : 0 < ⟪x 5 - x 0, V012 x⟫ := inner_V012_pos B0.hMpos B0.hh0 h5
  have hP' : 0 ≤ ⟪x 5 - x 0, V012 (x ∘ pi24)⟫ :=
    inner_V012_nonneg (y := x ∘ pi24) B1.hMpos B1.hh0 (i := 4) h5'
  have hV : V012 x = (Gm x 1 1 - Gm x 0 1) • (x 0 - x 1) + (Gm x 0 0 - Gm x 0 1) • (x 2 - x 1) :=
    V012_eq x
  have hV' : V012 (x ∘ pi24) =
      (Gm x 2 2 - Gm x 0 2) • (x 0 - x 1) + (Gm x 0 0 - Gm x 0 2) • (x 6 - x 1) := by
    rw [V012_eq]; rfl
  have hS : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) +
      Yf x 5 2 • (x 6 - x 1) := by
    have h5v := frame_vec F 5
    have : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
    rw [this, h5v]; module
  have hT0 : ⟪x 5 - x 0, x 0 - x 1⟫ ≤ 0 := by
    rw [hS]
    simp only [inner_add_left, real_inner_smul_left]
    have h01 := hO.1
    have h02 := hO.2.1
    have c1 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
    have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
    have e1 := yf5_1_pos' F
    have e2 := yf5_2_pos' F
    have g0 : 0 ≤ ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_nonneg
    rw [c1, c2]
    nlinarith [mul_nonneg e1.le (neg_nonneg.2 h01), mul_nonneg e2.le (neg_nonneg.2 h02),
      mul_nonneg (sub_nonneg.2 hd) g0]
  have hcore := gm7_real_weak (A := Gm x 1 1 - Gm x 0 1) (B := Gm x 0 0 - Gm x 0 1)
    (A' := Gm x 2 2 - Gm x 0 2) (B' := Gm x 0 0 - Gm x 0 2) (o3 := omega3 x) (t := t)
    (T0 := ⟪x 5 - x 0, x 0 - x 1⟫) (T1 := ⟪x 5 - x 0, x 2 - x 1⟫) (T2 := ⟪x 5 - x 0, x 6 - x 1⟫)
    (P := ⟪x 5 - x 0, V012 x⟫) (P' := ⟪x 5 - x 0, V012 (x ∘ pi24)⟫)
    hB hB'' ho hbox hbox'' ht0 ht1 hT0
    (by rw [hV, inner_add_right, real_inner_smul_right, real_inner_smul_right])
    (by rw [hV', inner_add_right, real_inner_smul_right, real_inner_smul_right]) hP hP'
  have hz : zt x t 5 - zt x t 0 = ⟪x 5 - x 0, w7 x t⟫ := by
    unfold zt; rw [← inner_sub_left]; congr 1; abel
  have : zt x t 5 - zt x t 0 = ⟪x 5 - x 0, x 0 - x 1⟫ + t * ⟪x 5 - x 0, x 2 - x 1⟫ +
      (omega3 x - t) * ⟪x 5 - x 0, x 6 - x 1⟫ := by
    rw [hz]; simp only [w7, inner_add_right, real_inner_smul_right]

  linarith

/-! ### 2. The cells -/

/-- Core: with `h5 > 1`, weak `h5' >= 1`: Rupert on `q > 1, d <= 1`. -/
theorem cell_core_weak (F : S0xFac 9 s0x_S24 x) {s τ : ℝ} (hCR : CoreRestDomain x F s τ)
    (hL1 : BoxL1 x F) (hR1 : BoxR1 x F) (hq : 1 < Yf x 3 1) (hd : Yf x 5 0 ≤ 1)
    (h5 : 1 < h012 x 5) (h5' : 1 ≤ h012 (x ∘ pi24) 4) :
    IsRupert (univ.image x) := by
  by_contra hnot
  have hCb : CbarIn x := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have hz := grand_miracle_w7_weak F hCR hnot hL1 hR1 hd h5 h5'
    (tstar_pos F hCb hq) (tstar_le_o3 hCb)
  rcases isRupert_or_patII7' F hCb (noFC hCR) hq hz with h | h
  · exact hnot h
  · exact patII7w_false_gen F (tstar_pos F hCb hq) (min_le_right _ _)
      (n3_w7_tstar_nonneg F hCb (noFC hCR)) hz.le (hpos_of_d_le_one F hCb hd) h

/-- **A388 sec. 0 / 1 cell (x side).**  `q > 1 /\ d <= 1` closes with only `K7 x`, `K7 (x o pi24)`:
no `S5_num`, no `h4 <> 1`, no `G10DUH4One`. -/
theorem cell_x_rupert (F : S0xFac 9 s0x_S24 x) {s τ : ℝ} (hCR : CoreRestDomain x F s τ)
    (hL : BoxL1a x F) (hR : BoxR1a x F) (hK : K7 x F) (hK' : K7 (x ∘ pi24) (sym24 F))
    (hq : 1 < Yf x 3 1) (hd : Yf x 5 0 ≤ 1) : IsRupert (univ.image x) := by
  by_contra hnot
  exact hnot (cell_core_weak F hCR hL.1 hR.1 hq hd (h5_gt_one_of_K7 F hCR hnot hL.1.1 hK)
    (h5'_ge_one_of_K7 F hCR hnot hR hK'))

/-- **Mirror cell.**  `r > 1 /\ a <= 1`, same hypotheses. -/
theorem cell_mirror_rupert (F : S0xFac 9 s0x_S24 x) {s τ : ℝ} (hCR : CoreRestDomain x F s τ)
    (hL : BoxL1a x F) (hR : BoxR1a x F) (hK : K7 x F) (hK' : K7 (x ∘ pi24) (sym24 F))
    (hr : 1 < Yf x 3 2) (ha : Yf x 4 0 ≤ 1) : IsRupert (univ.image x) := by
  by_contra hnot
  have hCR' := coreRest_mirror hCR hnot
  have hnot' : ¬ IsRupert (univ.image (x ∘ pi24)) := fun h => hnot (isRupert_of_comp_pi24 h)
  have hq' : 1 < Yf (x ∘ pi24) 3 1 := by
    rw [(Minimality.G13Q.yf_pi24_swapQ F 3 3 rfl).2.1]; exact hr
  have hd' : Yf (x ∘ pi24) 5 0 ≤ 1 := by
    rw [(Minimality.G13Q.yf_pi24_swapQ F 5 4 rfl).1]; exact ha
  have h4ge := h4_ge_one F hCR hnot hL.1.1 hK
  have h5' : 1 ≤ h012 ((x ∘ pi24) ∘ pi24) 4 := by rw [comp_pi24_pi24]; exact h4ge
  exact hnot (isRupert_of_comp_pi24 (cell_core_weak (sym24 F) hCR' hR.1 (boxL1_dm hL.1) hq' hd'
    (h5_gt_one_of_K7 (sym24 F) hCR' hnot' hR.1.1 hK') h5'))

/-- **A388 sec. 2 (strict version).**  `q > 1`, `o3 (d - 1) <= e + f` and `z0 < z5` at `w7(t*)` close,
for ANY `d` (the `d <= 1` case needs no `hz` hypothesis, see `cell_x_rupert`).  The weak `z0 <= z5` of A388
does not suffice: the rim lemma `isRupert_or_patII7'` needs `z0 < z5`. -/
theorem cell_dgt1_rupert (F : S0xFac 9 s0x_S24 x) {s τ : ℝ} (hCR : CoreRestDomain x F s τ)
    (hq : 1 < Yf x 3 1) (hpos : omega3 x * (Yf x 5 0 - 1) ≤ Yf x 5 1 + Yf x 5 2)
    (hz : zt x (tstar x) 0 < zt x (tstar x) 5) : IsRupert (univ.image x) := by
  by_contra hnot
  have hCb : CbarIn x := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  rcases isRupert_or_patII7' F hCb (noFC hCR) hq hz with h | h
  · exact hnot h
  · exact patII7w_false_gen F (tstar_pos F hCb hq) (min_le_right _ _)
      (n3_w7_tstar_nonneg F hCb (noFC hCR)) hz.le (by linarith) h

/-! ### 3. Summary -/

/-- The antecedent of `ChainTailG10DU_leaf2` after `h126` (verbatim). -/
def G10DULeafAnte (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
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
          (0 < ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ ∨ LC025Tie (x ∘ pi24) (sym24 F))))))))

/-- **The single symmetric open cell** (A388 sec. 0).  Hypotheses of `ChainTailG10DU_leaf2` plus the failure of
both cells. -/
def G10DUOpenSym : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ Minimality.T24.Z0.FacetCellF (sym24 F) → BoxL1a x F → BoxR1a x F →
    (LC126Fail x F ∨ LC126Tie x F) → G10DULeafAnte x F →
    (Yf x 3 1 ≤ 1 ∨ 1 < Yf x 5 0) → (Yf x 3 2 ≤ 1 ∨ 1 < Yf x 4 0) →
    IsRupert (univ.image x)

/-- **Summary 3.**  `ChainTailG10DU_leaf2` from the N7 corner alone (`G10DUH4One` absorbed) and the one
symmetric open cell. -/
theorem chainTailG10DU_leaf2_of_sym (hN : G10DUN7Corner) (hO : G10DUOpenSym) :
    ChainTailG10DU_leaf2 := by
  intro x F s t hCR hFC hL hR h126 hd
  have hnot := notRupert_of_coreRest hCR
  obtain ⟨hK, hK'⟩ := k7_pair hN hCR hL hR
  by_cases c1 : 1 < Yf x 3 1 ∧ Yf x 5 0 ≤ 1
  · exact hnot (cell_x_rupert F hCR hL hR hK hK' c1.1 c1.2)
  by_cases c2 : 1 < Yf x 3 2 ∧ Yf x 4 0 ≤ 1
  · exact hnot (cell_mirror_rupert F hCR hL hR hK hK' c2.1 c2.2)
  refine hnot (hO x F s t hCR hFC hL hR h126 hd ?_ ?_)
  · by_contra hh; push Not at hh; exact c1 ⟨hh.1, hh.2⟩
  · by_contra hh; push Not at hh; exact c2 ⟨hh.1, hh.2⟩

end Minimality.G10Core5
