module

public import Minimality.G10Core3

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G10Core4: formalization of Carbon A386 (hand): `PatII7w` is impossible on the cell `q > 1, d <= 1`.

* `ultimate_miracle_decomp` : `w7(t) = a5 (x3 - x5) + a6 (x3 - x6) + a0 (x5 - x0)` (existence, via linear
  independence of the triple, triangular pairing with `N7, N3, N6`) plus the three pairing equations.
* `patII7w_false_gen` : the identity `a5 (z3 - z5) + a6 (z3 - z6) = <w,w> + (-a0)(z5 - z0)` and the contradiction.
* `cell_w7_star_false`, `cell_w7_star_mirror_false`, `g10du_summary2`.

Scratch file (module).
-/

namespace Minimality.G10Core4

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2 Minimality.G10Core3
  Minimality.FootView126 Minimality.FootView025 Minimality.ChainTails3 Minimality.ChainTails6
  Minimality.G13CornerProof Minimality.BoxV012Proof Minimality.G13Assembly2

open Minimality.RimBridge24

variable {x : Fin 7 → ℝ³}

/-! ### 1. The triple `u1 = x3 - x5, u2 = x3 - x6, u3 = x5 - x0` spans -/

/-- The triple of vectors. -/
noncomputable def utr (x : Fin 7 → ℝ³) : Fin 3 → ℝ³ := ![x 3 - x 5, x 3 - x 6, x 5 - x 0]

theorem utr_pair (F : S0xFac 9 s0x_S24 x) :
    (⟪F.N 7, x 3 - x 5⟫ = -F.f 7 (x 5) ∧ ⟪F.N 7, x 3 - x 6⟫ = 0 ∧
      ⟪F.N 7, x 5 - x 0⟫ = F.f 7 (x 5) - F.f 7 (x 0)) ∧
    (⟪F.N 3, x 3 - x 5⟫ = 0 ∧ ⟪F.N 3, x 3 - x 6⟫ = -F.f 3 (x 6) ∧ ⟪F.N 3, x 5 - x 0⟫ = 0) ∧
    (⟪F.N 6, x 3 - x 5⟫ = 0 ∧ ⟪F.N 6, x 3 - x 6⟫ = -F.f 6 (x 6) ∧
      ⟪F.N 6, x 5 - x 0⟫ = -F.f 6 (x 0)) := by
  simp only [F.inner_sub]
  refine ⟨⟨?_, ?_, trivial⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [F.zero 7 3 (by decide)]; ring
  · rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)]; ring
  · rw [F.zero 3 3 (by decide), F.zero 3 5 (by decide)]; ring
  · rw [F.zero 3 3 (by decide)]; ring
  · rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  · rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
  · rw [F.zero 6 3 (by decide)]; ring
  · rw [F.zero 6 5 (by decide)]; ring

theorem utr_span (F : S0xFac 9 s0x_S24 x) (w : ℝ³) :
    ∃ a5 a6 a0 : ℝ, w = a5 • (x 3 - x 5) + a6 • (x 3 - x 6) + a0 • (x 5 - x 0) := by
  obtain ⟨⟨p71, p72, p73⟩, ⟨p31, p32, p33⟩, ⟨p61, p62, p63⟩⟩ := utr_pair F
  have d7 : 0 < -F.f 7 (x 5) := neg_pos.2 (F.neg 7 5 (by decide))
  have d3 : 0 < -F.f 3 (x 6) := neg_pos.2 (F.neg 3 6 (by decide))
  have d6 : 0 < -F.f 6 (x 0) := neg_pos.2 (F.neg 6 0 (by decide))
  have hli : LinearIndependent ℝ (utr x) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [utr, Fin.sum_univ_three] at hg
    have e7 := congrArg (fun v => ⟪F.N 7, v⟫) hg
    have e3 := congrArg (fun v => ⟪F.N 3, v⟫) hg
    have e6 := congrArg (fun v => ⟪F.N 6, v⟫) hg
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at e7 e3 e6
    rw [p31, p32, p33] at e3
    rw [p61, p62, p63] at e6
    rw [p71, p72, p73] at e7
    have g1 : g 1 = 0 := by
      have : g 1 * (-F.f 3 (x 6)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h d3.ne'
    have g2 : g 2 = 0 := by
      have : g 2 * (-F.f 6 (x 0)) = 0 := by rw [g1] at e6; linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h d6.ne'
    have g0 : g 0 = 0 := by
      have : g 0 * (-F.f 7 (x 5)) = 0 := by rw [g2] at e7; nlinarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h d7.ne'
    intro i; fin_cases i <;> simp [g0, g1, g2]
  have hsp := hli.span_eq_top_of_card_eq_finrank (by simp)
  have hw : w ∈ Submodule.span ℝ (Set.range (utr x)) := by rw [hsp]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hw
  refine ⟨c 0, c 1, c 2, ?_⟩
  rw [← hc]
  simp [utr, Fin.sum_univ_three]

/-! ### 2. The pairing equations and the contradiction -/

/-- `N7 . (x5 - x0) = (-f7(x1)) (o3 (1 - d) + e + f)`. -/
theorem n7_x5_sub_x0 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, x 5 - x 0⟫ =
      (-F.f 7 (x 1)) * (omega3 x * (1 - Yf x 5 0) + Yf x 5 1 + Yf x 5 2) := by
  have h := w7_f7 F 0
  simp only [w7, inner_add_right, real_inner_smul_right, F.inner_sub, zero_mul] at h
  have e : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
  have hA : ⟪F.N 7, x 5 - x 1⟫ = Yf x 5 0 * (F.f 7 (x 0) - F.f 7 (x 1)) +
      Yf x 5 1 * (F.f 7 (x 2) - F.f 7 (x 1)) + Yf x 5 2 * (F.f 7 (x 6) - F.f 7 (x 1)) := by
    rw [frame_vec F 5, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub]
  rw [e, inner_sub_right, hA, F.inner_sub, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
  rw [F.zero 7 6 (by decide)] at h
  linear_combination (Yf x 5 0 - 1) * h

/-- **[ULTIMATE-MIRACLE-PATII7W] (A386, strengthened: `a5, -a0 >= 0` suffice).**  For `t > 0` with
`N3 . w7(t) >= 0`, `t <= t6`, `z0 <= z5` at `w7(t)` and `o3 (1 - d) + e + f >= 0`: weak pattern II fails
at `w7(t)`. -/
theorem patII7w_false_gen (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht0 : 0 < t) (ht6 : t ≤ t6 x)
    (hN3 : 0 ≤ ⟪F.N 3, w7 x t⟫) (hz : zt x t 0 ≤ zt x t 5)
    (hpos : 0 ≤ omega3 x * (1 - Yf x 5 0) + Yf x 5 1 + Yf x 5 2) :
    ¬ (zt x t 3 ≤ zt x t 5 ∧ zt x t 3 ≤ zt x t 6) := by
  rintro ⟨h35, h36⟩
  obtain ⟨a5, a6, a0, hw⟩ := utr_span F (w7 x t)
  obtain ⟨⟨p71, p72, p73⟩, ⟨p31, p32, p33⟩, ⟨p61, p62, p63⟩⟩ := utr_pair F
  have d7 : 0 < -F.f 7 (x 5) := neg_pos.2 (F.neg 7 5 (by decide))
  have d3 : 0 < -F.f 3 (x 6) := neg_pos.2 (F.neg 3 6 (by decide))
  have d6 : 0 < -F.f 6 (x 0) := neg_pos.2 (F.neg 6 0 (by decide))
  have k7 : 0 < -F.f 7 (x 1) := neg_pos.2 (F.neg 7 1 (by decide))
  have f6' : 0 < -F.f 6 (x 6) := neg_pos.2 (F.neg 6 6 (by decide))
  have q3 := congrArg (fun v => ⟪F.N 3, v⟫) hw
  have q6 := congrArg (fun v => ⟪F.N 6, v⟫) hw
  have q7 := congrArg (fun v => ⟪F.N 7, v⟫) hw
  simp only [inner_add_right, real_inner_smul_right] at q3 q6 q7
  rw [p31, p32, p33] at q3
  rw [p61, p62, p63] at q6
  rw [p71, p72, p73, w7_f7 F t] at q7
  have ha6 : 0 ≤ a6 := by
    have : 0 ≤ a6 * (-F.f 3 (x 6)) := by nlinarith
    exact nonneg_of_mul_nonneg_left this d3
  have hN6 : ⟪F.N 6, w7 x t⟫ ≤ 0 := by
    rw [w7_f6]; exact mul_nonpos_of_nonneg_of_nonpos f6'.le (by linarith)
  have ha0 : a0 ≤ 0 := by
    have : a0 * (-F.f 6 (x 0)) ≤ 0 := by nlinarith [mul_nonneg ha6 f6'.le]
    exact nonpos_of_mul_nonpos_left this d6
  have h7 := n7_x5_sub_x0 F
  have hN7 : 0 ≤ F.f 7 (x 5) - F.f 7 (x 0) := by rw [← p73, h7]; exact mul_nonneg k7.le hpos
  have ha5 : 0 ≤ a5 := by
    have : 0 ≤ a5 * (-F.f 7 (x 5)) := by nlinarith [mul_nonneg (neg_nonneg.2 ha0) hN7]
    exact nonneg_of_mul_nonneg_left this d7
  have hww : 0 < ⟪w7 x t, w7 x t⟫ := by
    apply real_inner_self_pos.2
    intro h0
    have := w7_f1_neg F ht0
    rw [h0, inner_zero_right] at this
    exact lt_irrefl _ this
  have key : ⟪w7 x t, w7 x t⟫ = a5 * (zt x t 3 - zt x t 5) + a6 * (zt x t 3 - zt x t 6) +
      a0 * (zt x t 5 - zt x t 0) := by
    have : ⟪w7 x t, w7 x t⟫ = ⟪a5 • (x 3 - x 5) + a6 • (x 3 - x 6) + a0 • (x 5 - x 0), w7 x t⟫ := by
      rw [← hw]
    rw [this]
    simp only [zt, inner_add_left, real_inner_smul_left, inner_sub_left]
    ring
  nlinarith [mul_nonneg ha5 (sub_nonneg.2 h35), mul_nonneg ha6 (sub_nonneg.2 h36),
    mul_nonneg (neg_nonneg.2 ha0) (sub_nonneg.2 hz)]

/-! ### 3. The cell theorems -/

theorem n3_w7_tstar_nonneg (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hFC : ¬ Minimality.T24.Z0.FacetCellF F) :
    0 ≤ ⟪F.N 3, w7 x (tstar x)⟫ := by
  rcases le_or_gt (t6 x) (t4 x) with h | h
  · have e : tstar x = t6 x := min_eq_right h
    rw [e]; exact (w7_f3_pos F le_rfl (t6_lt_t8 F).le).le
  · have e : tstar x = t4 x := min_eq_left h.le
    rw [e]; exact n3_w7_t4_nonneg F hC hFC h

theorem hpos_of_d_le_one (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hd : Yf x 5 0 ≤ 1) :
    0 ≤ omega3 x * (1 - Yf x 5 0) + Yf x 5 1 + Yf x 5 2 := by
  have hE := frameE_det_ne_of_fac F
  have e1 : 0 < Yf x 5 1 := by
    rw [show Yf x 5 1 = oblX2 x 5 by simp [Yf, frameY_eq_obl hE 5]]
    exact (Minimality.T24.M4.type24OfFac F).X2_pos (v := 5) (by decide)
  have e2 : 0 < Yf x 5 2 := by
    rw [show Yf x 5 2 = oblX6 x 5 by simp [Yf, frameY_eq_obl hE 5]]
    exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)
  have := hC.1
  nlinarith [mul_nonneg this.le (sub_nonneg.2 hd)]

/-- Core: `cell_core` with `PatII7w` excluded. -/
theorem cell_core_rupert (F : S0xFac 9 s0x_S24 x) {s τ : ℝ} (hCR : CoreRestDomain x F s τ)
    (hL1 : BoxL1 x F) (hR1 : BoxR1 x F) (hq : 1 < Yf x 3 1) (hd : Yf x 5 0 ≤ 1)
    (h5 : 1 < h012 x 5) (h5' : 1 < h012 (x ∘ pi24) 4) :
    IsRupert (univ.image x) := by
  by_contra hnot
  have hCb : CbarIn x := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have hz := grand_miracle_w7 F hCR hnot hL1 hR1 hd h5 h5'
    (tstar_pos F hCb hq).le (tstar_le_o3 hCb)
  rcases isRupert_or_patII7' F hCb (noFC hCR) hq hz with h | h
  · exact hnot h
  · exact patII7w_false_gen F (tstar_pos F hCb hq) (min_le_right _ _)
      (n3_w7_tstar_nonneg F hCb (noFC hCR)) hz.le (hpos_of_d_le_one F hCb hd) h

/-- **CELL THEOREM (A386).**  `cell_w7_star'` with conclusion `IsRupert` (no `PatII7w`). -/
theorem cell_w7_star_rupert (hC : G10DUCornerL) (F : S0xFac 9 s0x_S24 x) {s τ : ℝ}
    (hCR : CoreRestDomain x F s τ) (hL : BoxL1a x F) (hR : BoxR1a x F)
    (hS5 : 0 < Minimality.ChainTails3.S5_num x) (hq : 1 < Yf x 3 1) (hd : Yf x 5 0 ≤ 1) :
    IsRupert (univ.image x) := by
  by_contra hnot
  have h5 := h5_of_S5 F (Minimality.G13TieCProof.base_of_ob1 F hCR.1).hMpos hS5
  have h5' := h5'_of_cornerL hC hCR hnot hR
  exact hnot (cell_core_rupert F hCR hL.1 hR.1 hq hd h5 h5')

/-- **MIRROR CELL (A386 sec. 2).** -/
theorem cell_w7_star_mirror_rupert (hC : G10DUCornerL) (F : S0xFac 9 s0x_S24 x) {s τ : ℝ}
    (hCR : CoreRestDomain x F s τ) (hL : BoxL1a x F) (hR : BoxR1a x F)
    (hS4 : 0 < S4'_num x) (hr : 1 < Yf x 3 2) (ha : Yf x 4 0 ≤ 1) :
    IsRupert (univ.image x) := by
  by_contra hnot
  have hCR' := coreRest_mirror hCR hnot
  have hnot' : ¬ IsRupert (univ.image (x ∘ pi24)) := fun h => hnot (isRupert_of_comp_pi24 h)
  have hS5' : 0 < S5_num (x ∘ pi24) := by rw [s5_comp_pi24 F]; exact hS4
  have h5 := h5_of_S5 (sym24 F) (Minimality.G13TieCProof.base_of_ob1 (sym24 F) hCR'.1).hMpos hS5'
  have h5' := h5'_of_cornerL hC hCR' hnot' (boxL1a_dm hL)
  have hq' : 1 < Yf (x ∘ pi24) 3 1 := by
    rw [(Minimality.G13Q.yf_pi24_swapQ F 3 3 rfl).2.1]; exact hr
  have hd' : Yf (x ∘ pi24) 5 0 ≤ 1 := by
    rw [(Minimality.G13Q.yf_pi24_swapQ F 5 4 rfl).1]; exact ha
  exact hnot (isRupert_of_comp_pi24 (cell_core_rupert (sym24 F) hCR' hR.1 (boxL1_dm hL.1) hq' hd' h5 h5'))

/-! ### 4. Summary without `PatII7w` -/

def G10DUOpenCell1' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ Minimality.T24.Z0.FacetCellF (sym24 F) → BoxL1a x F → BoxR1a x F →
    (LC126Fail x F ∨ LC126Tie x F) → G10DUDisj1 x F → (Yf x 3 1 ≤ 1 ∨ 1 < Yf x 5 0) →
    IsRupert (univ.image x)

def G10DUOpenCell2' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ Minimality.T24.Z0.FacetCellF (sym24 F) → BoxL1a x F → BoxR1a x F →
    (LC126Fail x F ∨ LC126Tie x F) → G10DUDisj2 x F → (Yf x 3 2 ≤ 1 ∨ 1 < Yf x 4 0) →
    IsRupert (univ.image x)

/-- **Summary 2.**  On the antecedent of `G10DUCore`, `IsRupert`, modulo the two open cells. -/
theorem g10du_summary2 (hC : G10DUCornerL) (h1 : G10DUOpenCell1') (h2 : G10DUOpenCell2')
    (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hFC : ¬ Minimality.T24.Z0.FacetCellF (sym24 F)) (hL : BoxL1a x F) (hR : BoxR1a x F)
    (h126 : LC126Fail x F ∨ LC126Tie x F) (hd : G10DUDisj1 x F ∨ G10DUDisj2 x F) :
    IsRupert (univ.image x) := by
  rcases hd with hd | hd
  · by_cases hc : 1 < Yf x 3 1 ∧ Yf x 5 0 ≤ 1
    · exact cell_w7_star_rupert hC F hCR hL hR hd.2.2.2.2.1 hc.1 hc.2
    · have hc' : Yf x 3 1 ≤ 1 ∨ 1 < Yf x 5 0 := by
        by_contra hh; push Not at hh; exact hc ⟨hh.1, hh.2⟩
      exact h1 x F s t hCR hFC hL hR h126 hd hc'
  · by_cases hc : 1 < Yf x 3 2 ∧ Yf x 4 0 ≤ 1
    · exact cell_w7_star_mirror_rupert hC F hCR hL hR hd.2.2.2.2.1 hc.1 hc.2
    · have hc' : Yf x 3 2 ≤ 1 ∨ 1 < Yf x 4 0 := by
        by_contra hh; push Not at hh; exact hc ⟨hh.1, hh.2⟩
      exact h2 x F s t hCR hFC hL hR h126 hd hc'

end Minimality.G10Core4
