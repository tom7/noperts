module

public import Minimality.ResidueRT246
public import Minimality.TailResidueU47Lex
public import Minimality.TriView246Tie
public import Minimality.TailR0E1Pos
public import Minimality.OffBandT2Rows

@[expose] public section

/-!
# TailResidueRCell: narrowing `TailResidueRU47'` via `t246_cellPP` and `t246_of_letters_tie`

Under the `TailResidueRU47'` hypotheses, at any direction `b ⟂ x 4 - x 2, x 6 - x 2` with
`0 < ⟪x 1 - x 2, b⟫`:
* if `0 < ⟪F.N 5, b⟫` (`E1` strict) and `⟪F.N 7, b⟫ < 0` (`236` down), then `t246_of_letters_tie`
  together with `f046_up` and `f235_down` forces `Gen.LexAny F` or `T246CellPPTieResid F b`.
* Consequently, `TailResidueRU47'` reduces to `TailResidueRU47Cells` (either `⟪F.N 5, b⟫ ≤ 0`,
  `0 ≤ ⟪F.N 7, b⟫`, or `T246CellPPTieResid F b` at a canonical `b`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.TailResidueRCell

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.TailSplit
  Minimality.ResidueRWindow Minimality.T24.ResidueRows Minimality.Frame Minimality.T24.Corner
  Minimality.TailK2Close Minimality.TailK2Wire Minimality.TailFlipFacet Minimality.T24.Cell
  Minimality.TailLam2Split Minimality.TailR0Cells
  Minimality.ResidueRT246 Minimality.TriView246Tie Minimality.TailR0E1Pos
  Minimality.TailResidueU47Lex

/-- Residual tie patterns in the strict `PP` cell (`0 < ⟪F.N 5, b⟫ ∧ ⟪F.N 7, b⟫ < 0`):
`f046_up` rules out `⟪F.N 4, b⟫ = 0` and `f235_down` rules out `⟪F.N 6, b⟫ = 0`, leaving only
`⟪F.N 2, b⟫ < 0 ∧ ⟪F.N 3, b⟫ = 0` or `⟪F.N 2, b⟫ = 0 ∧ ¬ Tie025OK F b`. -/
def T246CellPPTieResid {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (b : ℝ³) : Prop :=
  (⟪F.N 2, b⟫ < 0 ∧ ⟪F.N 3, b⟫ = 0) ∨ (⟪F.N 2, b⟫ = 0 ∧ ¬ Tie025OK F b)

theorem cellPPTie_imp_tieResid {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {b : ℝ³}
    (h : T246CellPPTieResid F b) : T246TieResid F b := by
  rcases h with ⟨n2, z3⟩ | ⟨z2, n025⟩
  · exact Or.inl ⟨n2, Or.inl z3⟩
  · exact Or.inr ⟨z2, n025⟩

/-- Strict `PP` cell (`0 < ⟪F.N 5, b⟫ ∧ ⟪F.N 7, b⟫ < 0`) with ties allowed: either `Gen.LexAny F`
or `T246CellPPTieResid F b`. -/
theorem t246_cellPP_tie {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hT : Tail x) (hCl : ClassC x F)
    (hK : ¬ CellK2 x) (hpa : Yf x 3 0 < Yf x 4 0) (hcr : Yf x 4 2 ≤ Yf x 3 2)
    {b : ℝ³} (hb4 : ⟪x 4 - x 2, b⟫ = 0) (hb6 : ⟪x 6 - x 2, b⟫ = 0)
    (h1 : 0 < ⟪x 1 - x 2, b⟫) (f5 : 0 < ⟪F.N 5, b⟫) (f7 : ⟪F.N 7, b⟫ < 0) :
    Gen.LexAny F ∨ T246CellPPTieResid F b := by
  have C := tailCtx_of hdom hT
  have C24 := T24.chamber24_of_hole hdom
  have h := C24.cham
  have B : ResidueRWindow.Basis x := ⟨C.facts.hY0, C.facts.hY1, C.facts.hY2, C.facts.hY6⟩
  have hr1 : Yf x 3 2 < 1 := r_lt_one_of_classC hCl
  have h5n := ResidueRShape.h5_neg B h hT hK hpa hcr hr1
  have hbU := ResidueRShape.bU_pos B h hT hK hpa hcr
  have hq : 1 < Yf x 3 1 := C.hq1
  have he : 1 < Yf x 5 1 :=
    OffBandT2Rows.e_gt_one_T2 C.facts.p41 C.facts.p50 C.facts.p52 C.hA4.le (by linarith [hbU])
  obtain ⟨w0n, w1n, w2n⟩ := apex_w_neg F hdom.1 hb6 h1 f5
  obtain ⟨f0, f1⟩ := ApexBlock.e1_facings F hdom.1 hb6 h1 f5.le
  have hDc : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
    have := hCl.hD; rw [Dcls_eq C.facts] at this; exact this.le
  have hbq : Yf x 4 1 ≤ Yf x 3 1 := by
    have nc := C24.noCell.1.2.2.2.1
    have co := (NoCell24.coords_of_facts C.facts).2.1
    simp only [NoCell24.Cfg.q, NoCell24.cfgY] at nc
    change frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1
    rw [co]; exact nc
  have hH3 := ResidueRShape.H3_neg_core hpa hbq C.facts.p40 C.facts.p41
  have hAq : 0 ≤ Yf x 3 1 * (1 - Yf x 4 2) - Yf x 4 1 * (1 - Yf x 3 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hbq) (show 0 ≤ 1 - Yf x 4 2 by linarith [C.facts.p32]),
      mul_nonneg C.facts.p41.le (sub_nonneg.2 hcr)]
  have f8 : ⟪F.N 8, b⟫ < 0 := f346_down F b w0n.le w1n.le w2n hAq hDc (by linarith)
  have y4 := inner_frame1 F b 4
  have y5 := inner_frame1 F b 5
  have i3 : ⟪x 3 - x 0, b⟫ = s * ⟪x 4 - x 0, b⟫ + t * ⟪x 5 - x 0, b⟫ := by
    rw [C.hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [inner_sub_left] at y4 y5 i3
  have hb4' : ⟪x 4, b⟫ - ⟪x 2, b⟫ = 0 := by simpa [inner_sub_left] using hb4
  have hb6' : ⟪x 6, b⟫ - ⟪x 2, b⟫ = 0 := by simpa [inner_sub_left] using hb6
  have h1' : 0 < ⟪x 1, b⟫ - ⟪x 2, b⟫ := by simpa [inner_sub_left] using h1
  have ha := h.pa4
  have k0 : Yf x 4 0 * (⟪x 0, b⟫ - ⟪x 2, b⟫) =
      (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) * (⟪x 1, b⟫ - ⟪x 2, b⟫) := by
    linear_combination -y4 + hb4' - Yf x 4 2 * hb6'
  have hh0 : 0 < ⟪x 0 - x 2, b⟫ := by
    rw [inner_sub_left]
    have hs4 : 0 < Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1 := by
      have he4 := h.e4
      nlinarith [mul_pos h.po4 h.pb4, h.pb4]
    have : 0 < Yf x 4 0 * (⟪x 0, b⟫ - ⟪x 2, b⟫) := by
      rw [k0]; exact mul_pos hs4 h1'
    exact (mul_pos_iff_of_pos_left ha).1 this
  have hh0' : 0 < ⟪x 0, b⟫ - ⟪x 2, b⟫ := by simpa [inner_sub_left] using hh0
  have k5 : Yf x 4 0 * (⟪x 5, b⟫ - ⟪x 2, b⟫) =
      ((Yf x 4 1 + Yf x 4 2 - 1) * Yf x 5 0 - Yf x 4 0 * (Yf x 5 1 + Yf x 5 2 - 1)) *
        (⟪x 1, b⟫ - ⟪x 2, b⟫) := by
    linear_combination Yf x 4 0 * y5 + Yf x 5 0 * k0 + Yf x 4 0 * Yf x 5 2 * hb6'
  have hh5 : ⟪x 5 - x 2, b⟫ < 0 := by
    rw [inner_sub_left]
    have : Yf x 4 0 * (⟪x 5, b⟫ - ⟪x 2, b⟫) < 0 := by
      rw [k5]; exact mul_neg_of_neg_of_pos h5n h1'
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg ha.le hc]
  have hh5' : ⟪x 5, b⟫ - ⟪x 2, b⟫ < 0 := by simpa [inner_sub_left] using hh5
  have hh3 : ⟪x 3 - x 2, b⟫ < 0 := by
    rw [inner_sub_left]
    have hst := C.facts.hst
    have k3 : ⟪x 3, b⟫ - ⟪x 2, b⟫ =
        (1 - s - t) * (⟪x 0, b⟫ - ⟪x 2, b⟫) + t * (⟪x 5, b⟫ - ⟪x 2, b⟫) := by
      linear_combination i3 + s * hb4'
    rw [k3]
    nlinarith [mul_pos hst hh0', mul_neg_of_pos_of_neg C.ht hh5']
  rcases t246_of_letters_tie F b hb4 hb6 hh0 h1 hh3 hh5 f0 f1 f5 f7 f8 with hL | hBadT
  · exact Or.inl hL
  · rcases hBadT with hBad | hTie
    · obtain ⟨n2, hr⟩ := hBad
      have u4 := f046_up F b h w0n.le w1n.le w2n.le n2.le f7
      have d6 := f235_down F b h hq he w1n n2.le f7.le
      rcases hr with ⟨-, -, a6⟩ | ⟨-, a4, -⟩ | ⟨-, -, a6⟩ | ⟨-, a4, -⟩ | ⟨-, a4, -⟩
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
    · rcases hTie with ⟨n2, z3 | z4 | z6⟩ | ⟨z2, n025⟩
      · exact Or.inr (Or.inl ⟨n2, z3⟩)
      · have u4 := f046_up F b h w0n.le w1n.le w2n.le n2.le f7
        linarith
      · have d6 := f235_down F b h hq he w1n n2.le f7.le
        linarith
      · exact Or.inr (Or.inr ⟨z2, n025⟩)

/-- Cell-narrowed form of `TailResidueRU47'`: at any `b ⟂ x 4 - x 2, x 6 - x 2` with
`0 < ⟪x 1 - x 2, b⟫`, rule out `⟪F.N 5, b⟫ ≤ 0`, `0 ≤ ⟪F.N 7, b⟫`, and `T246CellPPTieResid F b`. -/
def TailResidueRU47Cells : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ClassC x F → ¬ Q45HalfPred F → ¬ CellK2 x →
      0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → Yf x 4 2 ≤ Yf x 3 2 → 0 ≤ Lam2 x →
      U47Open' x F → ¬ IsRupert (univ.image x) →
      ∀ (b : ℝ³), ⟪x 4 - x 2, b⟫ = 0 → ⟪x 6 - x 2, b⟫ = 0 → 0 < ⟪x 1 - x 2, b⟫ →
      (⟪F.N 5, b⟫ ≤ 0 ∨ 0 ≤ ⟪F.N 7, b⟫ ∨ T246CellPPTieResid F b) → False

theorem RU47'_of_cells (h : TailResidueRU47Cells) : TailResidueRU47' := by
  intro x F s t hdom hT hCl hQ hK hLD hpa hcr hL2 hU
  by_contra hnot
  have C := tailCtx_of hdom hT
  obtain ⟨b, hb4, hb6, h1⟩ := exists_perp246 C
  have hdisj : ⟪F.N 5, b⟫ ≤ 0 ∨ 0 ≤ ⟪F.N 7, b⟫ ∨ T246CellPPTieResid F b := by
    by_cases f5 : 0 < ⟪F.N 5, b⟫
    · by_cases f7 : ⟪F.N 7, b⟫ < 0
      · rcases t246_cellPP_tie hdom hT hCl hK hpa hcr hb4 hb6 h1 f5 f7 with hLex | hTie
        · exact False.elim (hnot (T24.EM.isRupert_of_lexAny F hLex))
        · exact Or.inr (Or.inr hTie)
      · exact Or.inr (Or.inl (not_lt.mp f7))
    · exact Or.inl (not_lt.mp f5)
  exact h x F s t hdom hT hCl hQ hK hLD hpa hcr hL2 hU hnot b hb4 hb6 h1 hdisj

end Minimality.TailResidueRCell
