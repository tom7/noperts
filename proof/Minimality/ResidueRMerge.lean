module

public import Minimality.ResidueRT146c
public import Minimality.TailQ45Rewire

@[expose] public section

/-!
# ResidueRMerge: merging `TailQ45ResR` into Piece 2 (`TailResidueRAll`)

Direct audit of `TailResidueU47Lex.u47_lex`, `TailResidueRCell.t246_cellPP_tie`, and
`ResidueRT146c.RU47Cells_of_2` shows that `¬ Q45HalfPred F` is never used anywhere in
the Piece 2 chain. Dropping `¬ Q45HalfPred F` from `ResidueRT146c.TailResidueRU47Cells2`
yields a single residual `TailResidueRAll` that implies both `TailResidueRU47Cells2`
and `TailQ45Rewire.TailQ45ResR`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.ResidueRMerge

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24
  Minimality.TailK2Close Minimality.TailK2Wire Minimality.TailSplit
  Minimality.ResidueRWindow Minimality.T24.ResidueRows Minimality.RimCell
  Minimality.Frame Minimality.ResidueRT246 Minimality.TriView246
  Minimality.TriView246Tie Minimality.TriView146 Minimality.ResidueRT146b
  Minimality.ResidueRT146c Minimality.TailLam2Split Minimality.T24.Cell
  Minimality.TailR0E1Pos Minimality.TailResidueU47Lex Minimality.TailResidueRCell
  Minimality.T24.Corner Minimality.TailFlipFacet Minimality.TailQ45Rewire

/-- Unified Piece-2 + Q45-residue-R target: `TailResidueRU47Cells2` without `¬ Q45HalfPred F`. -/
def TailResidueRAll : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ClassC x F → ¬ CellK2 x →
      0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → Yf x 4 2 ≤ Yf x 3 2 → 0 ≤ Lam2 x →
      U47Open' x F → ¬ IsRupert (univ.image x) →
      ∀ (b246 b146 : ℝ³),
        ⟪x 4 - x 2, b246⟫ = 0 → ⟪x 6 - x 2, b246⟫ = 0 → 0 < ⟪x 1 - x 2, b246⟫ →
        ⟪x 4 - x 1, b146⟫ = 0 → ⟪x 6 - x 1, b146⟫ = 0 → 0 < ⟪x 0 - x 1, b146⟫ →
        (Phi x (omega3 x) (omega4 x) < 0 ∨
          RZ05 x (omega3 x) (omega4 x) ≤ 0 ∨
          RZ06 x (omega3 x) (omega4 x) ≤ 0 ∨
          1 ≤ Yf x 3 2 ∨
          0 ≤ Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1 ∨
          0 < ⟪F.N 4, b146⟫ ∨
          T146Tie436 F b146 ∨
          0 ≤ ⟪F.N 7, b246⟫ ∨
          T246CellPPTieResid F b246) → False

/-- `TailResidueRAll` implies `ResidueRT146c.TailResidueRU47Cells2`. -/
theorem RU47Cells2_of_all (h : TailResidueRAll) : TailResidueRU47Cells2 := by
  intro x F s t hdom hT hCl _hQ hK hLD hpa hcr hL2 hU hnot b246 b146 hb4 hb6 h1 hb14 hb16 h0 hdisj
  exact h x F s t hdom hT hCl hK hLD hpa hcr hL2 hU hnot b246 b146 hb4 hb6 h1 hb14 hb16 h0 hdisj

/-- `TailResidueRAll` implies `TailQ45Rewire.TailQ45ResR`. -/
theorem Q45ResR_of_all (h : TailResidueRAll) : TailQ45ResR := by
  intro x F s t hdom hT hCl _hQ hK hLD hpa hcr hL2
  by_contra hnot
  have hU : U47Open' x F := u47_lex hdom hT hLD hnot
  have C := tailCtx_of hdom hT
  obtain ⟨b246, hb4, hb6, h1⟩ := exists_perp246 C
  obtain ⟨b146, hb14, hb16, h0⟩ := exists_perp146 C
  apply h x F s t hdom hT hCl hK hLD hpa hcr hL2 hU hnot b246 b146 hb4 hb6 h1 hb14 hb16 h0
  by_cases f5 : 0 < ⟪F.N 5, b246⟫
  · by_cases f7 : ⟪F.N 7, b246⟫ < 0
    · rcases t246_cellPP_tie hdom hT hCl hK hpa hcr hb4 hb6 h1 f5 f7 with hLex | hTie
      · exact False.elim (hnot (T24.EM.isRupert_of_lexAny F hLex))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hTie)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (not_lt.mp f7))))))))
  · push Not at f5
    by_cases hPhi : Phi x (omega3 x) (omega4 x) < 0
    · exact Or.inl hPhi
    by_cases hRZ5 : RZ05 x (omega3 x) (omega4 x) ≤ 0
    · exact Or.inr (Or.inl hRZ5)
    by_cases hRZ6 : RZ06 x (omega3 x) (omega4 x) ≤ 0
    · exact Or.inr (Or.inr (Or.inl hRZ6))
    by_cases hr1 : 1 ≤ Yf x 3 2
    · exact Or.inr (Or.inr (Or.inr (Or.inl hr1)))
    by_cases hH5 : 0 ≤ Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hH5))))
    by_cases hf4 : 0 < ⟪F.N 4, b146⟫
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf4)))))
    by_cases hnt : T146Tie436 F b146
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hnt))))))
    push Not at hPhi hRZ5 hRZ6 hr1 hH5 hf4
    have C24 := T24.chamber24_of_hole hdom
    have hc1 : Yf x 4 2 < 1 := lt_of_le_of_lt hcr hr1
    have hXE1 : 0 ≤ X_E1 x := X_E1_nonneg_of_T246 F hb4 hb6 h1 f5
    have B : ResidueRWindow.Basis x := ⟨C.facts.hY0, C.facts.hY1, C.facts.hY2, C.facts.hY6⟩
    have hbU := ResidueRShape.bU_pos B C24.cham hT hK hpa hcr
    have hw1 : wv1 x b146 < 0 :=
      a296_thm2 F hdom.1 C24.cham hXE1 hRZ5 hRZ6 hH5 hbU hPhi hc1 hb14 hb16 h0
    have hn5 : ⟪F.N 5, b146⟫ < 0 :=
      TriView146.t146_n5_neg F hdom.1 hc1 hb14 hb16 h0 hb4 hb6 h1 f5
    have hw0 : 0 < wv0 x b146 := (wv0_pos_iff_f126_neg F b146).2 hn5
    have hD : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
      have := hCl.hD; rw [Dcls_eq C.facts] at this; exact this.le
    have hLex := t146_close_of_n4_nonpos F hdom hT C hK hpa hcr hr1 hD hXE1 hb14 hb16 h0 hw0 hw1 hf4 hnt
    exact False.elim (hnot (T24.EM.isRupert_of_lexAny F hLex))

end Minimality.ResidueRMerge
