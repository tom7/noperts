module

public import Minimality.G13Corner6

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13Corner7: the `V025` letter `LC025_02` / its `pi24` mirror `LC046_06` on the corner `B1LCorner6`

`LC025_02` (and, by `sym24`, `LC046_06`) fails at `V025` only through the `LC025Fail` / `LC025Tie` alternatives of
`G0c_lc025_or_fail`.  On the facet-sign family `N3 < 0, N4 > 0, N6 < 0, N7 < 0` (at `V025`) the only failure is
pattern `#11` with `N8 > 0` and `AltQuad025 (h2) (h6) (h3) (h4)`.  `Letter025 x F` is the negation of that
failure; `B1LCorner7` removes the points where `Letter025` holds at `x` or at the mirror.
-/

namespace Minimality.G13Corner7Proof

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails6 Minimality.ChainTails13
  Minimality.ViewA Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.W7Circle
  Minimality.G13Generic Minimality.G13Kill Minimality.G13Assembly2 Minimality.G13Tie Minimality.G13Q
  Minimality.RimCell Minimality.Circle012Lex Minimality.RimBridge24 Minimality.RimBridge Minimality.ViewP
  Minimality.EdgeOrient24 Minimality.G13TieProof Minimality.G13TieCProof Minimality.G13NoAlt
  Minimality.G13CornerProof Minimality.HeadAltitude Minimality.T24.ResidueRows Minimality.G13FinalProof
  Minimality.BoxV012Proof Minimality.G13Corner3Proof Minimality.G13Corner4Proof Minimality.W7Mid
  Minimality.Gen Minimality.G13Corner5Proof
  Minimality.G13Corner6Proof Minimality.FootView012b Minimality.FootView025 Minimality.T24.Kenobi

variable {x : Fin 7 → ℝ³}

/-! ### 1. The `V025` letter -/

/-- **`Letter025`**: facings `N3 < 0, N4 > 0, N6 < 0, N7 < 0` and `N1, N5 > 0` at `V025`, no tie, and either
`N8 < 0` or (`N8 > 0` and not the alternating quad `(h2, h6, h3, h4)`). -/
def Letter025 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 3, V025 x⟫ < 0 ∧ 0 < ⟪F.N 4, V025 x⟫ ∧ ⟪F.N 6, V025 x⟫ < 0 ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
  0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧ ¬ LC025Tie x F ∧
  (⟪F.N 8, V025 x⟫ < 0 ∨
    (0 < ⟪F.N 8, V025 x⟫ ∧ ¬ AltQuad025 (h025 x 2) (h025 x 6) (h025 x 3) (h025 x 4)))

/-- On the family above, `LC025Fail` is exactly pattern `#11` (`N8 > 0`, `AltQuad025 (h2,h6,h3,h4)`). -/
theorem letter025_not_fail {F : S0xFac 9 s0x_S24 x} (hL : Letter025 x F) : ¬ LC025Fail x F := by
  obtain ⟨h3, h4, h6, h7, -, -, -, h8⟩ := hL
  intro hf
  unfold LC025Fail at hf
  simp only at hf
  rcases hf with h | h | h | h | h | h | h | h | h
  all_goals first
    | (exfalso; linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1])
    | (rcases h8 with h8 | ⟨h8, hn⟩
       · exact absurd h.2.2.2.2.1 (not_lt.2 h8.le)
       · exact hn h.2.2.2.2.2)

/-- **`LetterOK`**: the general form of the letter `LC025_02` at `V025`: `N1, N5 > 0`, no tie, no failure pattern. -/
def LetterOK (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧ ¬ LC025Tie x F ∧ ¬ LC025Fail x F

theorem letterOK_of_letter025 {F : S0xFac 9 s0x_S24 x} (hL : Letter025 x F) : LetterOK x F :=
  ⟨hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, letter025_not_fail hL⟩

/-- **The letter closes.**  `LetterOK` at a core-rest point makes the point Rupert
(`G0c_lc025_or_fail`: `LCTriAny`, `LexAny` excluded, failure and tie by hypothesis). -/
theorem rupert_of_letterOK {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL : LetterOK x F) : IsRupert (univ.image x) := by
  have hFC := noFC hCR
  obtain ⟨hO, -, -, -, hs, ht, hx3, -⟩ := hCR
  obtain ⟨hf1, hf5, hT, hnf⟩ := hL
  rcases G0c_lc025_or_fail hO hs ht hx3 hFC hf1 hf5 with h | h | h | h
  · exact isRupert_of_LCTriAny F h
  · exact T24.RCell.lexAny_isRupert F h
  · exact absurd h hnf
  · exact absurd h hT

theorem rupert_of_letter025 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL : Letter025 x F) : IsRupert (univ.image x) :=
  rupert_of_letterOK hCR (letterOK_of_letter025 hL)

/-! ### 2. The corner `B1LCorner7` and the assembly -/

/-- **`B1LCorner7`**: `B1LCorner6` minus the points where `LetterOK` holds at `x` (letter `LC025_02`)
or at the mirror `(x ∘ pi24, sym24 F)` (letter `LC046_06`). -/
def B1LCorner7 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  B1LCorner6 x F ∧ ¬ LetterOK x F ∧ ¬ LetterOK (x ∘ pi24) (sym24 F)

theorem b1l_closed7 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL1b : BoxL1b x F) (hc : ¬ B1LCorner7 x F) : IsRupert (univ.image x) := by
  by_contra hR
  have h6 : B1LCorner6 x F := by
    by_contra h
    exact hR (b1l_closed6 F hCR hL1b h)
  refine hc ⟨h6, fun L => hR (rupert_of_letterOK hCR L), fun L => hR ?_⟩
  exact isRupert_of_comp_pi24 (rupert_of_letterOK (coreRest_mirror hCR hR) L)

/-- **Open corner (left).** -/
def G13TieB1L_open7 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxL1b x F → (H3_num x ≤ 0 ∨ H4_num x ≤ 0) → LC012Tie x F → B1LCorner7 x F →
    G13b1 (x ∘ pi24) (sym24 F)

/-- **Open corner (right, mirror).** -/
def G13TieB1R_open7 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxR1b x F → (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0) →
    LC012Tie (x ∘ pi24) (sym24 F) → B1LCorner7 (x ∘ pi24) (sym24 F) → G13b1 x F

theorem open6_of_open7L (h : G13TieB1L_open7) : G13TieB1L_open6 := by
  intro x F s t hh hbox hH ht hc6
  by_cases hc : B1LCorner7 x F
  · exact h x F s t hh hbox hH ht hc
  · exact (hh.1.2.2.2.2.2.2.2 (Or.inl (b1l_closed7 F hh.1 hbox hc))).elim

theorem open6_of_open7R (h : G13TieB1R_open7) : G13TieB1R_open6 := by
  intro x F s t hh hbox hH ht hc6
  by_cases hc : B1LCorner7 (x ∘ pi24) (sym24 F)
  · exact h x F s t hh hbox hH ht hc
  · have hR : ¬ IsRupert (univ.image x) := fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)
    exact (hR (isRupert_of_comp_pi24 (b1l_closed7 (sym24 F) (coreRest_mirror hh.1 hR) hbox hc))).elim

/-- **Assembly 11.**  `ChainTailG13_leaf2` from the two corner Props of `B1LCorner7`. -/
theorem chainTailG13_leaf2_of_props11 (hL : G13TieB1L_open7) (hR : G13TieB1R_open7) :
    ChainTailG13_leaf2 :=
  chainTailG13_leaf2_of_props10 (open6_of_open7L hL) (open6_of_open7R hR)

end Minimality.G13Corner7Proof
