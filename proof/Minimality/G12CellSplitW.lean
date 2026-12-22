module

public import Minimality.G12A1Tie
public import Minimality.G12CellASplit
public import Minimality.ChainTails12
public import Minimality.G10Core3
public import Minimality.G10DUWire
public import Minimality.G12CellBSplit

@[expose] public section

/-!
# G12CellSplitW: G12 cells A and B with the tie-free A1 fact list `A1FactsW`

`G12CellA_splitW` / `G12CellB_splitW` are `G12CellA_split` / `G12CellB_split` with `A1Facts` replaced by the weaker
`G12A1Tie.A1FactsW` (no `a1d ≠ 0` exclusions; ties closed by a lex view).  Each is implied by the old form.
-/

namespace Minimality.G12CellSplitW

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2
  Minimality.G10Core3 Minimality.G11bCells Minimality.G11bCells2 Minimality.G13Letter635 Minimality.G11bT3Letter
  Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.ChainTails13
  Minimality.G13Assembly2 Minimality.G13Corner7Proof Minimality.G12CellLetters Minimality.LongestEdge Minimality.TailR0Cells
open Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.T24.ChamberAssembly
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
open Minimality.ChainTails Minimality.ChainTails2 Minimality.ChainTails3 Minimality.ChainTails4
open Minimality.ChainTails5 Minimality.ChainTails6 Minimality.ChainTails7 Minimality.ChainTails8
open Minimality.ChainTails10 Minimality.ChainTails12
open Minimality.MuReciprocal Minimality.ChainTails9
open Minimality.RimBridge24
open Minimality.G11bT3Small Minimality.G12CellCSplit Minimality.G12CellASplit Minimality.G12CellLetters Minimality.G11bT3Letter
open Minimality.G12A1Tie

/-- Cell A with `A1FactsW`. -/
def G12CellA_splitW : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → 1 < omega3 x →
    (0 < footLam (x 4) (x 6) (x 3) ∧ footLam (x 4) (x 6) (x 3) < 1 ∧ A1FactsW F s) ∨ A2Facts F ∨ A3Facts F

/-- Cell B with `A1FactsW`. -/
def G12CellB_splitW : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → omega3 x ≤ 1 → 0 < H3_num (x ∘ pi24) →
    (0 < footLam (x 4) (x 6) (x 3) ∧ footLam (x 4) (x 6) (x 3) < 1 ∧ A1FactsW F s)

theorem g12CellA_splitW_of_split (h : G12CellA_split) : G12CellA_splitW := by
  intro x F s τ hG h1 h2 ho
  rcases h x F s τ hG h1 h2 ho with ⟨l0, l1, hf⟩ | hf | hf
  · exact Or.inl ⟨l0, l1, a1FactsW_of_a1Facts hf⟩
  · exact Or.inr (Or.inl hf)
  · exact Or.inr (Or.inr hf)

theorem g12CellB_splitW_of_split (h : Minimality.G12CellBSplit.G12CellB_split) : G12CellB_splitW := by
  intro x F s τ hG h1 h2 ho hH
  obtain ⟨l0, l1, hf⟩ := h x F s τ hG h1 h2 ho hH
  exact ⟨l0, l1, a1FactsW_of_a1Facts hf⟩

theorem g12CellA_of_splitW (h : G12CellA_splitW) : G12RemCellA := by
  intro x F s τ hG h1 h2 ho
  rcases h x F s τ hG h1 h2 ho with ⟨l0, l1, hf⟩ | hf | hf
  · exact rupert_of_A1FactsW hG.1 l0 l1 hf
  · exact rupert_of_resA2 (resA2_of_facts hf)
  · exact rupert_of_resA3 (resA3_of_facts hf)

theorem g12CellB_of_splitW (h : G12CellB_splitW) : G12RemCellB := by
  intro x F s τ hG h1 h2 ho hH
  obtain ⟨l0, l1, hf⟩ := h x F s τ hG h1 h2 ho hH
  exact rupert_of_A1FactsW hG.1 l0 l1 hf

end Minimality.G12CellSplitW
