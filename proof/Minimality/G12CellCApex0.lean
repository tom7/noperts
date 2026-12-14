module

public import Minimality.G12CellCSmall
public import Minimality.Apex0Letters

@[expose] public section

/-!
# G12CellCApex0: G12 cell C with the apex-0 letters f4(4,6,0) and f2(2,5,0) as further disjuncts

An adversarial walk found 39479 exact superset points (¬LCTriAny dropped) where `G12CellC_split'`'s disjuncts fail;
Hydrogen HT316: `f4(4,6,0)` closes every such point with its foot inside (857 exact points; the rest has `lam <= 0`
and is closed by `f2(2,5,0)` and others).  `G12CellC_split3` adds `f4(4,6,0)` and `f2(2,5,0)` (`Apex0Letters`), so it
is weaker than `G12CellC_split'`.
-/

namespace Minimality.G12CellCApex0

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
open Minimality.G12CellCSplit Minimality.G12CellCSmall Minimality.Apex0Letters

/-- Cell C, third form: `f4(4,6,0)` or `f2(2,5,0)` with foot inside and its rim residue, or the old split. -/
def G12CellC_split3 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → omega3 x ≤ 1 → H3_num (x ∘ pi24) ≤ 0 →
    (0 < footLam (x 4) (x 6) (x 0) ∧ footLam (x 4) (x 6) (x 0) < 1 ∧ Res460 F) ∨
    (0 < footLam (x 2) (x 5) (x 0) ∧ footLam (x 2) (x 5) (x 0) < 1 ∧ Res250 F) ∨
    (0 < footLam (x 3) (x 6) (x 2) ∧ (1 < Yf x 3 2 → footLam (x 3) (x 6) (x 2) < 1) ∧ C1Facts x F) ∨
      C2Facts' x F

theorem g12CellC_split3_of_old (h : G12CellC_split') : G12CellC_split3 :=
  fun x F s τ hG h1 h2 ho hH => Or.inr (Or.inr (h x F s τ hG h1 h2 ho hH))

theorem g12CellC_of_split3 (h : G12CellC_split3) : G12RemCellC := by
  intro x F s τ hG h1 h2 ho hH
  obtain ⟨_, _, _, _, hs, ht, hx3, _⟩ := hG.1
  have hC := chamber24_of_hole hG.1
  rcases h x F s τ hG h1 h2 ho hH with ⟨a0, a1, hr⟩ | ⟨a0, a1, hr⟩ | ⟨hl, hlt, n1, n3, n4, z53, z30, z40⟩ | hc
  · exact rupert_f4_460_of_core hG.1 a0 a1 hr
  · exact rupert_f2_250_of_core hG.1 a0 a1 hr
  · have hlt' : footLam (x 3) (x 6) (x 2) < 1 := by
      by_cases hw : Yf x 3 2 ≤ 1
      · exact lam1_lt_one F hG.1.1 hC hG.2.2.1.2 hw
      · exact hlt (not_le.1 hw)
    exact rupert_of_resC1 (resC1_of_facts hs ht.le hC.hst hx3 hl hlt' n1 n3 n4 z53 z30 z40)
  · exact rupert_of_resC2 (resC2_of_facts' hG.1.1 hC hc)

end Minimality.G12CellCApex0
