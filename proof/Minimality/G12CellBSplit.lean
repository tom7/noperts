module

public import Minimality.G12CellASplit
public import Minimality.G11bCells2

@[expose] public section

/-!
# G12CellBSplit: G12 cell B and `G11bResTie` as splits into fact lists

(1) Cell B: the same letter `A1 = f8(4,6,3)` as cell A closes all 122 cell-B points (HT308); the fact list is
`A1Facts` of `G12CellASplit` verbatim, `resA1_of_facts` closes.
(2) `G11bResTie`: main letter `T2 = f2(0,2,5)` (chord 0-2, apex 5, view `m = footVec (x 0) (x 2) (x 5)`, tree sign;
Hydrogen's signs are minus the tree's), fallback `f2(2,5,0)` (`A2Facts` of cell A, plus `T2bExtra` for `N8 > 0`).
Automatic for `0 < lam < 1`: `N0 > 0` (chord facet), `N3, N6 < 0` (apex facets), `N2 = 0`, `z0 = z2`.
Free signs kept as facts: `N1, N4, N5 > 0`, `N7 < 0`, `N8 != 0` (SAMPLED: HT308, 120 points; no exact local sample).
-/

namespace Minimality.G12CellBSplit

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

/-! ### (1) Cell B -/

/-- **Cell B, split form**: letter `A1 = f8(4,6,3)` with `A1Facts` (SAMPLED: HT308, 122 cell-B points,
`lam in [0.135, 0.392]`; `N1 > 0`, `N5 > 0` hold on the whole set, `N0, N2` mixed). -/
def G12CellB_split : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → omega3 x ≤ 1 → 0 < H3_num (x ∘ pi24) →
    (0 < footLam (x 4) (x 6) (x 3) ∧ footLam (x 4) (x 6) (x 3) < 1 ∧ A1Facts F s)

theorem g12CellB_of_split (h : G12CellB_split) : G12RemCellB := by
  intro x F s τ hG h1 h2 ho hH
  obtain ⟨l0, l1, hf⟩ := h x F s τ hG h1 h2 ho hH
  exact rupert_of_resA1 (resA1_of_facts hG.1 l0 l1 hf)

/-! ### (2) `G11bResTie`, main letter `f2(0,2,5)` -/

noncomputable def t2z (x : Fin 7 → ℝ³) (i : Fin 7) : ℝ := ⟪x i, footVec (x 0) (x 2) (x 5)⟫
noncomputable def t2d {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : ℝ :=
  ⟪F.N t, footVec (x 0) (x 2) (x 5)⟫

def rimT2_1 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
theorem injT2_1 : Function.Injective rimT2_1 := by decide
def rimT2_2 : ZMod 5 → Fin 7 := ![0, 2, 6, 3, 4]
theorem injT2_2 : Function.Injective rimT2_2 := by decide

theorem case_mkT2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {N : ℕ} [NeZero N] {r : ZMod (N + 1) → Fin 7}
    (W : Finset (Fin 9)) (hW : W ⊆ {1, 4, 5, 7, 8})
    (hcyc : S0xCycUD s0x_S24 r ({0} ∪ W) (Finset.univ \ ({0} ∪ W)))
    (hpos : ∀ t ∈ W, 0 < t2d F t) (hneg : ∀ t ∈ ({1, 4, 5, 7, 8} : Finset (Fin 9)), t ∉ W → t2d F t < 0)
    (hu : IsCyclicUnimodal (skipAt (fun i => t2z x (r i)) 0)) :
    CaseRes F 0 2 5 {0} {1, 4, 5, 7, 8} (N := N) r :=
  ⟨W, hW, hcyc, hpos, hneg, hu⟩

/-- Residual facts of the main letter `T2 = f2(0,2,5)` (tree sign), given `0 < lam < 1`. -/
def T2Facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < t2d F 1 ∧ 0 < t2d F 4 ∧ 0 < t2d F 5 ∧ t2d F 7 < 0 ∧ t2d F 8 ≠ 0 ∧
  t2z x 2 ≠ t2z x 6 ∧ t2z x 2 ≠ t2z x 4 ∧ t2z x 6 ≠ t2z x 4 ∧
  (0 < t2d F 8 → IsCyclicUnimodal (skipAt (fun i => t2z x (rimT2_2 i)) 0))

def ResT2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < footLam (x 0) (x 2) (x 5) ∧ footLam (x 0) (x 2) (x 5) < 1 ∧
   (CaseRes F 0 2 5 {0} {1, 4, 5, 7, 8} (N := 3) rimT2_1 ∨
    CaseRes F 0 2 5 {0} {1, 4, 5, 7, 8} (N := 4) rimT2_2)

theorem lcRows_of_resT2 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : ResT2 F) :
    LCRows F 2 0 2 5 := by
  obtain ⟨h0, h1, h⟩ := h
  rcases h with h | h
  · exact lcRows_of_caseRes F (f := 2) (g := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {0}) (AN := {3, 6}) (Fr := {1, 4, 5, 7, 8}) (by decide) (by decide) (by decide) h0 h1 (N := 3)
      (by norm_num) injT2_1 (by decide) (by decide) (by decide) h
  · exact lcRows_of_caseRes F (f := 2) (g := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {0}) (AN := {3, 6}) (Fr := {1, 4, 5, 7, 8}) (by decide) (by decide) (by decide) h0 h1 (N := 4)
      (by norm_num) injT2_2 (by decide) (by decide) (by decide) h

theorem resT2_of_facts {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (h0 : 0 < footLam (x 0) (x 2) (x 5)) (h1 : footLam (x 0) (x 2) (x 5) < 1) (hf : T2Facts F) :
    ResT2 F := by
  obtain ⟨d1, d4, d5, d7, n8, z26, z24, z64, hU⟩ := hf
  refine ⟨h0, h1, ?_⟩
  rcases lt_or_gt_of_ne n8 with d8 | d8
  · exact Or.inl (case_mkT2 F (N := 3) {1, 4, 5} (by decide) (by decide) (by simp [*]) (by simp [*])
      (uni3 _ z26 z24 z64))
  · exact Or.inr (case_mkT2 F (N := 4) {1, 4, 5, 8} (by decide) (by decide) (by simp [*]) (by simp [*])
      (hU d8))

/-! ### Fallback letter `f2(2,5,0)` with `N8 > 0` -/

def rimT2b_3 : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
theorem injT2b_3 : Function.Injective rimT2b_3 := by decide
def rimT2b_4 : ZMod 6 → Fin 7 := ![2, 5, 3, 4, 6, 1]
theorem injT2b_4 : Function.Injective rimT2b_4 := by decide

/-- The part of the fallback letter beyond `A2Facts`: `N8 > 0` (rims `2-5-3-4-6`, `2-5-3-4-6-1`). -/
def T2bExtra {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < footLam (x 2) (x 5) (x 0) ∧ footLam (x 2) (x 5) (x 0) < 1 ∧
  0 < a2d F 7 ∧ 0 < a2d F 8 ∧ a2d F 5 ≠ 0 ∧
  (a2d F 5 < 0 → IsCyclicUnimodal (skipAt (fun i => a2z x (rimT2b_3 i)) 0)) ∧
  (0 < a2d F 5 → IsCyclicUnimodal (skipAt (fun i => a2z x (rimT2b_4 i)) 0))

/-- Fallback facts of `G11bResTie`: `A2Facts` (`N8 < 0`) or `T2bExtra` (`N8 > 0`). -/
def T2bFacts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := A2Facts F ∨ T2bExtra F

theorem lcRows_of_t2bExtra {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : T2bExtra F) :
    LCRows F 2 2 5 0 := by
  obtain ⟨h0, h1, n7, n8, n5, hA, hB⟩ := h
  rcases lt_or_gt_of_ne n5 with d5 | d5
  · exact lcRows_of_caseRes F (f := 2) (g := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {6}) (AN := {0, 1, 3, 4}) (Fr := {5, 7, 8}) (by decide) (by decide) (by decide) h0 h1 (N := 4)
      (by norm_num) injT2b_3 (by decide) (by decide) (by decide)
      (case_mkA2 F (N := 4) {7, 8} (by decide) (by decide) (by simp [*]) (by simp [*]) (hA d5))
  · exact lcRows_of_caseRes F (f := 2) (g := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {6}) (AN := {0, 1, 3, 4}) (Fr := {5, 7, 8}) (by decide) (by decide) (by decide) h0 h1 (N := 5)
      (by norm_num) injT2b_4 (by decide) (by decide) (by decide)
      (case_mkA2 F (N := 5) {5, 7, 8} (by decide) (by decide) (by simp [*]) (by simp [*]) (hB d5))

/-- **`G11bResTie`, split form.**  Main letter `f2(0,2,5)` (`0 < lam < 1` and `T2Facts`) or the fallback
`f2(2,5,0)`.  SAMPLED (HT308, exact, 120 points): main on 109 (`lam` in `(0,1)` on 119), fallback on the other 11.
The hypothesis `G11bBase` does not include `¬ LCTriAny`, so `LCTriAny F` is a third disjunct: the 12-14 superset walk (w727/g11bwalk, tie `z5 = z3`) found 11821 exact points where the two
fact lists fail, all closed by an `LCTri` letter (`f6(2,5,3)` on the 66 checked). -/
def G11bResTie_split : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), G11bBase x F → t4 x ≤ t6 x →
    0 < ⟪F.N 3, w7 x (t4 x)⟫ → ¬ S1G11b x → LexFail x →
    (0 < footLam (x 0) (x 2) (x 5) ∧ footLam (x 0) (x 2) (x 5) < 1 ∧ T2Facts F) ∨ T2bFacts F ∨ LCTriAny F

theorem g11bResTie_of_split (h : G11bResTie_split) : G11bResTie := by
  intro x F hB h46 hN hS hL
  rcases h x F hB h46 hN hS hL with ⟨l0, l1, hf⟩ | (hf | hf) | hf
  · exact isRupert_of_LCRows F (by decide) (by decide) (by decide)
      (lcRows_of_resT2 (resT2_of_facts l0 l1 hf))
  · exact rupert_of_resA2 (resA2_of_facts hf)
  · exact isRupert_of_LCRows F (by decide) (by decide) (by decide) (lcRows_of_t2bExtra hf)
  · exact isRupert_of_LCTriAny F hf

end Minimality.G12CellBSplit
