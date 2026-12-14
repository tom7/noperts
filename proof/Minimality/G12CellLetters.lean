module

public import Minimality.G11bT3Letter
public import Minimality.G12Letter

@[expose] public section

/-!
# G12CellLetters: the three G12 residue cells reduced to level-chord letter residues

Same scheme as `G11bT3Letter` (letter `fF(a,b,c)`: facet `F`, chord `a-b`, apex `c`, view = foot of `c` on `ab`).
Cell A: `f8(4,6,3)`, `f2(2,5,0)`, `f4(0,4,6)`.  Cell B: `f6(2,3,5)`.  Cell C: `f7(3,6,2)`, `f8(3,4,6)`.
Rims are those of the HT300 census.  Residue Props `G12CellX_res`; `g12Rem_of_res` wires them to `G12Rem`.
-/

namespace Minimality.G12CellLetters


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2
  Minimality.G10Core3 Minimality.G11bCells Minimality.G11bCells2 Minimality.G13Letter635 Minimality.G11bT3Letter Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.ChainTails13 Minimality.G13Assembly2 Minimality.G13Corner7Proof
open Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.T24.ChamberAssembly
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
open Minimality.ChainTails Minimality.ChainTails2 Minimality.ChainTails3 Minimality.ChainTails4
open Minimality.ChainTails5 Minimality.ChainTails6 Minimality.ChainTails7 Minimality.ChainTails8
open Minimality.ChainTails10 Minimality.ChainTails12
open Minimality.MuReciprocal Minimality.ChainTails9
open Minimality.RimBridge24

/-! ### Letter A1: `f8 a4 b6 c3` -/

def rimA1_1 : ZMod 4 → Fin 7 := ![4, 6, 1, 0]
theorem injA1_1 : Function.Injective rimA1_1 := by decide
def rimA1_2 : ZMod 4 → Fin 7 := ![4, 6, 2, 0]
theorem injA1_2 : Function.Injective rimA1_2 := by decide
def rimA1_3 : ZMod 5 → Fin 7 := ![4, 6, 1, 2, 0]
theorem injA1_3 : Function.Injective rimA1_3 := by decide
def rimA1_4 : ZMod 5 → Fin 7 := ![4, 6, 2, 1, 0]
theorem injA1_4 : Function.Injective rimA1_4 := by decide
def rimA1_5 : ZMod 5 → Fin 7 := ![4, 6, 2, 5, 0]
theorem injA1_5 : Function.Injective rimA1_5 := by decide

def ResA1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < footLam (x 4) (x 6) (x 3) ∧ footLam (x 4) (x 6) (x 3) < 1 ∧
   (CaseRes F 4 6 3 {4} {0, 1, 2, 5} (N := 3) rimA1_1 ∨
    CaseRes F 4 6 3 {4} {0, 1, 2, 5} (N := 3) rimA1_2 ∨
    CaseRes F 4 6 3 {4} {0, 1, 2, 5} (N := 4) rimA1_3 ∨
    CaseRes F 4 6 3 {4} {0, 1, 2, 5} (N := 4) rimA1_4 ∨
    CaseRes F 4 6 3 {4} {0, 1, 2, 5} (N := 4) rimA1_5)

theorem lcRows_of_resA1 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : ResA1 F) :
    LCRows F 8 4 6 3 := by
  obtain ⟨h0, h1, h⟩ := h
  rcases h with h | h | h | h | h
  · exact lcRows_of_caseRes F (f := 8) (g := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {4}) (AN := {3, 6, 7}) (Fr := {0, 1, 2, 5}) (by decide) (by decide) (by decide) h0 h1 (N := 3) (by norm_num)
      injA1_1 (by decide) (by decide) (by decide) h
  · exact lcRows_of_caseRes F (f := 8) (g := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {4}) (AN := {3, 6, 7}) (Fr := {0, 1, 2, 5}) (by decide) (by decide) (by decide) h0 h1 (N := 3) (by norm_num)
      injA1_2 (by decide) (by decide) (by decide) h
  · exact lcRows_of_caseRes F (f := 8) (g := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {4}) (AN := {3, 6, 7}) (Fr := {0, 1, 2, 5}) (by decide) (by decide) (by decide) h0 h1 (N := 4) (by norm_num)
      injA1_3 (by decide) (by decide) (by decide) h
  · exact lcRows_of_caseRes F (f := 8) (g := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {4}) (AN := {3, 6, 7}) (Fr := {0, 1, 2, 5}) (by decide) (by decide) (by decide) h0 h1 (N := 4) (by norm_num)
      injA1_4 (by decide) (by decide) (by decide) h
  · exact lcRows_of_caseRes F (f := 8) (g := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {4}) (AN := {3, 6, 7}) (Fr := {0, 1, 2, 5}) (by decide) (by decide) (by decide) h0 h1 (N := 4) (by norm_num)
      injA1_5 (by decide) (by decide) (by decide) h

theorem rupert_of_resA1 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : ResA1 F) : IsRupert (univ.image x) :=
  isRupert_of_LCRows F (by decide) (by decide) (by decide) (lcRows_of_resA1 h)

/-! ### Letter A2: `f2 a2 b5 c0` -/

def rimA2_1 : ZMod 4 → Fin 7 := ![2, 5, 3, 6]
theorem injA2_1 : Function.Injective rimA2_1 := by decide
def rimA2_2 : ZMod 5 → Fin 7 := ![2, 5, 3, 6, 1]
theorem injA2_2 : Function.Injective rimA2_2 := by decide

def ResA2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < footLam (x 2) (x 5) (x 0) ∧ footLam (x 2) (x 5) (x 0) < 1 ∧
   (CaseRes F 2 5 0 {6} {5, 7, 8} (N := 3) rimA2_1 ∨
    CaseRes F 2 5 0 {6} {5, 7, 8} (N := 4) rimA2_2)

theorem lcRows_of_resA2 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : ResA2 F) :
    LCRows F 2 2 5 0 := by
  obtain ⟨h0, h1, h⟩ := h
  rcases h with h | h
  · exact lcRows_of_caseRes F (f := 2) (g := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {6}) (AN := {0, 1, 3, 4}) (Fr := {5, 7, 8}) (by decide) (by decide) (by decide) h0 h1 (N := 3) (by norm_num)
      injA2_1 (by decide) (by decide) (by decide) h
  · exact lcRows_of_caseRes F (f := 2) (g := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {6}) (AN := {0, 1, 3, 4}) (Fr := {5, 7, 8}) (by decide) (by decide) (by decide) h0 h1 (N := 4) (by norm_num)
      injA2_2 (by decide) (by decide) (by decide) h

theorem rupert_of_resA2 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : ResA2 F) : IsRupert (univ.image x) :=
  isRupert_of_LCRows F (by decide) (by decide) (by decide) (lcRows_of_resA2 h)

/-! ### Letter A3: `f4 a0 b4 c6` -/

def rimA3_1 : ZMod 5 → Fin 7 := ![0, 4, 3, 2, 1]
theorem injA3_1 : Function.Injective rimA3_1 := by decide
def rimA3_2 : ZMod 6 → Fin 7 := ![0, 4, 3, 5, 2, 1]
theorem injA3_2 : Function.Injective rimA3_2 := by decide

def ResA3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < footLam (x 0) (x 4) (x 6) ∧ footLam (x 0) (x 4) (x 6) < 1 ∧
   (CaseRes F 0 4 6 {3} {0, 2, 6} (N := 4) rimA3_1 ∨
    CaseRes F 0 4 6 {3} {0, 2, 6} (N := 5) rimA3_2)

theorem lcRows_of_resA3 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : ResA3 F) :
    LCRows F 4 0 4 6 := by
  obtain ⟨h0, h1, h⟩ := h
  rcases h with h | h
  · exact lcRows_of_caseRes F (f := 4) (g := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {3}) (AN := {1, 5, 7, 8}) (Fr := {0, 2, 6}) (by decide) (by decide) (by decide) h0 h1 (N := 4) (by norm_num)
      injA3_1 (by decide) (by decide) (by decide) h
  · exact lcRows_of_caseRes F (f := 4) (g := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {3}) (AN := {1, 5, 7, 8}) (Fr := {0, 2, 6}) (by decide) (by decide) (by decide) h0 h1 (N := 5) (by norm_num)
      injA3_2 (by decide) (by decide) (by decide) h

theorem rupert_of_resA3 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : ResA3 F) : IsRupert (univ.image x) :=
  isRupert_of_LCRows F (by decide) (by decide) (by decide) (lcRows_of_resA3 h)

/-! ### Letter B1: `f6 a2 b3 c5` -/

def rimB1_1 : ZMod 5 → Fin 7 := ![2, 3, 4, 0, 1]
theorem injB1_1 : Function.Injective rimB1_1 := by decide

def ResB1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < footLam (x 2) (x 3) (x 5) ∧ footLam (x 2) (x 3) (x 5) < 1 ∧
   (CaseRes F 2 3 5 {7} {0, 1, 4, 5, 8} (N := 4) rimB1_1)

theorem lcRows_of_resB1 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : ResB1 F) :
    LCRows F 6 2 3 5 := by
  obtain ⟨h0, h1, h⟩ := h
  have h := h
  · exact lcRows_of_caseRes F (f := 6) (g := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {7}) (AN := {2, 3}) (Fr := {0, 1, 4, 5, 8}) (by decide) (by decide) (by decide) h0 h1 (N := 4) (by norm_num)
      injB1_1 (by decide) (by decide) (by decide) h

theorem rupert_of_resB1 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : ResB1 F) : IsRupert (univ.image x) :=
  isRupert_of_LCRows F (by decide) (by decide) (by decide) (lcRows_of_resB1 h)

/-! ### Letter C1: `f7 a3 b6 c2` -/

def rimC1_1 : ZMod 4 → Fin 7 := ![3, 6, 0, 5]
theorem injC1_1 : Function.Injective rimC1_1 := by decide
def rimC1_2 : ZMod 5 → Fin 7 := ![3, 6, 4, 0, 5]
theorem injC1_2 : Function.Injective rimC1_2 := by decide

def ResC1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < footLam (x 3) (x 6) (x 2) ∧ footLam (x 3) (x 6) (x 2) < 1 ∧
   (CaseRes F 3 6 2 {8} {1, 3, 4} (N := 3) rimC1_1 ∨
    CaseRes F 3 6 2 {8} {1, 3, 4} (N := 4) rimC1_2)

theorem lcRows_of_resC1 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : ResC1 F) :
    LCRows F 7 3 6 2 := by
  obtain ⟨h0, h1, h⟩ := h
  rcases h with h | h
  · exact lcRows_of_caseRes F (f := 7) (g := 8) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {8}) (AN := {0, 2, 5, 6}) (Fr := {1, 3, 4}) (by decide) (by decide) (by decide) h0 h1 (N := 3) (by norm_num)
      injC1_1 (by decide) (by decide) (by decide) h
  · exact lcRows_of_caseRes F (f := 7) (g := 8) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {8}) (AN := {0, 2, 5, 6}) (Fr := {1, 3, 4}) (by decide) (by decide) (by decide) h0 h1 (N := 4) (by norm_num)
      injC1_2 (by decide) (by decide) (by decide) h

theorem rupert_of_resC1 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : ResC1 F) : IsRupert (univ.image x) :=
  isRupert_of_LCRows F (by decide) (by decide) (by decide) (lcRows_of_resC1 h)

/-! ### Letter C2: `f8 a3 b4 c6` -/

def rimC2_1 : ZMod 5 → Fin 7 := ![3, 4, 0, 1, 2]
theorem injC2_1 : Function.Injective rimC2_1 := by decide

def ResC2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < footLam (x 3) (x 4) (x 6) ∧ footLam (x 3) (x 4) (x 6) < 1 ∧
   (CaseRes F 3 4 6 {3} {0, 2, 6} (N := 4) rimC2_1)

theorem lcRows_of_resC2 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : ResC2 F) :
    LCRows F 8 3 4 6 := by
  obtain ⟨h0, h1, h⟩ := h
  have h := h
  · exact lcRows_of_caseRes F (f := 8) (g := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
      (AP := {3}) (AN := {1, 4, 5, 7}) (Fr := {0, 2, 6}) (by decide) (by decide) (by decide) h0 h1 (N := 4) (by norm_num)
      injC2_1 (by decide) (by decide) (by decide) h

theorem rupert_of_resC2 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : ResC2 F) : IsRupert (univ.image x) :=
  isRupert_of_LCRows F (by decide) (by decide) (by decide) (lcRows_of_resC2 h)

/-! ### The three cells -/

/-- Cell A hypotheses, conclusion replaced by the letter residues. -/
def G12CellA_res : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → 1 < omega3 x → ResA1 F ∨ ResA2 F ∨ ResA3 F

def G12CellB_res : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → omega3 x ≤ 1 → 0 < H3_num (x ∘ pi24) →
    ResB1 F

def G12CellC_res : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → omega3 x ≤ 1 → H3_num (x ∘ pi24) ≤ 0 →
    ResC1 F ∨ ResC2 F

theorem g12CellA_of_res (h : G12CellA_res) : G12RemCellA := by
  intro x F s τ hG h1 h2 ho
  rcases h x F s τ hG h1 h2 ho with h | h | h
  · exact rupert_of_resA1 h
  · exact rupert_of_resA2 h
  · exact rupert_of_resA3 h

theorem g12CellB_of_res (h : G12CellB_res) : G12RemCellB := by
  intro x F s τ hG h1 h2 ho hH
  exact rupert_of_resB1 (h x F s τ hG h1 h2 ho hH)

theorem g12CellC_of_res (h : G12CellC_res) : G12RemCellC := by
  intro x F s τ hG h1 h2 ho hH
  rcases h x F s τ hG h1 h2 ho hH with h | h
  · exact rupert_of_resC1 h
  · exact rupert_of_resC2 h

theorem g12Rem_of_res (A : G12CellA_res) (B : G12CellB_res) (C : G12CellC_res) : G12Rem :=
  g12Rem_of_cells (g12CellA_of_res A) (g12CellB_of_res B) (g12CellC_of_res C)

theorem g12_pieces_of_res (A : G12CellA_res) (B : G12CellB_res) (C : G12CellC_res) :
    ChainTailG12_12a_rem6 ∧ ChainTailG12_12b_rem4 :=
  g12_pieces_of_cells (g12CellA_of_res A) (g12CellB_of_res B) (g12CellC_of_res C)

end Minimality.G12CellLetters
