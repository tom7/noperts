/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.G10RN7
public import Minimality.G11bT3Small
public import Minimality.G12CellLetters
public import Minimality.G13Letter635
public import Minimality.G13Corner9
public import Minimality.G12CellCSmall
public import Minimality.G12CellASplit
public import Minimality.G10RN7Kill
public import Minimality.G11bN3Close
public import Minimality.G13MixLetterOK
public import Minimality.G12CellSplitW
public import Minimality.G12CellCApex0
public import Minimality.G10Core5
public import Minimality.TriView246
public import Minimality.ChainTails12
public import Minimality.G10Core3
public import Minimality.G10DUWire
public import Minimality.G10Cells2
public import Minimality.G11bCells2
public import Minimality.G12CellBSplit
public import Minimality.G11bN3Tie

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFiftyEight

/-- G10DU residue (`G10RN7Rem4`: `G10RN7Rem2` with the surviving V025 failure patterns). -/
def P10Rem2 : Prop := Minimality.G11bN3Close.G10RN7Rem4
/-- G10DU open cell, stated with all its hypotheses and a Rupert conclusion (weaker than the earlier fact Props
`R1PairOpen ∧ F7BTieOpen ∧ LCellOpen`, which imply it by `G10Cells2.g10DUOpenSym_of_cells2`). -/
def P10OpenSym : Prop := Minimality.G10Core5.G10DUOpenSym
def P11bT3Small : Prop := Minimality.G11bT3Small.G11bT3'_resSmall
def P11bTie : Prop := Minimality.G12CellBSplit.G11bResTie_split
def P12CellA : Prop := Minimality.G12CellSplitW.G12CellA_splitW
def P12CellB : Prop := Minimality.G12CellSplitW.G12CellB_splitW
/-- G12 cell C: apex-0 letters f4(4,6,0) / f2(2,5,0) (Hydrogen HT316) or the old split. -/
def P12CellC : Prop := Minimality.G12CellCApex0.G12CellC_split3
/-- G13 mixed corner: `LetterOK x F` (f2(0,2,5)) or `Res635` at `x` or the mirror (Carbon A415/A416). -/
def P13MixL : Prop := Minimality.G13MixLetterOK.G13MixL_res2
/-- G13 tie-tie corner: `LetterOK` at `x` or the mirror, or `Res635` at `x` or the mirror (Hydrogen HT313/HT315). -/
def P13TieTie : Prop := Minimality.G13MixLetterOK.G13TieTie_res2

/-- Open statement v58: nine named residue Props (`G11bResN3neg`, `G11bResN3zero` are proved: `G11bN3Close`, `G11bN3Tie`). -/
def Open58 : Prop :=
  (P10Rem2 ∧ P10OpenSym) ∧
  (P11bT3Small ∧ P11bTie) ∧
  (P12CellA ∧ P12CellB ∧ P12CellC) ∧
  (P13MixL ∧ P13TieTie)

theorem type24_open_of_open58 (h : Open58) :
    Minimality.ChainTails6.ChainTailG10DU_leaf2 ∧ Minimality.ChainTails12.ChainTailG11b_rem7 ∧
      (Minimality.ChainTails9.ChainTailG12_12a_rem6 ∧ Minimality.ChainTails9.ChainTailG12_12b_rem4) ∧
      Minimality.ChainTails6.ChainTailG13_leaf2 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩⟩ := h
  have g12 := Minimality.G12Letter.g12_pieces_of_cells (Minimality.G12CellSplitW.g12CellA_of_splitW c1)
    (Minimality.G12CellSplitW.g12CellB_of_splitW c2) (Minimality.G12CellCApex0.g12CellC_of_split3 c3)
  have g13 := Minimality.G13MixLetterOK.g13_corners_of_res22 d1 d2
  exact ⟨Minimality.G10Corner.chainTailG10DU_leaf2_of_cell
      (Minimality.G10RN7.g10DURN7Cell_of_rem2 (Minimality.G10RN7Kill.g10RN7Rem2_of_rem3 (Minimality.G11bN3Close.g10RN7Rem3_of_rem4 a1)))
      a2,
    Minimality.G11bCells2.chainTailG11b_rem7_of_T3'
      (Minimality.G11bT3Small.g11bT3'_of_resSmall b1) Minimality.G11bN3Close.g11bResN3neg
      Minimality.G11bN3Tie.g11bResN3zero (Minimality.G12CellBSplit.g11bResTie_of_split b4),
    g12,
    Minimality.G13Corner9Proof.chainTailG13_leaf2_of_props13' g12.1 g12.2 g13.1 g13.2.1 g13.2.2⟩

end Minimality.OpenFiftyEight
