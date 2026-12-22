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
public import Minimality.G11bCells2

@[expose] public section

set_option autoImplicit false

namespace Minimality.OpenFiftyEight

/-- G10DU residue (`G10RN7Rem4`: `G10RN7Rem2` with the surviving V025 failure patterns). -/
def P10Rem2 : Prop := Minimality.G11bN3Close.G10RN7Rem4
/-- G10DU open cell, stated with all its hypotheses and a Rupert conclusion (weaker than the earlier fact Props
`R1PairOpen ∧ F7BTieOpen ∧ LCellOpen`, which imply it by `G10Cells2.g10DUOpenSym_of_cells2`). -/
def P10OpenSym : Prop := Minimality.G10Core5.G10DUOpenSym
def P12CellA : Prop := Minimality.G12CellSplitW.G12CellA_splitW
def P12CellB : Prop := Minimality.G12CellSplitW.G12CellB_splitW
/-- G12 cell C: apex-0 letters f4(4,6,0) / f2(2,5,0) (Hydrogen HT316) or the old split. -/
def P12CellC : Prop := Minimality.G12CellCApex0.G12CellC_split3
/-- G13 mixed corner: `LetterOK x F` (f2(0,2,5)) or `Res635` at `x` or the mirror (Carbon A415/A416). -/
def P13MixL : Prop := Minimality.G13MixLetterOK.G13MixL_res2
/-- G13 tie-tie corner: `LetterOK` at `x` or the mirror, or `Res635` at `x` or the mirror (Hydrogen HT313/HT315). -/
def P13TieTie : Prop := Minimality.G13MixLetterOK.G13TieTie_res2

end Minimality.OpenFiftyEight
