module

public import Minimality.G13Letter635
public import Minimality.G13Corner7
public import Minimality.MirrorSym
public import Minimality.G10DUWire

@[expose] public section

/-!
# G13MixLetterOK: the G13 mixed-corner residue with the `f2(0,2,5)` letter as a second disjunct

Carbon A415 gave an exact diagonal-`G` point in the G13 domain (all domain bits, `LCTriAny` dropped) where the
`f6(3,5,2)` letter `Res635` fails at `x` and at the mirror (both feet outside); `f2(0,2,5)` (`LetterOK`) closes it
(Carbon A416).  `G13MixL_res2` adds `LetterOK x F` to the conclusion of `G13MixL_res`, so it is weaker.
-/

namespace Minimality.G13MixLetterOK

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
open Minimality.ChainAssembly Minimality.ChainTails3 Minimality.FootView012b Minimality.G13Corner8Proof Minimality.T24.Sym

/-- G13 mixed-corner residue, second form: `LetterOK x F` (the V025 letter) or `Res635` at `x` or at the mirror. -/
def G13MixL_res2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), Minimality.G13Assembly2.G13Hyp x F s t →
    BoxL1b x F → (H3_num x ≤ 0 ∨ H4_num x ≤ 0) → LC012Tie x F → B1LCorner8 x F →
    BoxR1a x F → Minimality.G13Corner7Proof.LetterOK x F ∨ Minimality.G13Letter635.Res635 F ∨
      Minimality.G13Letter635.Res635 (sym24 F)

theorem g13MixL_res2_of_res (h : Minimality.G13Letter635.G13MixL_res) : G13MixL_res2 :=
  fun x F s t hh h1 h2 h3 h4 h5 => Or.inr (h x F s t hh h1 h2 h3 h4 h5)

theorem g13MixL_open9_of_res2 (h : G13MixL_res2) : Minimality.G13Corner9Proof.G13MixL_open9 := by
  intro x F s t hh h1 h2 h3 h4 h5
  rcases h x F s t hh h1 h2 h3 h4 h5 with hL | hR
  · exact hh.1.2.2.2.2.2.2.2 (Or.inl (Minimality.G13Corner7Proof.rupert_of_letterOK hh.1 hL))
  · exact hh.1.2.2.2.2.2.2.2 (Or.inl (Minimality.G13Mix.rupert_of_letterEither F (by decide) (by decide)
      (by decide) (Minimality.G13Letter635.letterEither_of_res hR)))

/-- Both corner Props from the second-form mixed residue and the tie-tie residue. -/
theorem g13_corners_of_res2 (hM : G13MixL_res2) (hT : Minimality.G13Letter635.G13TieTie_res) :
    Minimality.G13Corner9Proof.G13MixL_open9 ∧ Minimality.G13Corner9Proof.G13MixR_open9 ∧ Minimality.G13Corner9Proof.G13TieTie_open9 :=
  have hML := g13MixL_open9_of_res2 hM
  ⟨hML, Minimality.MirrorSym.g13MixR_open9_of_L hML,
    Minimality.MirrorSym.g13TieTie_open9_of_L (Minimality.G13Mix.g13TieTie_L_of_letter (f := 6) (a := 3) (b := 5)
      (c := 2) (by decide) (by decide) (by decide) (Minimality.G13Letter635.g13TieTie_letter_of_res hT))⟩

/-- G13 tie-tie residue, second form: `LetterOK` (the V025 letter) at `x` or at the mirror, or `Res635` at `x` or at
the mirror (Hydrogen HT313 found tie-tie points where `Res635` fails at both sides; HT315: all closed by this form). -/
def G13TieTie_res2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), Minimality.G13Assembly2.G13Hyp x F s t →
    BoxL1b x F → BoxR1b x F → B1LCorner8 x F → B1LCorner8 (x ∘ pi24) (sym24 F) →
    ((H3_num x ≤ 0 ∨ H4_num x ≤ 0) ∧ LC012Tie x F) →
    Minimality.G13Corner7Proof.LetterOK x F ∨ Minimality.G13Corner7Proof.LetterOK (x ∘ pi24) (sym24 F) ∨
      Minimality.G13Letter635.Res635 F ∨ Minimality.G13Letter635.Res635 (sym24 F)

theorem g13TieTie_res2_of_res (h : Minimality.G13Letter635.G13TieTie_res) : G13TieTie_res2 :=
  fun x F s t hh h1 h2 h3 h4 h5 => Or.inr (Or.inr (h x F s t hh h1 h2 h3 h4 h5))

theorem g13TieTie_open9_L_of_res2 (h : G13TieTie_res2) : Minimality.MirrorSym.G13TieTie_open9_L := by
  intro x F s t hh h1 h2 h3 h4 h5
  have hnot := Minimality.G10DUWire.notRupert_of_coreRest hh.1
  rcases h x F s t hh h1 h2 h3 h4 h5 with hL | hL | hR
  · exact hnot (Minimality.G13Corner7Proof.rupert_of_letterOK hh.1 hL)
  · exact hnot (Minimality.T24.Sym.isRupert_of_comp_pi24
      (Minimality.G13Corner7Proof.rupert_of_letterOK (Minimality.G13Assembly2.coreRest_mirror hh.1 hnot) hL))
  · exact hnot (Minimality.G13Mix.rupert_of_letterEither F (by decide) (by decide) (by decide)
      (Minimality.G13Letter635.letterEither_of_res hR))

/-- Both corner Props from the two second-form residues. -/
theorem g13_corners_of_res22 (hM : G13MixL_res2) (hT : G13TieTie_res2) :
    Minimality.G13Corner9Proof.G13MixL_open9 ∧ Minimality.G13Corner9Proof.G13MixR_open9 ∧
      Minimality.G13Corner9Proof.G13TieTie_open9 :=
  have hML := g13MixL_open9_of_res2 hM
  ⟨hML, Minimality.MirrorSym.g13MixR_open9_of_L hML,
    Minimality.MirrorSym.g13TieTie_open9_of_L (g13TieTie_open9_L_of_res2 hT)⟩

end Minimality.G13MixLetterOK
