module

public import Minimality.MirrorSym
public import Minimality.G12Dichotomy

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G12Letter: the `LetterOK` split of the G12 first-disjunct piece

On `G12Ctx` the closing letter is `LetterOK` (`rupert_of_letterOK`, `LC025_02`) at `x` or at the mirror
(`LC046_06`).  This file isolates the failure set `R = G12Ctx and not LetterOK x and not LetterOK mirror`
as the Prop `G12Rem`, wires `ChainTailG12_12a_rem6L` / `ChainTailG12_12b_rem4L` from it, and splits `G12Rem`
into three cells (`G12RemCellA/B/C`, sampled data: all of R is closed by one of the views U63 / U70).
-/

namespace Minimality.G12Letter

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails6 Minimality.ChainTails9 Minimality.ChainTails13
  Minimality.G13Assembly2 Minimality.G13Corner7Proof Minimality.G12Dichotomy Minimality.MirrorSym Minimality.G10DUWire

variable {x : Fin 7 → ℝ³}

/-- **`G12Rem`**: the G12 failure set.  On `G12Ctx` with `LetterOK` failing at `x` and at the mirror,
the point is Rupert (hence, with `CoreRestDomain`, the set is empty).  Statement for the closers U63 / U70. -/
def G12Rem : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → IsRupert (univ.image x)

/-- `LetterOK` at the mirror closes (mirror transport of `rupert_of_letterOK`). -/
theorem rupert_of_letterOK_mirror {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL : LetterOK (x ∘ pi24) (sym24 F)) : IsRupert (univ.image x) := by
  by_contra hR
  exact hR (isRupert_of_comp_pi24 (rupert_of_letterOK (coreRest_mirror hCR hR) hL))

/-- **The G12 context is empty given `G12Rem`.** -/
theorem g12ctx_false_of_rem (hRem : G12Rem) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ)
    (hG : G12Ctx x F s τ) : False := by
  have hnot := notRupert_of_coreRest hG.1
  by_cases h1 : LetterOK x F
  · exact hnot (rupert_of_letterOK hG.1 h1)
  by_cases h2 : LetterOK (x ∘ pi24) (sym24 F)
  · exact hnot (rupert_of_letterOK_mirror hG.1 h2)
  exact hnot (hRem x F s τ hG h1 h2)

theorem g12a_L_of_rem (hRem : G12Rem) : ChainTailG12_12a_rem6L := by
  intro x F s t hCR hFC _ _ _ hd
  exact g12ctx_false_of_rem hRem F s t ⟨hCR, hFC, hd.1, hd.2.1⟩

theorem g12b_L_of_rem (hRem : G12Rem) : ChainTailG12_12b_rem4L := by
  intro x F s t hCR hFC _ _ _ hd
  exact g12ctx_false_of_rem hRem F s t ⟨hCR, hFC, hd.1, hd.2.1⟩

theorem g12a_of_rem (hRem : G12Rem) : ChainTailG12_12a_rem6 := g12a_of_L (g12a_L_of_rem hRem)

theorem g12b_of_rem (hRem : G12Rem) : ChainTailG12_12b_rem4 := g12b_of_L (g12b_L_of_rem hRem)

/-- With `N1, N5 > 0` at `V025`, `LetterOK` is exactly "no tie and no failure pattern". -/
theorem letterOK_iff {F : S0xFac 9 s0x_S24 x} (h1 : 0 < ⟪F.N 1, V025 x⟫) (h5 : 0 < ⟪F.N 5, V025 x⟫) :
    LetterOK x F ↔ ¬ (LC025Tie x F ∨ LC025Fail x F) := by
  constructor
  · rintro ⟨-, -, ht, hf⟩ (h | h)
    · exact ht h
    · exact hf h
  · intro h
    exact ⟨h1, h5, fun ht => h (Or.inl ht), fun hf => h (Or.inr hf)⟩

/-! ### The three cells of `G12Rem` (sampled; U63 / U70) -/

/-- **Cell A**: `o3 > 1` (sampled: closed by view U63; 102 of 102 train, 417 of 417 held out). -/
def G12RemCellA : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → 1 < omega3 x → IsRupert (univ.image x)

/-- **Cell B**: `o3 <= 1` and `H3_num` of the mirror positive (sampled: closed by U63; 3 of 3, 12 of 12). -/
def G12RemCellB : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → omega3 x ≤ 1 → 0 < H3_num (x ∘ pi24) →
    IsRupert (univ.image x)

/-- **Cell C**: `o3 <= 1` and `H3_num` of the mirror `<= 0` (sampled: closed by U70; 187 of 187, 767 of 767). -/
def G12RemCellC : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → omega3 x ≤ 1 → H3_num (x ∘ pi24) ≤ 0 →
    IsRupert (univ.image x)

theorem g12Rem_of_cells (A : G12RemCellA) (B : G12RemCellB) (C : G12RemCellC) : G12Rem := by
  intro x F s τ hG h1 h2
  by_cases ho : 1 < omega3 x
  · exact A x F s τ hG h1 h2 ho
  · by_cases hH : 0 < H3_num (x ∘ pi24)
    · exact B x F s τ hG h1 h2 (not_lt.1 ho) hH
    · exact C x F s τ hG h1 h2 (not_lt.1 ho) (not_lt.1 hH)

/-- Final wiring: the two G12 pieces from the three cells. -/
theorem g12_pieces_of_cells (A : G12RemCellA) (B : G12RemCellB) (C : G12RemCellC) :
    ChainTailG12_12a_rem6 ∧ ChainTailG12_12b_rem4 :=
  ⟨g12a_of_rem (g12Rem_of_cells A B C), g12b_of_rem (g12Rem_of_cells A B C)⟩

end Minimality.G12Letter
