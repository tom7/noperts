module

public import Minimality.Type24OffOB1IE26B

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the `D56` view on the `τ > 0` half of `E26M` (job IMPE26C)

nopert229 notes/RESMAP-OFFOB1.md section IMPE26C.  IMPE26B left 5 exact points of the `τ > 0` half of `E26M`
(`D = 0`, `⟪e4, e5⟫ < 0`, `t > 1`) that no cut of the chain closes.  All of them, and every sampled point of that
stratum where `D15` and the mirror `D02` letters fail, are closed by the view along `x 5 - x 6` alone (level 1
generic: no facet edge-on, rim `0 1 2 3 4`).

* Facets: `x 5 - x 6` is up on every facet through `5` and not `6` (`025`, `0345`, `235`) and down on every facet
  through `6` and not `5` (`016`, `046`, `126`, `236`, `346`) by membership.  The one facet through neither is `012`:
  its sign `0 < ⟪N0, x 5 - x 6⟫` is the only facet letter (an affine condition, no metric).
* Rim `0 1 2 3 4` (the rim `rimEM` of the mirror `D02` view, same up / down sets `UEM` / `DnEM`): unimodal along
  `x 5 - x 6` as soon as `1 < 0 < 4` and `2` is not a local maximum (`2 < 1 ∨ 2 < 3`), the certificate of
  `robUniLex_five_dwA'` (no comparison of `3` and `4` is needed).

`lexAny_of_ie26cD56`: these four letters give a lex cell (generic `lexAny_of_view`, no piece hypothesis).
Residue `E26M20Fail F = E26M16Fail F ∧ (τ > 0 → ¬ IE26CD56 F)`, `Q45ResWR20 = Q45ResWR16 ∧ E26M20Res`,
**`OpenSpecialR20`** (equivalent to `OpenSpecialR16`), chains `..._R20`.

The letters are NOT derived from the piece, and they are not consequences of it: a wide-scale metric adversary
(notes) has points of the stratum where `1 < 0` or `0 < 4` fails; all of them are closed by `IE26BD15`, so the true
statement there is the split `IE26BD15 F ∨ IE26CD56 F` (not proved here).
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IE26C
open Minimality.LexCell

/-- `v` below `w` at level 1 of the `D56` view (along `x 5 - x 6`). -/
def D56Lt (x : Fin 7 → ℝ³) (v w : Fin 7) : Prop := ⟪x v, x 5 - x 6⟫ < ⟪x w, x 5 - x 6⟫

/-- **The `D56` letters** (level 1 along `x 5 - x 6`): `012` up, `1 < 0 < 4`, and `2` not a local maximum of the rim
`0 1 2 3 4`. -/
def IE26CD56 (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, x 5 - x 6⟫ ∧ D56Lt x 1 0 ∧ D56Lt x 0 4 ∧ (D56Lt x 2 1 ∨ D56Lt x 2 3)

/-- **The `D56` view from its letters** (named lemma "IE26C"): the view `(x 5 - x 6, x 3 - x 4, -N3)`, generic at
level 1, rim `0 1 2 3 4`, `012 025 0345 235` up and `016 046 126 236 346` down (all but `012` by membership). -/
theorem lexAny_of_ie26cD56 (F : S0xFac 9 s0x_S24 x) (h : IE26CD56 F) : Gen.LexAny F := by
  obtain ⟨h0, c10, c04, c2⟩ := h
  exact ViewGen.lexAny_of_view F ![.pair 5 6, .pair 3 4, .nrm 3 false] ![0, 0, 0] rimEM UEM DnEM
    [(0, 0, .pos)] h0 [[(1, 0, 0, .neg)], [(0, 4, 0, .neg)], [(2, 1, 0, .neg), (2, 3, 0, .neg)]] ⟨c10, c04, c2⟩
    [] trivial [] trivial (by decide)

/-- Negative control: without the clause `2 < 1 ∨ 2 < 3` the rim is not certified. -/
example : ViewGen.viewOK ![.pair 5 6, .pair 3 4, .nrm 3 false] rimEM UEM DnEM [(0, 0, .pos)]
    [[(1, 0, 0, .neg)], [(0, 4, 0, .neg)]] [] [] = false := by decide

/-- Negative control: without the `012` letter the facet check fails. -/
example : ViewGen.viewOK ![.pair 5 6, .pair 3 4, .nrm 3 false] rimEM UEM DnEM []
    [[(1, 0, 0, .neg)], [(0, 4, 0, .neg)], [(2, 1, 0, .neg), (2, 3, 0, .neg)]] [] [] = false := by decide

/-! ### The residue: `τ > 0` with the `D15`, mirror `D02` and `D56` letters failing -/

/-- `E26M16Fail` off `lexAny_of_ie26cD56`. -/
def E26M20Fail (F : S0xFac 9 s0x_S24 x) : Prop :=
  E26M16Fail F ∧ (0 < ⟪x 0 - x 1, x 2 - x 6⟫ → ¬ IE26CD56 F)

/-- **Off every lex cell an `E26M16Fail` point is in `E26M20Fail`.** -/
theorem e26M20Fail_of (F : S0xFac 9 s0x_S24 x) (hF : E26M16Fail F) (hL : ¬ Gen.LexAny F) : E26M20Fail F :=
  ⟨hF, fun _ h => hL (lexAny_of_ie26cD56 F h)⟩

/-- The `s = 1` side of the narrowed residue. -/
def E26M20Res1 (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  s = 1 → Q45TieLocusBs1 x → 0 < ⟪x 3 - x 6, x 5 - x 0⟫ → E26M20Fail F

/-- Both sides: `s = 1` and its mirror `t = 1` (`Sym.sym24 F`). -/
def E26M20Res (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  E26M20Res1 F s ∧ E26M20Res1 (Sym.sym24 F) t

/-- **`E26M16Res` off every lex cell is in `E26M20Res`.** -/
theorem e26M20Res_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : E26M16Res F s t) (hL : ¬ Gen.LexAny F) :
    E26M20Res F s t :=
  ⟨fun hs hT hB => e26M20Fail_of F (h.1 hs hT hB) hL,
    fun ht hT hB => e26M20Fail_of (Sym.sym24 F) (h.2 ht hT hB) (fun hc => hL (Sym.lexAny_sym F hc))⟩

/-- `Q45ResWR16` with the `D56`-lettered part of `E26M` removed (`E26M20Res` at its decomposition). -/
def Q45ResWR20 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR16 F ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
    E26M20Res F s t

/-- **`Q45ResWR16` off every lex cell is in `Q45ResWR20`.** -/
theorem q45ResWR20_of_R16 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWR16 F) (hL : ¬ Gen.LexAny F) : Q45ResWR20 F := by
  refine ⟨h, ?_⟩
  obtain ⟨s, t, hs, ht, hst, hd, hE⟩ := h.2
  exact ⟨s, t, hs, ht, hst, hd, e26M20Res_of F hE hL⟩

/-- [OPEN] **The special piece with the `D56`-lettered part of `E26M` closed (IMPE26C), Rupert form**:
`OpenSpecialR16` with `Q45ResWR20` in place of `Q45ResWR16` (equivalent: `openSpecialR20_iff_R16`). -/
def OpenSpecialR20 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR20 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR20 ↔ OpenSpecialR16` (a lex cell gives `IsRupert` directly). -/
theorem openSpecialR20_iff_R16 : OpenSpecialR20 ↔ OpenSpecialR16 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    by_cases hL : Gen.LexAny F
    · exact EM.isRupert_of_lexAny F hL
    · exact h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR20_of_R16 hr hL) hF
  · exact fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF

/-- [PROVED] Generic + special (IMPE26C) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R20 (h1 : OpenOB1) (h2 : OpenSpecialR20) : Open24Rupert :=
  open24Rupert_of_split_R16 h1 (openSpecialR20_iff_R16.1 h2)

end IE26C

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR20` (IMPE26C). -/
theorem open24Rupert_of_cellCoverEmpty28_R20 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR20) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R16 hN (OSpec.openSpecialR20_iff_R16.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR20`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R20 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR20) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R16 hN (OSpec.openSpecialR20_iff_R16.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR20`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R20 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR20) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R16 hN (OSpec.openSpecialR20_iff_R16.1 hS)

end Minimality.T24.Cell
