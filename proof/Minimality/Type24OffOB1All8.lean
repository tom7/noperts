module

public import Minimality.Type24OffOB1All7

/-!
# Type 24 off-`OB1`: four more letter-only view classes on all `J64GL` pieces (job OFFY)

nopert229 notes/RESMAP-OFFOB1.md section OFFY.

After OFFX (`Type24OffOB1All7.lean`) the pieces `R25z`, `R25bb`, `GLw25`, `GLw24` of `J64GL6` keep 128 sampled
residue points.  38 of them have a greedy polytope-vector lex view.  Three views remove 35 of them; each class
below is a short list of letters (signs of three facet normals along the first level vector, and two or four
comparisons of rim vertices along it); the other facets and rim comparisons are decided by membership
(a facet through exactly one end of the level vector, or through both ends and a second level through only one
end of the next vector).

* view `(x 2 - x 3, x 0 - x 2, x 0 - x 1)`: `OffyA` (rim `0 4 6 2 5`), `OffyB` (rim `0 5 2 6`);
* view `(x 2 - x 3, x 3 - x 0, x 4 - x 1)`: `OffyC` (rim `0 5 3 6`);
* view `(x 3 - x 6, x 0 - x 1, x 0 - x 2)`: `OffyD` (rim `0 2 3 4`).

`J64GL7` is `J64GL6` with `OffyNone` (none of the four classes) on the premises; `Q45ResWAll9` is `Q45ResWAll8` with
`J64RightG7`; `openSpecialAll9_iff_All8`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section OFFY
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

/-! ## The view `(x 2 - x 3, x 0 - x 2, x 0 - x 1)` -/

/-- Rim `0 4 6 2 5` of class `A`. -/
def offy_rimA : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
/-- Up facets of class `A`: `012 016 025 046 126`. -/
def offy_UA : Finset (Fin 9) := {0, 1, 2, 4, 5}
/-- Down facets of class `A`: `0345 235 236 346`. -/
def offy_DnA : Finset (Fin 9) := {3, 6, 7, 8}
/-- Rim `0 5 2 6` of class `B`. -/
def offy_rimB : ZMod 4 → Fin 7 := ![0, 5, 2, 6]
/-- Up facets of class `B`: `012 016 025 126`. -/
def offy_UB : Finset (Fin 9) := {0, 1, 2, 5}
/-- Down facets of class `B`: `0345 046 235 236 346`. -/
def offy_DnB : Finset (Fin 9) := {3, 4, 6, 7, 8}

/-- **Class `A`** of the view `(x 2 - x 3, x 0 - x 2, x 0 - x 1)`: `016`, `046` up along `x 2 - x 3`, and
`4 < 0 < 5 < 6`, `5 < 2` along `x 2 - x 3`.  Rim `0 4 6 2 5`. -/
def OffyA {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 1, x 2 - x 3⟫ ∧ 0 < ⟪F.N 4, x 2 - x 3⟫ ∧
    ⟪x 4, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ ∧ ⟪x 0, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫ ∧
    ⟪x 5, x 2 - x 3⟫ < ⟪x 6, x 2 - x 3⟫ ∧ ⟪x 5, x 2 - x 3⟫ < ⟪x 2, x 2 - x 3⟫

/-- **Class `B`** of the same view: `016` up, `046` down along `x 2 - x 3`, and `0 < 6`, `5 < 2` along
`x 2 - x 3`.  Rim `0 5 2 6`. -/
def OffyB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 1, x 2 - x 3⟫ ∧ ⟪F.N 4, x 2 - x 3⟫ < 0 ∧
    ⟪x 0, x 2 - x 3⟫ < ⟪x 6, x 2 - x 3⟫ ∧ ⟪x 5, x 2 - x 3⟫ < ⟪x 2, x 2 - x 3⟫

set_option maxHeartbeats 1000000 in
/-- **`OFFY-A`**: the letters `OffyA` make `(x 2 - x 3, x 0 - x 2, x 0 - x 1)` a lex cell (rim `0 4 6 2 5`; `012`,
`025`, `126` up and `0345`, `346` down by membership at level 1, `235`, `236` down by membership at level 2). -/
theorem offy_lexAny_A (F : S0xFac 9 s0x_S24 x) (hA : OffyA F) : Gen.LexAny F := by
  obtain ⟨f1, f4, r40, r05, r56, r52⟩ := hA
  exact lexAny_of_view F ![.pair 2 3, .pair 0 2, .pair 0 1] 0 offy_rimA offy_UA offy_DnA
    [(1, 0, .pos), (4, 0, .pos)] ⟨f1, f4⟩
    [[(4, 0, 0, .neg)], [(0, 5, 0, .neg)], [(5, 6, 0, .neg)], [(5, 2, 0, .neg)]]
    ⟨r40, r05, r56, r52⟩ [] trivial [] trivial (by decide)

set_option maxHeartbeats 1000000 in
/-- **`OFFY-B`**: the letters `OffyB` make the same view a lex cell (rim `0 5 2 6`). -/
theorem offy_lexAny_B (F : S0xFac 9 s0x_S24 x) (hB : OffyB F) : Gen.LexAny F := by
  obtain ⟨f1, f4, r06, r52⟩ := hB
  exact lexAny_of_view F ![.pair 2 3, .pair 0 2, .pair 0 1] 0 offy_rimB offy_UB offy_DnB
    [(1, 0, .pos), (4, 0, .neg)] ⟨f1, f4⟩
    [[(0, 6, 0, .neg)], [(5, 2, 0, .neg)]]
    ⟨r06, r52⟩ [] trivial [] trivial (by decide)

/-! ## The view `(x 2 - x 3, x 3 - x 0, x 4 - x 1)` -/

/-- Rim `0 5 3 6` of class `C`. -/
def offy_rimC : ZMod 4 → Fin 7 := ![0, 5, 3, 6]
/-- Up facets of class `C`: `012 016 025 126 235 236`. -/
def offy_UC : Finset (Fin 9) := {0, 1, 2, 5, 6, 7}
/-- Down facets of class `C`: `0345 046 346`. -/
def offy_DnC : Finset (Fin 9) := {3, 4, 8}

/-- **Class `C`** of the view `(x 2 - x 3, x 3 - x 0, x 4 - x 1)`: `016` up, `046` down along `x 2 - x 3`, and
`3 < 5`, `6 < 0` along `x 2 - x 3`.  Rim `0 5 3 6`. -/
def OffyC {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 1, x 2 - x 3⟫ ∧ ⟪F.N 4, x 2 - x 3⟫ < 0 ∧
    ⟪x 3, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫ ∧ ⟪x 6, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫

set_option maxHeartbeats 1000000 in
/-- **`OFFY-C`**: the letters `OffyC` make `(x 2 - x 3, x 3 - x 0, x 4 - x 1)` a lex cell (rim `0 5 3 6`; `235`,
`236` up by membership at level 2). -/
theorem offy_lexAny_C (F : S0xFac 9 s0x_S24 x) (hC : OffyC F) : Gen.LexAny F := by
  obtain ⟨f1, f4, r35, r60⟩ := hC
  exact lexAny_of_view F ![.pair 2 3, .pair 3 0, .pair 4 1] 0 offy_rimC offy_UC offy_DnC
    [(1, 0, .pos), (4, 0, .neg)] ⟨f1, f4⟩
    [[(3, 5, 0, .neg)], [(6, 0, 0, .neg)]]
    ⟨r35, r60⟩ [] trivial [] trivial (by decide)

/-! ## The view `(x 3 - x 6, x 0 - x 1, x 0 - x 2)` -/

/-- Rim `0 2 3 4` of class `D`. -/
def offy_rimD : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
/-- Up facets of class `D`: `025 0345 235`. -/
def offy_UD : Finset (Fin 9) := {2, 3, 6}
/-- Down facets of class `D`: `012 016 046 126 236 346`. -/
def offy_DnD : Finset (Fin 9) := {0, 1, 4, 5, 7, 8}

/-- **Class `D`** of the view `(x 3 - x 6, x 0 - x 1, x 0 - x 2)`: `012` down, `025` up along `x 3 - x 6`, `236`,
`346` down along `x 0 - x 1`, and `0 < 2 < 3` along `x 3 - x 6`.  Rim `0 2 3 4`. -/
def OffyD {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 0, x 3 - x 6⟫ < 0 ∧ 0 < ⟪F.N 2, x 3 - x 6⟫ ∧ ⟪F.N 7, x 0 - x 1⟫ < 0 ∧ ⟪F.N 8, x 0 - x 1⟫ < 0 ∧
    ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ ∧ ⟪x 2, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫

set_option maxHeartbeats 1000000 in
/-- **`OFFY-D`**: the letters `OffyD` make `(x 3 - x 6, x 0 - x 1, x 0 - x 2)` a lex cell (rim `0 2 3 4`). -/
theorem offy_lexAny_D (F : S0xFac 9 s0x_S24 x) (hD : OffyD F) : Gen.LexAny F := by
  obtain ⟨f0, f2, f7, f8, r02, r23⟩ := hD
  exact lexAny_of_view F ![.pair 3 6, .pair 0 1, .pair 0 2] 0 offy_rimD offy_UD offy_DnD
    [(0, 0, .neg), (2, 0, .pos), (7, 1, .neg), (8, 1, .neg)] ⟨f0, f2, f7, f8⟩
    [[(0, 2, 0, .neg)], [(2, 3, 0, .neg)]]
    ⟨r02, r23⟩ [] trivial [] trivial (by decide)

/-- None of the four classes of OFFY. -/
def OffyNone {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ¬ OffyA F ∧ ¬ OffyB F ∧ ¬ OffyC F ∧ ¬ OffyD F

/-! ## `J64GL7`: all `J64GL` pieces without the OFFY classes -/

/-- **`J64GL6` without the OFFY classes**: none of the classes (`OffyNone`; they are letters only, so no `J64GL`
premise is used).  The pieces stay as in `J64GL6`. -/
def J64GL7 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64GL6 F ∧ OffyNone F

/-- [PROVED] **Without a lex cell, `J64GL6 ⊆ J64GL7`** (`OFFY-A` .. `OFFY-D`). -/
theorem offy_GL7_of {F : S0xFac 9 s0x_S24 x} (hL : ¬ Gen.LexAny F) (h : J64GL6 F) : J64GL7 F :=
  ⟨h, ⟨fun hA => hL (offy_lexAny_A F hA), fun hB => hL (offy_lexAny_B F hB),
    fun hC => hL (offy_lexAny_C F hC), fun hD => hL (offy_lexAny_D F hD)⟩⟩

/-- [PROVED] `J64GL7 ⊆ J64GL6` (no hypotheses). -/
theorem offy_GL6_of7 {F : S0xFac 9 s0x_S24 x} (h : J64GL7 F) : J64GL6 F := h.1

/-- `J64GL7` on both sides (the `64` tie and, through `π24`, the `52` tie). -/
def J64RightG7 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64GL7 F ∧ J64GL7 (Sym.sym24 F)

/-- [PROVED] **Without a lex cell, `J64RightG6 ⊆ J64RightG7`**. -/
theorem offy_rightG7_of {F : S0xFac 9 s0x_S24 x} (hL : ¬ Gen.LexAny F) (h : J64RightG6 F) : J64RightG7 F :=
  ⟨offy_GL7_of hL h.1, offy_GL7_of (fun h' => hL (Sym.lexAny_sym F h')) h.2⟩

/-- [PROVED] `J64RightG7 ⊆ J64RightG6`. -/
theorem offy_rightG6_of7 {F : S0xFac 9 s0x_S24 x} (h : J64RightG7 F) : J64RightG6 F :=
  ⟨offy_GL6_of7 h.1, offy_GL6_of7 h.2⟩

end OFFY

/-! ## The combined residue `Q45ResWAll9` -/

/-- [OPEN residue] **`Q45ResWAll8` with the OFFY classes removed from all `J64GL` pieces** (`J64RightG7` for
`J64RightG6`; nopert229 notes/RESMAP-OFFOB1.md OFFY). -/
def Q45ResWAll9 (F : S0xFac 9 s0x_S24 x) : Prop :=
  NoWall45 x ∧ NoK0S3 F ∧ Q45ResWR33 F ∧ Q45ResWR34 F ∧ Q45ResWR24 F ∧
    (Q45ResWR31 F ∧ J64RightG7 F ∧ J64JL3 F ∧ J64JL3 (Sym.sym24 F)) ∧
    (Q45ResWR9 F ∧ K0S3TieRes F ∧ K0V61Res F ∧ K0E12GRes F)

/-- [PROVED] On the hole, `Q45ResWAll8 ⊆ Q45ResWAll9`. -/
theorem q45ResWAll9_of_all8 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll8 F) (hF : HoleFull x F) :
    Q45ResWAll9 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, offy_rightG7_of hF.1.2.2.2.1 hG, hJ, hJs⟩, hK⟩

/-- [PROVED] `Q45ResWAll9 ⊆ Q45ResWAll8` (no hypotheses). -/
theorem q45ResWAll8_of_all9 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll9 F) : Q45ResWAll8 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, offy_rightG6_of7 hG, hJ, hJs⟩, hK⟩

/-- [PROVED] Under the frame signs, `¬ OB1 x` and `HoleFull x F`, every `Q45ResWR2U` point lies in `Q45ResWAll9`. -/
theorem q45ResWAll9_of_R2U {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hr : Q45ResWR2U F) (hF : HoleFull x F) : Q45ResWAll9 F :=
  q45ResWAll9_of_all8 (q45ResWAll8_of_R2U hO h4 h5 b1 b2 b3 b4 hr hF) hF

/-- [OPEN] **The combined off-`OB1` Prop at `Q45ResWAll9`** (equivalent: `openSpecialAll9_iff_All8`). -/
def OpenSpecialAll9 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll9 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialAll9 ↔ OpenSpecialAll8`. -/
theorem openSpecialAll9_iff_All8 : OpenSpecialAll9 ↔ OpenSpecialAll8 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWAll9_of_all8 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWAll8_of_all9 hr) hF⟩

/-- [PROVED] `OpenSpecialAll9 ↔ OpenSpecialR2U`. -/
theorem openSpecialAll9_iff_R2U : OpenSpecialAll9 ↔ OpenSpecialR2U :=
  openSpecialAll9_iff_All8.trans openSpecialAll8_iff_R2U

/-- [PROVED] `OpenSpecialAll9 → OpenSpecialQU`. -/
theorem openSpecialQU_of_All9 (h : OpenSpecialAll9) : OpenSpecialQU :=
  openSpecialQU_of_All8 (openSpecialAll9_iff_All8.1 h)

/-- [PROVED] Generic + combined special (`OpenSpecialAll9`) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_All9 (h1 : OpenOB1) (h2 : OpenSpecialAll9) : Open24Rupert :=
  open24Rupert_of_split_All8 h1 (openSpecialAll9_iff_All8.1 h2)

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialAll9`. -/
theorem open24Rupert_of_cellCoverEmpty28_All9 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialAll9) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_All8 hN (OSpec.openSpecialAll9_iff_All8.1 hS)

/-- [PROVED] `OB1HoleCore` + `OSpec.OpenSpecialAll9` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1HoleCore_All9 (h1 : OB1HoleCore) (h2 : OSpec.OpenSpecialAll9) : Open24Rupert :=
  open24Rupert_of_ob1HoleCore_All8 h1 (OSpec.openSpecialAll9_iff_All8.1 h2)

/-- [PROVED] `OB1OpenEmpty` + `OSpec.OpenSpecialAll9` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1OpenEmpty_All9 (h1 : OB1OpenEmpty) (h2 : OSpec.OpenSpecialAll9) : Open24Rupert :=
  open24Rupert_of_ob1OpenEmpty_All8 h1 (OSpec.openSpecialAll9_iff_All8.1 h2)

end Minimality.T24.Cell
