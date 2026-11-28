module

public import Minimality.Type24OffOB1All9

/-!
# Type 24 off-`OB1`: four more letter-only view classes, first level an integer combination of edge vectors (job OFFT)

nopert229 notes/RESMAP-OFFOB1.md section OFFT.

After OFFS (`Type24OffOB1All9.lean`) the pieces of `J64GL8` keep 18 sampled residue points (17 on `R25bb`, 1 on `GLw24`),
13 of them without a view whose first level is a sum of two edge vectors.  Here the first level is an integer
combination of up to three edge vectors, supplied as a `Lev.free` level (every sign it gives is a letter); the other two
levels are `x 0 - x 1`, `x 0 - x 2` and are never reached (no facet or rim ties).  Four classes (`OfftA` .. `OfftD`,
three views): the nine signs of the facet normals along the first level and the strict order of the rim vertices
along it (letters only; the rim order along the first level makes the rim unimodal, checked by `decide`).

`J64GL9` is `J64GL8` with `OfftNone` (none of the classes); `Q45ResWAll11` is `Q45ResWAll10` with `J64RightG9`;
`openSpecialAll11_iff_All10`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section OFFT
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

/-- First level of the view `-(x0-x2)+2(x3-x4)` of the classes `Offt*` (levels `x 0 - x 1`, `x 0 - x 2` are never reached). -/
noncomputable def offtW1 (x : Fin 7 → ℝ³) : ℝ³ := -(x 0 - x 2) + (2 : ℝ) • (x 3 - x 4)

/-- First level of the view `-(x0-x1)-2(x3-x4)+(x3-x6)` of the classes `Offt*` (levels `x 0 - x 1`, `x 0 - x 2` are never reached). -/
noncomputable def offtW2 (x : Fin 7 → ℝ³) : ℝ³ := -(x 0 - x 1) - (2 : ℝ) • (x 3 - x 4) + (x 3 - x 6)

/-- First level of the view `-2(x0-x1)+(x1-x4)` of the classes `Offt*` (levels `x 0 - x 1`, `x 0 - x 2` are never reached). -/
noncomputable def offtW3 (x : Fin 7 → ℝ³) : ℝ³ := -(2 : ℝ) • (x 0 - x 1) + (x 1 - x 4)

/-- Rim `2 5 3 6` of class `OfftA`. -/
def offt_rimA : ZMod 4 → Fin 7 := ![2, 5, 3, 6]

/-- Up facets of class `OfftA`. -/
def offt_UA : Finset (Fin 9) := {6, 7}
/-- Down facets of class `OfftA`. -/
def offt_DnA : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 8}

/-- **Class `OfftA`** of the view `(-(x0-x2)+2(x3-x4), x 0 - x 1, x 0 - x 2)`: the nine facet signs along the first level `offtW1 x` and the rim order along it (letters only). -/
def OfftA {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 0, offtW1 x⟫ < 0 ∧
    ⟪F.N 1, offtW1 x⟫ < 0 ∧
    ⟪F.N 2, offtW1 x⟫ < 0 ∧
    ⟪F.N 3, offtW1 x⟫ < 0 ∧
    ⟪F.N 4, offtW1 x⟫ < 0 ∧
    ⟪F.N 5, offtW1 x⟫ < 0 ∧
    0 < ⟪F.N 6, offtW1 x⟫ ∧
    0 < ⟪F.N 7, offtW1 x⟫ ∧
    ⟪F.N 8, offtW1 x⟫ < 0 ∧
    ⟪x 5, offtW1 x⟫ < ⟪x 3, offtW1 x⟫ ∧
    ⟪x 3, offtW1 x⟫ < ⟪x 6, offtW1 x⟫ ∧
    ⟪x 6, offtW1 x⟫ < ⟪x 2, offtW1 x⟫

set_option maxHeartbeats 1000000 in
/-- **`OFFT-1`**: the letters `OfftA` make `(-(x0-x2)+2(x3-x4), x 0 - x 1, x 0 - x 2)` a lex cell (rim `2 5 3 6`). -/
theorem offt_lexAny_A (F : S0xFac 9 s0x_S24 x) (h : OfftA F) : Gen.LexAny F := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, r0, r1, r2⟩ := h
  exact lexAny_of_view F ![.free, .pair 0 1, .pair 0 2] ![offtW1 x, 0, 0] offt_rimA offt_UA offt_DnA
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (3, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos), (7, 0, .pos), (8, 0, .neg)] ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ [] trivial [] trivial
    [[(5, 3)], [(3, 6)], [(6, 2)]] ⟨lexLt3_of_lt (by show ⟪x 5, offtW1 x⟫ < ⟪x 3, offtW1 x⟫; exact r0), lexLt3_of_lt (by show ⟪x 3, offtW1 x⟫ < ⟪x 6, offtW1 x⟫; exact r1), lexLt3_of_lt (by show ⟪x 6, offtW1 x⟫ < ⟪x 2, offtW1 x⟫; exact r2)⟩ (by decide)

/-- Rim `2 5 3 6` of class `OfftB`. -/
def offt_rimB : ZMod 4 → Fin 7 := ![2, 5, 3, 6]

/-- Up facets of class `OfftB`. -/
def offt_UB : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 8}
/-- Down facets of class `OfftB`. -/
def offt_DnB : Finset (Fin 9) := {6, 7}

/-- **Class `OfftB`** of the view `(-(x0-x1)-2(x3-x4)+(x3-x6), x 0 - x 1, x 0 - x 2)`: the nine facet signs along the first level `offtW2 x` and the rim order along it (letters only). -/
def OfftB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, offtW2 x⟫ ∧
    0 < ⟪F.N 1, offtW2 x⟫ ∧
    0 < ⟪F.N 2, offtW2 x⟫ ∧
    0 < ⟪F.N 3, offtW2 x⟫ ∧
    0 < ⟪F.N 4, offtW2 x⟫ ∧
    0 < ⟪F.N 5, offtW2 x⟫ ∧
    ⟪F.N 6, offtW2 x⟫ < 0 ∧
    ⟪F.N 7, offtW2 x⟫ < 0 ∧
    0 < ⟪F.N 8, offtW2 x⟫ ∧
    ⟪x 2, offtW2 x⟫ < ⟪x 6, offtW2 x⟫ ∧
    ⟪x 6, offtW2 x⟫ < ⟪x 3, offtW2 x⟫ ∧
    ⟪x 3, offtW2 x⟫ < ⟪x 5, offtW2 x⟫

set_option maxHeartbeats 1000000 in
/-- **`OFFT-2`**: the letters `OfftB` make `(-(x0-x1)-2(x3-x4)+(x3-x6), x 0 - x 1, x 0 - x 2)` a lex cell (rim `2 5 3 6`). -/
theorem offt_lexAny_B (F : S0xFac 9 s0x_S24 x) (h : OfftB F) : Gen.LexAny F := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, r0, r1, r2⟩ := h
  exact lexAny_of_view F ![.free, .pair 0 1, .pair 0 2] ![offtW2 x, 0, 0] offt_rimB offt_UB offt_DnB
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .pos), (3, 0, .pos), (4, 0, .pos), (5, 0, .pos), (6, 0, .neg), (7, 0, .neg), (8, 0, .pos)] ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ [] trivial [] trivial
    [[(2, 6)], [(6, 3)], [(3, 5)]] ⟨lexLt3_of_lt (by show ⟪x 2, offtW2 x⟫ < ⟪x 6, offtW2 x⟫; exact r0), lexLt3_of_lt (by show ⟪x 6, offtW2 x⟫ < ⟪x 3, offtW2 x⟫; exact r1), lexLt3_of_lt (by show ⟪x 3, offtW2 x⟫ < ⟪x 5, offtW2 x⟫; exact r2)⟩ (by decide)

/-- Rim `0 1 6 3 5` of class `OfftC`. -/
def offt_rimC : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]

/-- Up facets of class `OfftC`. -/
def offt_UC : Finset (Fin 9) := {1, 3, 4, 8}
/-- Down facets of class `OfftC`. -/
def offt_DnC : Finset (Fin 9) := {0, 2, 5, 6, 7}

/-- **Class `OfftC`** of the view `(-(x0-x1)-2(x3-x4)+(x3-x6), x 0 - x 1, x 0 - x 2)`: the nine facet signs along the first level `offtW2 x` and the rim order along it (letters only). -/
def OfftC {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 0, offtW2 x⟫ < 0 ∧
    0 < ⟪F.N 1, offtW2 x⟫ ∧
    ⟪F.N 2, offtW2 x⟫ < 0 ∧
    0 < ⟪F.N 3, offtW2 x⟫ ∧
    0 < ⟪F.N 4, offtW2 x⟫ ∧
    ⟪F.N 5, offtW2 x⟫ < 0 ∧
    ⟪F.N 6, offtW2 x⟫ < 0 ∧
    ⟪F.N 7, offtW2 x⟫ < 0 ∧
    0 < ⟪F.N 8, offtW2 x⟫ ∧
    ⟪x 5, offtW2 x⟫ < ⟪x 3, offtW2 x⟫ ∧
    ⟪x 3, offtW2 x⟫ < ⟪x 6, offtW2 x⟫ ∧
    ⟪x 6, offtW2 x⟫ < ⟪x 1, offtW2 x⟫ ∧
    ⟪x 1, offtW2 x⟫ < ⟪x 0, offtW2 x⟫

set_option maxHeartbeats 1000000 in
/-- **`OFFT-3`**: the letters `OfftC` make `(-(x0-x1)-2(x3-x4)+(x3-x6), x 0 - x 1, x 0 - x 2)` a lex cell (rim `0 1 6 3 5`). -/
theorem offt_lexAny_C (F : S0xFac 9 s0x_S24 x) (h : OfftC F) : Gen.LexAny F := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, r0, r1, r2, r3⟩ := h
  exact lexAny_of_view F ![.free, .pair 0 1, .pair 0 2] ![offtW2 x, 0, 0] offt_rimC offt_UC offt_DnC
    [(0, 0, .neg), (1, 0, .pos), (2, 0, .neg), (3, 0, .pos), (4, 0, .pos), (5, 0, .neg), (6, 0, .neg), (7, 0, .neg), (8, 0, .pos)] ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ [] trivial [] trivial
    [[(5, 3)], [(3, 6)], [(6, 1)], [(1, 0)]] ⟨lexLt3_of_lt (by show ⟪x 5, offtW2 x⟫ < ⟪x 3, offtW2 x⟫; exact r0), lexLt3_of_lt (by show ⟪x 3, offtW2 x⟫ < ⟪x 6, offtW2 x⟫; exact r1), lexLt3_of_lt (by show ⟪x 6, offtW2 x⟫ < ⟪x 1, offtW2 x⟫; exact r2), lexLt3_of_lt (by show ⟪x 1, offtW2 x⟫ < ⟪x 0, offtW2 x⟫; exact r3)⟩ (by decide)

/-- Rim `0 5 3 6` of class `OfftD`. -/
def offt_rimD : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

/-- Up facets of class `OfftD`. -/
def offt_UD : Finset (Fin 9) := {0, 1, 2, 5, 6, 7}
/-- Down facets of class `OfftD`. -/
def offt_DnD : Finset (Fin 9) := {3, 4, 8}

/-- **Class `OfftD`** of the view `(-2(x0-x1)+(x1-x4), x 0 - x 1, x 0 - x 2)`: the nine facet signs along the first level `offtW3 x` and the rim order along it (letters only). -/
def OfftD {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, offtW3 x⟫ ∧
    0 < ⟪F.N 1, offtW3 x⟫ ∧
    0 < ⟪F.N 2, offtW3 x⟫ ∧
    ⟪F.N 3, offtW3 x⟫ < 0 ∧
    ⟪F.N 4, offtW3 x⟫ < 0 ∧
    0 < ⟪F.N 5, offtW3 x⟫ ∧
    0 < ⟪F.N 6, offtW3 x⟫ ∧
    0 < ⟪F.N 7, offtW3 x⟫ ∧
    ⟪F.N 8, offtW3 x⟫ < 0 ∧
    ⟪x 3, offtW3 x⟫ < ⟪x 6, offtW3 x⟫ ∧
    ⟪x 6, offtW3 x⟫ < ⟪x 0, offtW3 x⟫ ∧
    ⟪x 0, offtW3 x⟫ < ⟪x 5, offtW3 x⟫

set_option maxHeartbeats 1000000 in
/-- **`OFFT-4`**: the letters `OfftD` make `(-2(x0-x1)+(x1-x4), x 0 - x 1, x 0 - x 2)` a lex cell (rim `0 5 3 6`). -/
theorem offt_lexAny_D (F : S0xFac 9 s0x_S24 x) (h : OfftD F) : Gen.LexAny F := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, r0, r1, r2⟩ := h
  exact lexAny_of_view F ![.free, .pair 0 1, .pair 0 2] ![offtW3 x, 0, 0] offt_rimD offt_UD offt_DnD
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .pos), (3, 0, .neg), (4, 0, .neg), (5, 0, .pos), (6, 0, .pos), (7, 0, .pos), (8, 0, .neg)] ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ [] trivial [] trivial
    [[(3, 6)], [(6, 0)], [(0, 5)]] ⟨lexLt3_of_lt (by show ⟪x 3, offtW3 x⟫ < ⟪x 6, offtW3 x⟫; exact r0), lexLt3_of_lt (by show ⟪x 6, offtW3 x⟫ < ⟪x 0, offtW3 x⟫; exact r1), lexLt3_of_lt (by show ⟪x 0, offtW3 x⟫ < ⟪x 5, offtW3 x⟫; exact r2)⟩ (by decide)


/-- None of the four classes of OFFT. -/
def OfftNone {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ¬ OfftA F ∧ ¬ OfftB F ∧ ¬ OfftC F ∧ ¬ OfftD F

/-! ## `J64GL9`: all `J64GL` pieces without the OFFT classes -/

/-- **`J64GL8` without the OFFT classes**: none of the classes (`OfftNone`; they are letters only, so no `J64GL`
premise is used).  The pieces stay as in `J64GL8`. -/
def J64GL9 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64GL8 F ∧ OfftNone F

/-- [PROVED] **Without a lex cell, `J64GL8 ⊆ J64GL9`** (`OFFT-1` .. `OFFT-4`). -/
theorem offt_GL9_of {F : S0xFac 9 s0x_S24 x} (hL : ¬ Gen.LexAny F) (h : J64GL8 F) : J64GL9 F :=
  ⟨h, ⟨fun hA => hL (offt_lexAny_A F hA), fun hB => hL (offt_lexAny_B F hB),
    fun hC => hL (offt_lexAny_C F hC), fun hD => hL (offt_lexAny_D F hD)⟩⟩

/-- [PROVED] `J64GL9 ⊆ J64GL8` (no hypotheses). -/
theorem offt_GL8_of9 {F : S0xFac 9 s0x_S24 x} (h : J64GL9 F) : J64GL8 F := h.1

/-- `J64GL9` on both sides (the `64` tie and, through `π24`, the `52` tie). -/
def J64RightG9 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64GL9 F ∧ J64GL9 (Sym.sym24 F)

/-- [PROVED] **Without a lex cell, `J64RightG8 ⊆ J64RightG9`**. -/
theorem offt_rightG9_of {F : S0xFac 9 s0x_S24 x} (hL : ¬ Gen.LexAny F) (h : J64RightG8 F) : J64RightG9 F :=
  ⟨offt_GL9_of hL h.1, offt_GL9_of (fun h' => hL (Sym.lexAny_sym F h')) h.2⟩

/-- [PROVED] `J64RightG9 ⊆ J64RightG8`. -/
theorem offt_rightG8_of9 {F : S0xFac 9 s0x_S24 x} (h : J64RightG9 F) : J64RightG8 F :=
  ⟨offt_GL8_of9 h.1, offt_GL8_of9 h.2⟩

end OFFT

/-! ## The combined residue `Q45ResWAll11` -/

/-- [OPEN residue] **`Q45ResWAll10` with the OFFT classes removed from all `J64GL` pieces** (`J64RightG9` for
`J64RightG8`; nopert229 notes/RESMAP-OFFOB1.md OFFT). -/
def Q45ResWAll11 (F : S0xFac 9 s0x_S24 x) : Prop :=
  NoWall45 x ∧ NoK0S3 F ∧ Q45ResWR33 F ∧ Q45ResWR34 F ∧ Q45ResWR24 F ∧
    (Q45ResWR31 F ∧ J64RightG9 F ∧ J64JL3 F ∧ J64JL3 (Sym.sym24 F)) ∧
    (Q45ResWR9 F ∧ K0S3TieRes F ∧ K0V61Res F ∧ K0E12GRes F)

/-- [PROVED] On the hole, `Q45ResWAll10 ⊆ Q45ResWAll11`. -/
theorem q45ResWAll11_of_all10 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll10 F) (hF : HoleFull x F) :
    Q45ResWAll11 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, offt_rightG9_of hF.1.2.2.2.1 hG, hJ, hJs⟩, hK⟩

/-- [PROVED] `Q45ResWAll11 ⊆ Q45ResWAll10` (no hypotheses). -/
theorem q45ResWAll10_of_all11 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll11 F) : Q45ResWAll10 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, offt_rightG8_of9 hG, hJ, hJs⟩, hK⟩

/-- [PROVED] Under the frame signs, `¬ OB1 x` and `HoleFull x F`, every `Q45ResWR2U` point lies in `Q45ResWAll11`. -/
theorem q45ResWAll11_of_R2U {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hr : Q45ResWR2U F) (hF : HoleFull x F) : Q45ResWAll11 F :=
  q45ResWAll11_of_all10 (q45ResWAll10_of_R2U hO h4 h5 b1 b2 b3 b4 hr hF) hF

/-- [OPEN] **The combined off-`OB1` Prop at `Q45ResWAll11`** (equivalent: `openSpecialAll11_iff_All10`). -/
def OpenSpecialAll11 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWAll11 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialAll11 ↔ OpenSpecialAll10`. -/
theorem openSpecialAll11_iff_All10 : OpenSpecialAll11 ↔ OpenSpecialAll10 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWAll11_of_all10 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWAll10_of_all11 hr) hF⟩

/-- [PROVED] `OpenSpecialAll11 ↔ OpenSpecialR2U`. -/
theorem openSpecialAll11_iff_R2U : OpenSpecialAll11 ↔ OpenSpecialR2U :=
  openSpecialAll11_iff_All10.trans openSpecialAll10_iff_R2U

/-- [PROVED] `OpenSpecialAll11 → OpenSpecialQU`. -/
theorem openSpecialQU_of_All11 (h : OpenSpecialAll11) : OpenSpecialQU :=
  openSpecialQU_of_All10 (openSpecialAll11_iff_All10.1 h)

/-- [PROVED] Generic + combined special (`OpenSpecialAll11`) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_All11 (h1 : OpenOB1) (h2 : OpenSpecialAll11) : Open24Rupert :=
  open24Rupert_of_split_All10 h1 (openSpecialAll11_iff_All10.1 h2)

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialAll11`. -/
theorem open24Rupert_of_cellCoverEmpty28_All11 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialAll11) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_All10 hN (OSpec.openSpecialAll11_iff_All10.1 hS)

/-- [PROVED] `OB1HoleCore` + `OSpec.OpenSpecialAll11` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1HoleCore_All11 (h1 : OB1HoleCore) (h2 : OSpec.OpenSpecialAll11) : Open24Rupert :=
  open24Rupert_of_ob1HoleCore_All10 h1 (OSpec.openSpecialAll11_iff_All10.1 h2)

/-- [PROVED] `OB1OpenEmpty` + `OSpec.OpenSpecialAll11` assemble to `Open24Rupert`. -/
theorem open24Rupert_of_ob1OpenEmpty_All11 (h1 : OB1OpenEmpty) (h2 : OSpec.OpenSpecialAll11) : Open24Rupert :=
  open24Rupert_of_ob1OpenEmpty_All10 h1 (OSpec.openSpecialAll11_iff_All10.1 h2)

end Minimality.T24.Cell
