module

public import Minimality.Type24OffOB1All8

/-!
# Type 24 off-`OB1`: four more letter-only view classes with a free first level (job OFFS)

nopert229 notes/RESMAP-OFFOB1.md section OFFS.

After OFFY (`Type24OffOB1All8.lean`) the pieces `R25z`, `R25bb`, `GLw25`, `GLw24` of `J64GL7` keep 93 sampled residue
points, 90 of them without a lex view built from edge vectors and facet normals.  Here the first level is a sum
of two edge vectors, supplied as a `Lev.free` level (every sign it gives is a letter), the other levels are
`x 0 - x 1`, `x 0 - x 2`.  Six classes (`OffsA` .. `OffsF`): the nine signs of the facet normals along the first level
(two are equalities, decided on level 2 by membership), and the rim order along it (one tie, broken by `x 0 - x 1`
as a letter).  Letters only; no `J64GL` premise is used.

`J64GL8` is `J64GL7` with `OffsNone` (none of the classes); `Q45ResWAll10` is `Q45ResWAll9` with `J64RightG8`;
`openSpecialAll10_iff_All9`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section OFFS
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

/-- First level of the view `(x0-x5)+(x2-x6)` of class `OffsA`. -/
noncomputable def offsW1 (x : Fin 7 → ℝ³) : ℝ³ := (x 0 - x 5) + (x 2 - x 6)

/-- First level of the view `(x0-x2)+(x6-x4)` of class `OffsB`. -/
noncomputable def offsW2 (x : Fin 7 → ℝ³) : ℝ³ := (x 0 - x 2) + (x 6 - x 4)

/-- First level of the view `(x1-x3)+(x5-x6)` of class `OffsC`. -/
noncomputable def offsW3 (x : Fin 7 → ℝ³) : ℝ³ := (x 1 - x 3) + (x 5 - x 6)

/-- First level of the view `(x1-x5)+(x2-x5)` of class `OffsD`. -/
noncomputable def offsW4 (x : Fin 7 → ℝ³) : ℝ³ := (x 1 - x 5) + (x 2 - x 5)

/-- First level of the view `(x0-x2)+(x4-x3)` of class `OffsE`. -/
noncomputable def offsW5 (x : Fin 7 → ℝ³) : ℝ³ := (x 0 - x 2) + (x 4 - x 3)

/-- First level of the view `(x1-x4)+(x6-x4)` of class `OffsF`. -/
noncomputable def offsW6 (x : Fin 7 → ℝ³) : ℝ³ := (x 1 - x 4) + (x 6 - x 4)

/-- Rim `2 3 4 6` of class `OffsA`. -/
def offs_rimA : ZMod 4 → Fin 7 := ![2, 3, 4, 6]

/-- Up facets of class `OffsA`. -/
def offs_UA : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 6}
/-- Down facets of class `OffsA`. -/
def offs_DnA : Finset (Fin 9) := {7, 8}

/-- **Class `OffsA`** of the view `((x0-x5)+(x2-x6), x 0 - x 1, x 0 - x 2)`: the nine facet signs along the first level `offsW1 x`, and the rim order along it (letters only). -/
def OffsA {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, offsW1 x⟫ ∧
    0 < ⟪F.N 1, offsW1 x⟫ ∧
    0 < ⟪F.N 2, offsW1 x⟫ ∧
    0 < ⟪F.N 3, offsW1 x⟫ ∧
    ⟪F.N 4, offsW1 x⟫ = 0 ∧
    0 < ⟪F.N 5, offsW1 x⟫ ∧
    0 < ⟪F.N 6, offsW1 x⟫ ∧
    ⟪F.N 7, offsW1 x⟫ < 0 ∧
    ⟪F.N 8, offsW1 x⟫ < 0 ∧
    ⟪x 6, offsW1 x⟫ < ⟪x 2, offsW1 x⟫ ∧
    ⟪x 2, offsW1 x⟫ < ⟪x 3, offsW1 x⟫ ∧
    ⟪x 3, offsW1 x⟫ = ⟪x 4, offsW1 x⟫ ∧
    ⟪x 3, x 0 - x 1⟫ < ⟪x 4, x 0 - x 1⟫

set_option maxHeartbeats 1000000 in
/-- **`OFFS-1`**: the letters `OffsA` make `((x0-x5)+(x2-x6), x 0 - x 1, x 0 - x 2)` a lex cell (rim `2 3 4 6`). -/
private theorem offs_lexAny_A (F : S0xFac 9 s0x_S24 x) (h : OffsA F) : Gen.LexAny F := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, r62, r23, r34, s34⟩ := h
  exact lexAny_of_view F ![.free, .pair 0 1, .pair 0 2] ![offsW1 x, 0, 0] offs_rimA offs_UA offs_DnA
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .pos), (3, 0, .pos), (4, 0, .zero), (5, 0, .pos), (6, 0, .pos), (7, 0, .neg), (8, 0, .neg)] ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ [] trivial [] trivial
    [[(6, 2)], [(2, 3)], [(3, 4)]] ⟨lexLt3_of_lt (by show ⟪x 6, offsW1 x⟫ < ⟪x 2, offsW1 x⟫; exact r62), lexLt3_of_lt (by show ⟪x 2, offsW1 x⟫ < ⟪x 3, offsW1 x⟫; exact r23), lexLt3_of_eq_lt (by show ⟪x 3, offsW1 x⟫ = ⟪x 4, offsW1 x⟫; exact r34) (by show ⟪x 3, x 0 - x 1⟫ < ⟪x 4, x 0 - x 1⟫; exact s34)⟩ (by decide)

/-- Rim `2 5 3 6` of class `OffsB`. -/
def offs_rimB : ZMod 4 → Fin 7 := ![2, 5, 3, 6]

/-- Up facets of class `OffsB`. -/
def offs_UB : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 8}
/-- Down facets of class `OffsB`. -/
def offs_DnB : Finset (Fin 9) := {6, 7}

/-- **Class `OffsB`** of the view `((x0-x2)+(x6-x4), x 0 - x 1, x 0 - x 2)`: the nine facet signs along the first level `offsW2 x`, and the rim order along it (letters only). -/
def OffsB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, offsW2 x⟫ ∧
    0 < ⟪F.N 1, offsW2 x⟫ ∧
    ⟪F.N 2, offsW2 x⟫ = 0 ∧
    0 < ⟪F.N 3, offsW2 x⟫ ∧
    0 < ⟪F.N 4, offsW2 x⟫ ∧
    0 < ⟪F.N 5, offsW2 x⟫ ∧
    ⟪F.N 6, offsW2 x⟫ < 0 ∧
    ⟪F.N 7, offsW2 x⟫ < 0 ∧
    0 < ⟪F.N 8, offsW2 x⟫ ∧
    ⟪x 2, offsW2 x⟫ < ⟪x 6, offsW2 x⟫ ∧
    ⟪x 6, offsW2 x⟫ < ⟪x 3, offsW2 x⟫ ∧
    ⟪x 3, offsW2 x⟫ = ⟪x 5, offsW2 x⟫ ∧
    ⟪x 3, x 0 - x 1⟫ < ⟪x 5, x 0 - x 1⟫

set_option maxHeartbeats 1000000 in
/-- **`OFFS-2`**: the letters `OffsB` make `((x0-x2)+(x6-x4), x 0 - x 1, x 0 - x 2)` a lex cell (rim `2 5 3 6`). -/
private theorem offs_lexAny_B (F : S0xFac 9 s0x_S24 x) (h : OffsB F) : Gen.LexAny F := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, r26, r63, r35, s35⟩ := h
  exact lexAny_of_view F ![.free, .pair 0 1, .pair 0 2] ![offsW2 x, 0, 0] offs_rimB offs_UB offs_DnB
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .zero), (3, 0, .pos), (4, 0, .pos), (5, 0, .pos), (6, 0, .neg), (7, 0, .neg), (8, 0, .pos)] ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ [] trivial [] trivial
    [[(2, 6)], [(6, 3)], [(3, 5)]] ⟨lexLt3_of_lt (by show ⟪x 2, offsW2 x⟫ < ⟪x 6, offsW2 x⟫; exact r26), lexLt3_of_lt (by show ⟪x 6, offsW2 x⟫ < ⟪x 3, offsW2 x⟫; exact r63), lexLt3_of_eq_lt (by show ⟪x 3, offsW2 x⟫ = ⟪x 5, offsW2 x⟫; exact r35) (by show ⟪x 3, x 0 - x 1⟫ < ⟪x 5, x 0 - x 1⟫; exact s35)⟩ (by decide)

/-- Rim `2 3 4 6` of class `OffsC`. -/
def offs_rimC : ZMod 4 → Fin 7 := ![2, 3, 4, 6]

/-- Up facets of class `OffsC`. -/
def offs_UC : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 6}
/-- Down facets of class `OffsC`. -/
def offs_DnC : Finset (Fin 9) := {7, 8}

/-- **Class `OffsC`** of the view `((x1-x3)+(x5-x6), x 0 - x 1, x 0 - x 2)`: the nine facet signs along the first level `offsW3 x`, and the rim order along it (letters only). -/
def OffsC {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, offsW3 x⟫ ∧
    0 < ⟪F.N 1, offsW3 x⟫ ∧
    0 < ⟪F.N 2, offsW3 x⟫ ∧
    0 < ⟪F.N 3, offsW3 x⟫ ∧
    0 < ⟪F.N 4, offsW3 x⟫ ∧
    0 < ⟪F.N 5, offsW3 x⟫ ∧
    0 < ⟪F.N 6, offsW3 x⟫ ∧
    ⟪F.N 7, offsW3 x⟫ < 0 ∧
    ⟪F.N 8, offsW3 x⟫ < 0 ∧
    ⟪x 6, offsW3 x⟫ < ⟪x 2, offsW3 x⟫ ∧
    ⟪x 2, offsW3 x⟫ < ⟪x 3, offsW3 x⟫ ∧
    ⟪x 3, offsW3 x⟫ < ⟪x 4, offsW3 x⟫

set_option maxHeartbeats 1000000 in
/-- **`OFFS-3`**: the letters `OffsC` make `((x1-x3)+(x5-x6), x 0 - x 1, x 0 - x 2)` a lex cell (rim `2 3 4 6`). -/
private theorem offs_lexAny_C (F : S0xFac 9 s0x_S24 x) (h : OffsC F) : Gen.LexAny F := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, r62, r23, r34⟩ := h
  exact lexAny_of_view F ![.free, .pair 0 1, .pair 0 2] ![offsW3 x, 0, 0] offs_rimC offs_UC offs_DnC
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .pos), (3, 0, .pos), (4, 0, .pos), (5, 0, .pos), (6, 0, .pos), (7, 0, .neg), (8, 0, .neg)] ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ [] trivial [] trivial
    [[(6, 2)], [(2, 3)], [(3, 4)]] ⟨lexLt3_of_lt (by show ⟪x 6, offsW3 x⟫ < ⟪x 2, offsW3 x⟫; exact r62), lexLt3_of_lt (by show ⟪x 2, offsW3 x⟫ < ⟪x 3, offsW3 x⟫; exact r23), lexLt3_of_lt (by show ⟪x 3, offsW3 x⟫ < ⟪x 4, offsW3 x⟫; exact r34)⟩ (by decide)

/-- Rim `0 2 6 4` of class `OffsD`. -/
def offs_rimD : ZMod 4 → Fin 7 := ![0, 2, 6, 4]

/-- Up facets of class `OffsD`. -/
def offs_UD : Finset (Fin 9) := {0, 1, 4, 5}
/-- Down facets of class `OffsD`. -/
def offs_DnD : Finset (Fin 9) := {2, 3, 6, 7, 8}

/-- **Class `OffsD`** of the view `((x1-x5)+(x2-x5), x 0 - x 1, x 0 - x 2)`: the nine facet signs along the first level `offsW4 x`, and the rim order along it (letters only). -/
def OffsD {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, offsW4 x⟫ ∧
    0 < ⟪F.N 1, offsW4 x⟫ ∧
    ⟪F.N 2, offsW4 x⟫ < 0 ∧
    ⟪F.N 3, offsW4 x⟫ < 0 ∧
    0 < ⟪F.N 4, offsW4 x⟫ ∧
    0 < ⟪F.N 5, offsW4 x⟫ ∧
    ⟪F.N 6, offsW4 x⟫ < 0 ∧
    ⟪F.N 7, offsW4 x⟫ < 0 ∧
    ⟪F.N 8, offsW4 x⟫ < 0 ∧
    ⟪x 4, offsW4 x⟫ < ⟪x 0, offsW4 x⟫ ∧
    ⟪x 0, offsW4 x⟫ < ⟪x 2, offsW4 x⟫ ∧
    ⟪x 2, offsW4 x⟫ < ⟪x 6, offsW4 x⟫

set_option maxHeartbeats 1000000 in
/-- **`OFFS-4`**: the letters `OffsD` make `((x1-x5)+(x2-x5), x 0 - x 1, x 0 - x 2)` a lex cell (rim `0 2 6 4`). -/
private theorem offs_lexAny_D (F : S0xFac 9 s0x_S24 x) (h : OffsD F) : Gen.LexAny F := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, r40, r02, r26⟩ := h
  exact lexAny_of_view F ![.free, .pair 0 1, .pair 0 2] ![offsW4 x, 0, 0] offs_rimD offs_UD offs_DnD
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .neg), (3, 0, .neg), (4, 0, .pos), (5, 0, .pos), (6, 0, .neg), (7, 0, .neg), (8, 0, .neg)] ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ [] trivial [] trivial
    [[(4, 0)], [(0, 2)], [(2, 6)]] ⟨lexLt3_of_lt (by show ⟪x 4, offsW4 x⟫ < ⟪x 0, offsW4 x⟫; exact r40), lexLt3_of_lt (by show ⟪x 0, offsW4 x⟫ < ⟪x 2, offsW4 x⟫; exact r02), lexLt3_of_lt (by show ⟪x 2, offsW4 x⟫ < ⟪x 6, offsW4 x⟫; exact r26)⟩ (by decide)

/-- Rim `2 5 3 6` of class `OffsE`. -/
def offs_rimE : ZMod 4 → Fin 7 := ![2, 5, 3, 6]

/-- Up facets of class `OffsE`. -/
def offs_UE : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 8}
/-- Down facets of class `OffsE`. -/
def offs_DnE : Finset (Fin 9) := {6, 7}

/-- **Class `OffsE`** of the view `((x0-x2)+(x4-x3), x 0 - x 1, x 0 - x 2)`: the nine facet signs along the first level `offsW5 x`, and the rim order along it (letters only). -/
def OffsE {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, offsW5 x⟫ ∧
    0 < ⟪F.N 1, offsW5 x⟫ ∧
    0 < ⟪F.N 2, offsW5 x⟫ ∧
    0 < ⟪F.N 3, offsW5 x⟫ ∧
    0 < ⟪F.N 4, offsW5 x⟫ ∧
    0 < ⟪F.N 5, offsW5 x⟫ ∧
    ⟪F.N 6, offsW5 x⟫ < 0 ∧
    ⟪F.N 7, offsW5 x⟫ < 0 ∧
    0 < ⟪F.N 8, offsW5 x⟫ ∧
    ⟪x 2, offsW5 x⟫ < ⟪x 6, offsW5 x⟫ ∧
    ⟪x 6, offsW5 x⟫ < ⟪x 3, offsW5 x⟫ ∧
    ⟪x 3, offsW5 x⟫ < ⟪x 5, offsW5 x⟫

set_option maxHeartbeats 1000000 in
/-- **`OFFS-5`**: the letters `OffsE` make `((x0-x2)+(x4-x3), x 0 - x 1, x 0 - x 2)` a lex cell (rim `2 5 3 6`). -/
private theorem offs_lexAny_E (F : S0xFac 9 s0x_S24 x) (h : OffsE F) : Gen.LexAny F := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, r26, r63, r35⟩ := h
  exact lexAny_of_view F ![.free, .pair 0 1, .pair 0 2] ![offsW5 x, 0, 0] offs_rimE offs_UE offs_DnE
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .pos), (3, 0, .pos), (4, 0, .pos), (5, 0, .pos), (6, 0, .neg), (7, 0, .neg), (8, 0, .pos)] ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ [] trivial [] trivial
    [[(2, 6)], [(6, 3)], [(3, 5)]] ⟨lexLt3_of_lt (by show ⟪x 2, offsW5 x⟫ < ⟪x 6, offsW5 x⟫; exact r26), lexLt3_of_lt (by show ⟪x 6, offsW5 x⟫ < ⟪x 3, offsW5 x⟫; exact r63), lexLt3_of_lt (by show ⟪x 3, offsW5 x⟫ < ⟪x 5, offsW5 x⟫; exact r35)⟩ (by decide)

/-- Rim `0 5 2 6` of class `OffsF`. -/
def offs_rimF : ZMod 4 → Fin 7 := ![0, 5, 2, 6]

/-- Up facets of class `OffsF`. -/
def offs_UF : Finset (Fin 9) := {0, 1, 2, 5}
/-- Down facets of class `OffsF`. -/
def offs_DnF : Finset (Fin 9) := {3, 4, 6, 7, 8}

/-- **Class `OffsF`** of the view `((x1-x4)+(x6-x4), x 0 - x 1, x 0 - x 2)`: the nine facet signs along the first level `offsW6 x`, and the rim order along it (letters only). -/
def OffsF {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, offsW6 x⟫ ∧
    0 < ⟪F.N 1, offsW6 x⟫ ∧
    0 < ⟪F.N 2, offsW6 x⟫ ∧
    ⟪F.N 3, offsW6 x⟫ < 0 ∧
    ⟪F.N 4, offsW6 x⟫ < 0 ∧
    0 < ⟪F.N 5, offsW6 x⟫ ∧
    ⟪F.N 6, offsW6 x⟫ < 0 ∧
    ⟪F.N 7, offsW6 x⟫ < 0 ∧
    ⟪F.N 8, offsW6 x⟫ < 0 ∧
    ⟪x 5, offsW6 x⟫ < ⟪x 0, offsW6 x⟫ ∧
    ⟪x 0, offsW6 x⟫ < ⟪x 6, offsW6 x⟫ ∧
    ⟪x 6, offsW6 x⟫ < ⟪x 2, offsW6 x⟫

set_option maxHeartbeats 1000000 in
/-- **`OFFS-6`**: the letters `OffsF` make `((x1-x4)+(x6-x4), x 0 - x 1, x 0 - x 2)` a lex cell (rim `0 5 2 6`). -/
private theorem offs_lexAny_F (F : S0xFac 9 s0x_S24 x) (h : OffsF F) : Gen.LexAny F := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, r50, r06, r62⟩ := h
  exact lexAny_of_view F ![.free, .pair 0 1, .pair 0 2] ![offsW6 x, 0, 0] offs_rimF offs_UF offs_DnF
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .pos), (3, 0, .neg), (4, 0, .neg), (5, 0, .pos), (6, 0, .neg), (7, 0, .neg), (8, 0, .neg)] ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ [] trivial [] trivial
    [[(5, 0)], [(0, 6)], [(6, 2)]] ⟨lexLt3_of_lt (by show ⟪x 5, offsW6 x⟫ < ⟪x 0, offsW6 x⟫; exact r50), lexLt3_of_lt (by show ⟪x 0, offsW6 x⟫ < ⟪x 6, offsW6 x⟫; exact r06), lexLt3_of_lt (by show ⟪x 6, offsW6 x⟫ < ⟪x 2, offsW6 x⟫; exact r62)⟩ (by decide)

/-- None of the six classes of OFFS. -/
def OffsNone {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ¬ OffsA F ∧ ¬ OffsB F ∧ ¬ OffsC F ∧ ¬ OffsD F ∧ ¬ OffsE F ∧ ¬ OffsF F

/-! ## `J64GL8`: all `J64GL` pieces without the OFFS classes -/

/-- **`J64GL7` without the OFFS classes**: none of the classes (`OffsNone`; they are letters only, so no `J64GL`
premise is used).  The pieces stay as in `J64GL7`. -/
def J64GL8 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64GL7 F ∧ OffsNone F

/-- [PROVED] **Without a lex cell, `J64GL7 ⊆ J64GL8`** (`OFFS-A` .. `OFFS-D`). -/
private theorem offs_GL8_of {F : S0xFac 9 s0x_S24 x} (hL : ¬ Gen.LexAny F) (h : J64GL7 F) : J64GL8 F :=
  ⟨h, ⟨fun hA => hL (offs_lexAny_A F hA), fun hB => hL (offs_lexAny_B F hB),
    fun hC => hL (offs_lexAny_C F hC), fun hD => hL (offs_lexAny_D F hD), fun hE => hL (offs_lexAny_E F hE),
    fun hF => hL (offs_lexAny_F F hF)⟩⟩

/-- `J64GL8` on both sides (the `64` tie and, through `π24`, the `52` tie). -/
def J64RightG8 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64GL8 F ∧ J64GL8 (Sym.sym24 F)

/-- [PROVED] **Without a lex cell, `J64RightG7 ⊆ J64RightG8`**. -/
private theorem offs_rightG8_of {F : S0xFac 9 s0x_S24 x} (hL : ¬ Gen.LexAny F) (h : J64RightG7 F) : J64RightG8 F :=
  ⟨offs_GL8_of hL h.1, offs_GL8_of (fun h' => hL (Sym.lexAny_sym F h')) h.2⟩

end OFFS

/-! ## The combined residue `Q45ResWAll10` -/

/-- [OPEN residue] **`Q45ResWAll9` with the OFFS classes removed from all `J64GL` pieces** (`J64RightG8` for
`J64RightG7`; nopert229 notes/RESMAP-OFFOB1.md OFFS). -/
def Q45ResWAll10 (F : S0xFac 9 s0x_S24 x) : Prop :=
  NoWall45 x ∧ NoK0S3 F ∧ Q45ResWR33 F ∧ Q45ResWR34 F ∧ Q45ResWR24 F ∧
    (Q45ResWR31 F ∧ J64RightG8 F ∧ J64JL3 F ∧ J64JL3 (Sym.sym24 F)) ∧
    (Q45ResWR9 F ∧ K0S3TieRes F ∧ K0V61Res F ∧ K0E12GRes F)

/-- [PROVED] On the hole, `Q45ResWAll9 ⊆ Q45ResWAll10`. -/
private theorem q45ResWAll10_of_all9 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll9 F) (hF : HoleFull x F) :
    Q45ResWAll10 F := by
  obtain ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, hG, hJ, hJs⟩, hK⟩ := h
  exact ⟨hw, hk, hR33, hR34, hR24, ⟨hR31, offs_rightG8_of hF.1.2.2.2.1 hG, hJ, hJs⟩, hK⟩

/-- [PROVED] Under the frame signs, `¬ OB1 x` and `HoleFull x F`, every `Q45ResWR2U` point lies in `Q45ResWAll10`. -/
theorem q45ResWAll10_of_R2U {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hr : Q45ResWR2U F) (hF : HoleFull x F) : Q45ResWAll10 F :=
  q45ResWAll10_of_all9 (q45ResWAll9_of_R2U hO h4 h5 b1 b2 b3 b4 hr hF) hF

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

end Minimality.T24.Cell
