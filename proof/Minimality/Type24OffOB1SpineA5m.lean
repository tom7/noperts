module

public import MathlibSubset
public import Minimality.Type24ViewGen

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus, part m (job SPINEA5R-B)

nopert229 notes/SPINEA5-SPEC.md, section SPINEA5R.  The two-view cover of A5 / S3, abstract in the level-1 vector `MD`
(in the spec `MD = det3(e4, e5, e6) • ((x2 - x6) × N3)`):
* `spa5r_Dp_of_letters`: view `D' = (MD, -N3, -w)` from the letter record `LettersDp` (six rims);
* `spa5r_D_of_letters`: view `D = (MD, -w, N3)` from `LettersD` (four rims), used on the gate `Tq = be ∧ w4 ≤ 0`;
* `spa5r_cover`: either record on its side of an arbitrary gate `B` gives `Gen.LexAny F`.
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4
open Minimality.T24.ViewGen Minimality.LexCell

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! # SPINEA5R-B: the two-view cover of A5 / S3 from letters
Facet indices: 0 = 012, 1 = 016, 2 = 025, 3 = 0345, 4 = 046, 5 = 126, 6 = 235, 7 = 236, 8 = 346. -/

/-! ## View D' = (MD, -N3, -w) -/

def levDp : Fin 3 → Lev := ![.free, .nrm 3 false, .pair 6 2]

/-- Letters of D' (all `MD`-facts): constant facet signs, lex selectors, depth atoms along `MD`. -/
structure LettersDp (F : S0xFac 9 s0x_S24 x) (MD : ℝ³) : Prop where
  h012 : 0 < ⟪F.N 0, MD⟫
  h025 : 0 < ⟪F.N 2, MD⟫
  h0345 : ⟪F.N 3, MD⟫ = 0
  h236 : ⟪F.N 7, MD⟫ < 0
  h346 : ⟪F.N 8, MD⟫ < 0
  h126 : FacLex F levDp ![MD, 0, 0] 5 true
  s016 : FacLex F levDp ![MD, 0, 0] 1 true ∨ FacLex F levDp ![MD, 0, 0] 1 false
  s046 : FacLex F levDp ![MD, 0, 0] 4 true ∨ FacLex F levDp ![MD, 0, 0] 4 false
  s235 : FacLex F levDp ![MD, 0, 0] 6 true ∨ FacLex F levDp ![MD, 0, 0] 6 false
  x016 : ¬ (FacLex F levDp ![MD, 0, 0] 4 true ∧ FacLex F levDp ![MD, 0, 0] 1 false)
  d35 : ⟪x 3, MD⟫ < ⟪x 5, MD⟫
  d52 : ⟪x 5, MD⟫ ≤ ⟪x 2, MD⟫
  d26 : ⟪x 2, MD⟫ = ⟪x 6, MD⟫
  d26N : ⟪x 2, F.N 3⟫ = ⟪x 6, F.N 3⟫
  d40 : ⟪x 4, MD⟫ < ⟪x 0, MD⟫
  d60 : ⟪x 6, MD⟫ < ⟪x 0, MD⟫
  d61 : ⟪x 6, MD⟫ < ⟪x 1, MD⟫
  d64 : FacLex F levDp ![MD, 0, 0] 4 true → ⟪x 6, MD⟫ < ⟪x 4, MD⟫

def ffDp : List FacFact := [(0, 0, .pos), (2, 0, .pos), (3, 0, .zero), (7, 0, .neg), (8, 0, .neg)]
def rfDp : List (List RimAtom) :=
  [[(3, 5, 0, .neg)], [(5, 2, 0, .neg), (5, 2, 0, .zero)], [(5, 6, 0, .neg), (5, 6, 0, .zero)],
   [(2, 6, 0, .zero)], [(2, 6, 1, .zero)], [(4, 0, 0, .neg)], [(6, 0, 0, .neg)], [(6, 1, 0, .neg)]]
def rfDp4 : List (List RimAtom) := rfDp ++ [[(6, 4, 0, .neg)]]

private theorem ffDp_facts {F : S0xFac 9 s0x_S24 x} {MD : ℝ³} (L : LettersDp F MD) :
    FacFacts F levDp ![MD, 0, 0] ffDp :=
  ⟨L.h012, L.h025, L.h0345, L.h236, L.h346⟩

private theorem rfDp_facts {F : S0xFac 9 s0x_S24 x} {MD : ℝ³} (L : LettersDp F MD) :
    RimFacts F levDp ![MD, 0, 0] rfDp := by
  have h52 : ⟪x 5, MD⟫ < ⟪x 2, MD⟫ ∨ ⟪x 5, MD⟫ = ⟪x 2, MD⟫ := L.d52.lt_or_eq
  have h56 : ⟪x 5, MD⟫ < ⟪x 6, MD⟫ ∨ ⟪x 5, MD⟫ = ⟪x 6, MD⟫ := by
    rw [← L.d26]; exact L.d52.lt_or_eq
  refine ⟨L.d35, h52, h56, L.d26, ?_, L.d40, L.d60, L.d61⟩
  show ⟪x 2, -F.N 3⟫ = ⟪x 6, -F.N 3⟫
  rw [inner_neg_right, inner_neg_right, L.d26N]

private theorem rfDp4_facts {F : S0xFac 9 s0x_S24 x} {MD : ℝ³} (L : LettersDp F MD)
    (h : FacLex F levDp ![MD, 0, 0] 4 true) : RimFacts F levDp ![MD, 0, 0] rfDp4 := by
  have := rfDp_facts L
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1,
    this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2, L.d64 h⟩


/-! ### Rims and checks of D' -/

def rimQ1 : ZMod 6 → Fin 7 := ![0, 5, 3, 2, 6, 4]   -- 053264
def rimQ2 : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]       -- 05264
def rimQ3 : ZMod 5 → Fin 7 := ![0, 6, 2, 3, 5]       -- 06235
def rimQ4 : ZMod 4 → Fin 7 := ![0, 6, 2, 5]          -- 0625
def rimQ5 : ZMod 6 → Fin 7 := ![0, 1, 6, 2, 3, 5]    -- 016235
def rimQ6 : ZMod 5 → Fin 7 := ![0, 1, 6, 2, 5]       -- 01625

private theorem okQ1 : viewOK levDp rimQ1 {0, 1, 2, 4, 5, 6} {3, 7, 8} ffDp rfDp4 [(5, true), (1, true), (4, true), (6, true)] [] = true := by decide
private theorem okQ2 : viewOK levDp rimQ2 {0, 1, 2, 4, 5} {3, 6, 7, 8} ffDp rfDp4 [(5, true), (1, true), (4, true), (6, false)] [] = true := by decide
private theorem okQ3 : viewOK levDp rimQ3 {0, 1, 2, 5, 6} {3, 4, 7, 8} ffDp rfDp [(5, true), (1, true), (4, false), (6, true)] [] = true := by decide
private theorem okQ4 : viewOK levDp rimQ4 {0, 1, 2, 5} {3, 4, 6, 7, 8} ffDp rfDp [(5, true), (1, true), (4, false), (6, false)] [] = true := by decide
private theorem okQ5 : viewOK levDp rimQ5 {0, 2, 5, 6} {1, 3, 4, 7, 8} ffDp rfDp [(5, true), (1, false), (4, false), (6, true)] [] = true := by decide
private theorem okQ6 : viewOK levDp rimQ6 {0, 2, 5} {1, 3, 4, 6, 7, 8} ffDp rfDp [(5, true), (1, false), (4, false), (6, false)] [] = true := by decide


/-- **D' cell**: view `(MD, -N3, -w)`; six leaves by the lex signs of 016, 046, 235. -/
theorem spa5r_Dp_of_letters {F : S0xFac 9 s0x_S24 x} {MD : ℝ³} (L : LettersDp F MD) : Gen.LexAny F := by
  have fm := ffDp_facts L
  have fr := rfDp_facts L
  rcases L.s046 with h4 | h4
  · have h1 : FacLex F levDp ![MD, 0, 0] 1 true := by
      rcases L.s016 with h1 | h1
      · exact h1
      · exact absurd ⟨h4, h1⟩ L.x016
    have fr4 := rfDp4_facts L h4
    rcases L.s235 with h6 | h6
    · exact lexAny_of_view F levDp ![MD, 0, 0] rimQ1 {0, 1, 2, 4, 5, 6} {3, 7, 8} ffDp fm rfDp4 fr4 [(5, true), (1, true), (4, true), (6, true)] ⟨L.h126, h1, h4, h6⟩ [] trivial okQ1
    · exact lexAny_of_view F levDp ![MD, 0, 0] rimQ2 {0, 1, 2, 4, 5} {3, 6, 7, 8} ffDp fm rfDp4 fr4 [(5, true), (1, true), (4, true), (6, false)] ⟨L.h126, h1, h4, h6⟩ [] trivial okQ2
  · rcases L.s016 with h1 | h1 <;> rcases L.s235 with h6 | h6
    · exact lexAny_of_view F levDp ![MD, 0, 0] rimQ3 {0, 1, 2, 5, 6} {3, 4, 7, 8} ffDp fm rfDp fr [(5, true), (1, true), (4, false), (6, true)] ⟨L.h126, h1, h4, h6⟩ [] trivial okQ3
    · exact lexAny_of_view F levDp ![MD, 0, 0] rimQ4 {0, 1, 2, 5} {3, 4, 6, 7, 8} ffDp fm rfDp fr [(5, true), (1, true), (4, false), (6, false)] ⟨L.h126, h1, h4, h6⟩ [] trivial okQ4
    · exact lexAny_of_view F levDp ![MD, 0, 0] rimQ5 {0, 2, 5, 6} {1, 3, 4, 7, 8} ffDp fm rfDp fr [(5, true), (1, false), (4, false), (6, true)] ⟨L.h126, h1, h4, h6⟩ [] trivial okQ5
    · exact lexAny_of_view F levDp ![MD, 0, 0] rimQ6 {0, 2, 5} {1, 3, 4, 6, 7, 8} ffDp fm rfDp fr [(5, true), (1, false), (4, false), (6, false)] ⟨L.h126, h1, h4, h6⟩ [] trivial okQ6


/-! ## View D = (MD, -w, N3), used on `Tq = be ∧ w4 ≤ 0` -/

def levD : Fin 3 → Lev := ![.free, .pair 6 2, .nrm 3 true]

/-- Letters of D. -/
structure LettersD (F : S0xFac 9 s0x_S24 x) (MD : ℝ³) : Prop where
  h012 : 0 < ⟪F.N 0, MD⟫
  h016 : 0 < ⟪F.N 1, MD⟫
  h025 : 0 < ⟪F.N 2, MD⟫
  h0345 : ⟪F.N 3, MD⟫ = 0
  h0345' : ⟪F.N 3, x 6 - x 2⟫ = 0
  h236 : ⟪F.N 7, MD⟫ < 0
  h346 : ⟪F.N 8, MD⟫ < 0
  h046 : FacLex F levD ![MD, 0, 0] 4 true
  s126 : FacLex F levD ![MD, 0, 0] 5 true ∨ FacLex F levD ![MD, 0, 0] 5 false
  s235 : FacLex F levD ![MD, 0, 0] 6 true ∨ FacLex F levD ![MD, 0, 0] 6 false
  d35 : ⟪x 3, MD⟫ < ⟪x 5, MD⟫
  d52 : ⟪x 5, MD⟫ < ⟪x 2, MD⟫
  d34 : ⟪x 3, MD⟫ < ⟪x 4, MD⟫
  d54 : ⟪x 5, MD⟫ < ⟪x 4, MD⟫
  d40 : ⟪x 4, MD⟫ < ⟪x 0, MD⟫
  d60 : ⟪x 6, MD⟫ < ⟪x 0, MD⟫
  d61 : ⟪x 6, MD⟫ < ⟪x 1, MD⟫
  e26 : ⟪x 2, MD⟫ = ⟪x 6, MD⟫
  e46 : ⟪x 4, MD⟫ = ⟪x 6, MD⟫
  l46 : ⟪x 4, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫
  l24 : ⟪x 2, x 6 - x 2⟫ < ⟪x 4, x 6 - x 2⟫

def ffD : List FacFact :=
  [(0, 0, .pos), (1, 0, .pos), (2, 0, .pos), (3, 0, .zero), (3, 1, .zero), (7, 0, .neg), (8, 0, .neg)]
def rfD : List (List RimAtom) :=
  [[(3, 5, 0, .neg)], [(5, 2, 0, .neg)], [(3, 4, 0, .neg)], [(5, 4, 0, .neg)], [(4, 0, 0, .neg)],
   [(6, 0, 0, .neg)], [(6, 1, 0, .neg)], [(2, 6, 0, .zero)], [(4, 6, 0, .zero)], [(2, 4, 0, .zero)],
   [(4, 6, 1, .neg)], [(2, 4, 1, .neg)]]

private theorem ffD_facts {F : S0xFac 9 s0x_S24 x} {MD : ℝ³} (L : LettersD F MD) :
    FacFacts F levD ![MD, 0, 0] ffD :=
  ⟨L.h012, L.h016, L.h025, L.h0345, L.h0345', L.h236, L.h346⟩

private theorem rfD_facts {F : S0xFac 9 s0x_S24 x} {MD : ℝ³} (L : LettersD F MD) :
    RimFacts F levD ![MD, 0, 0] rfD :=
  ⟨L.d35, L.d52, L.d34, L.d54, L.d40, L.d60, L.d61, L.e26, L.e46, L.e26.trans L.e46.symm, L.l46, L.l24⟩

def rimDD1 : ZMod 4 → Fin 7 := ![3, 4, 6, 2]        -- 3462
def rimDD2 : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]     -- 25346
def rimDD3 : ZMod 5 → Fin 7 := ![1, 2, 3, 4, 6]     -- 12346
def rimDD4 : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]  -- 125346

private theorem okR1 : viewOK levD rimDD1 {0, 1, 2, 3, 4, 5, 6} {7, 8} ffD rfD [(4, true), (5, true), (6, true)] [] = true := by decide
private theorem okR2 : viewOK levD rimDD2 {0, 1, 2, 3, 4, 5} {6, 7, 8} ffD rfD [(4, true), (5, true), (6, false)] [] = true := by decide
private theorem okR3 : viewOK levD rimDD3 {0, 1, 2, 3, 4, 6} {5, 7, 8} ffD rfD [(4, true), (5, false), (6, true)] [] = true := by decide
private theorem okR4 : viewOK levD rimDD4 {0, 1, 2, 3, 4} {5, 6, 7, 8} ffD rfD [(4, true), (5, false), (6, false)] [] = true := by decide

/-- **D cell**: view `(MD, -w, N3)`; four leaves by the lex signs of 126, 235. -/
theorem spa5r_D_of_letters {F : S0xFac 9 s0x_S24 x} {MD : ℝ³} (L : LettersD F MD) : Gen.LexAny F := by
  have fm := ffD_facts L
  have fr := rfD_facts L
  have h4 := L.h046
  rcases L.s126 with h5 | h5 <;> rcases L.s235 with h6 | h6
  · exact lexAny_of_view F levD ![MD, 0, 0] rimDD1 {0, 1, 2, 3, 4, 5, 6} {7, 8} ffD fm rfD fr
      [(4, true), (5, true), (6, true)] ⟨h4, h5, h6⟩ [] trivial okR1
  · exact lexAny_of_view F levD ![MD, 0, 0] rimDD2 {0, 1, 2, 3, 4, 5} {6, 7, 8} ffD fm rfD fr
      [(4, true), (5, true), (6, false)] ⟨h4, h5, h6⟩ [] trivial okR2
  · exact lexAny_of_view F levD ![MD, 0, 0] rimDD3 {0, 1, 2, 3, 4, 6} {5, 7, 8} ffD fm rfD fr
      [(4, true), (5, false), (6, true)] ⟨h4, h5, h6⟩ [] trivial okR3
  · exact lexAny_of_view F levD ![MD, 0, 0] rimDD4 {0, 1, 2, 3, 4} {5, 6, 7, 8} ffD fm rfD fr
      [(4, true), (5, false), (6, false)] ⟨h4, h5, h6⟩ [] trivial okR4

/-- **The cover**: the gate `B` (`Tq = be ∧ w4 ≤ 0`) decides between D and D'. -/
theorem spa5r_cover {F : S0xFac 9 s0x_S24 x} {MD : ℝ³} (B : Prop)
    (hDp : ¬ B → LettersDp F MD) (hD : B → LettersD F MD) : Gen.LexAny F := by
  by_cases hB : B
  · exact spa5r_D_of_letters (hD hB)
  · exact spa5r_Dp_of_letters (hDp hB)

end Minimality.T24.OSpec
