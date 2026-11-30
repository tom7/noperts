module

public import Minimality.Type24OffOB1SpineA5q

/-!
# Type 24 off-`OB1`: the J0b S3 cover from letter records (job J0BS3-B)

nopert229 notes/SPINEA5-SPEC.md, section J0BS3.  Gate `G` (reversed chain, `z2 < z6` along `x3 - x4`):
* `LettersDm`, `spa5b_Dm_of_letters`: view `Dm = (MD, x2 - x6, N3)`, selectors 012 / 025, rims 2536, 02635, 012635;
* `spa5b_cover`: `G` -> `LettersDm`, `¬G` -> `LettersDp` / `LettersD` via `spa5r_cover`.
Abstract in `MD`; the letters are supplied by the J0b letter lemmas.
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

/-! # J0BS3-B: the S3r view Dm = (MD, w, N3), w = x2 - x6.  Facets: 0 = 012, 1 = 016, 2 = 025, 3 = 0345,
4 = 046, 5 = 126, 6 = 235, 7 = 236, 8 = 346. -/

def levDm : Fin 3 → Lev := ![.free, .pair 2 6, .nrm 3 true]

structure LettersDm (F : S0xFac 9 s0x_S24 x) (MD : ℝ³) : Prop where
  h016 : 0 < ⟪F.N 1, MD⟫
  h046 : 0 < ⟪F.N 4, MD⟫
  h126 : 0 < ⟪F.N 5, MD⟫
  h235 : ⟪F.N 6, MD⟫ < 0
  h236 : ⟪F.N 7, MD⟫ < 0
  h346 : 0 < ⟪F.N 8, MD⟫
  h0345 : ⟪F.N 3, MD⟫ = 0
  h0345' : ⟪F.N 3, x 2 - x 6⟫ = 0
  s012 : FacLex F levDm ![MD, 0, 0] 0 true ∨ FacLex F levDm ![MD, 0, 0] 0 false
  s025 : FacLex F levDm ![MD, 0, 0] 2 true ∨ FacLex F levDm ![MD, 0, 0] 2 false
  x012 : ¬ (FacLex F levDm ![MD, 0, 0] 0 false ∧ FacLex F levDm ![MD, 0, 0] 2 true)
  d35 : ⟪x 3, MD⟫ < ⟪x 5, MD⟫
  d52 : ⟪x 5, MD⟫ ≤ ⟪x 2, MD⟫
  d26 : ⟪x 2, MD⟫ = ⟪x 6, MD⟫
  d26N : ⟪x 2, F.N 3⟫ = ⟪x 6, F.N 3⟫
  d26w : ⟪x 6, x 2 - x 6⟫ < ⟪x 2, x 2 - x 6⟫
  d60 : ⟪x 6, MD⟫ < ⟪x 0, MD⟫
  d61 : ⟪x 6, MD⟫ < ⟪x 1, MD⟫

def ffDm : List FacFact :=
  [(1, 0, .pos), (3, 0, .zero), (3, 1, .zero), (4, 0, .pos), (5, 0, .pos), (6, 0, .neg), (7, 0, .neg), (8, 0, .pos)]
def rfDm : List (List RimAtom) :=
  [[(3, 5, 0, .neg)], [(5, 2, 0, .neg), (5, 2, 0, .zero)], [(5, 6, 0, .neg), (5, 6, 0, .zero)],
   [(2, 6, 0, .zero)], [(6, 2, 1, .neg)], [(2, 6, 2, .zero)], [(6, 0, 0, .neg)], [(6, 1, 0, .neg)],
   [(5, 0, 0, .neg)], [(2, 1, 0, .neg)], [(5, 1, 0, .neg)]]

theorem ffDm_facts {F : S0xFac 9 s0x_S24 x} {MD : ℝ³} (L : LettersDm F MD) :
    FacFacts F levDm ![MD, 0, 0] ffDm :=
  ⟨L.h016, L.h0345, L.h0345', L.h046, L.h126, L.h235, L.h236, L.h346⟩

theorem rfDm_facts {F : S0xFac 9 s0x_S24 x} {MD : ℝ³} (L : LettersDm F MD) :
    RimFacts F levDm ![MD, 0, 0] rfDm := by
  have h52 : ⟪x 5, MD⟫ < ⟪x 2, MD⟫ ∨ ⟪x 5, MD⟫ = ⟪x 2, MD⟫ := L.d52.lt_or_eq
  have h56 : ⟪x 5, MD⟫ < ⟪x 6, MD⟫ ∨ ⟪x 5, MD⟫ = ⟪x 6, MD⟫ := by
    rw [← L.d26]; exact L.d52.lt_or_eq
  have h20 : ⟪x 2, MD⟫ < ⟪x 0, MD⟫ := L.d26 ▸ L.d60
  have h21 : ⟪x 2, MD⟫ < ⟪x 1, MD⟫ := L.d26 ▸ L.d61
  have h51 : ⟪x 5, MD⟫ < ⟪x 1, MD⟫ := lt_of_le_of_lt L.d52 h21
  have h50 : ⟪x 5, MD⟫ < ⟪x 0, MD⟫ := lt_of_le_of_lt L.d52 h20
  exact ⟨L.d35, h52, h56, L.d26, L.d26w, L.d26N, L.d60, L.d61, h50, h21, h51⟩

def rimM1 : ZMod 4 → Fin 7 := ![2, 5, 3, 6]          -- 2536
def rimM2 : ZMod 5 → Fin 7 := ![0, 2, 6, 3, 5]       -- 02635
def rimM3 : ZMod 6 → Fin 7 := ![0, 1, 2, 6, 3, 5]    -- 012635

theorem okM1 : viewOK levDm rimM1 {0, 1, 2, 3, 4, 5, 8} {6, 7} ffDm rfDm [(0, true), (2, true)] [] = true := by decide
theorem okM2 : viewOK levDm rimM2 {0, 1, 3, 4, 5, 8} {2, 6, 7} ffDm rfDm [(0, true), (2, false)] [] = true := by decide
theorem okM3 : viewOK levDm rimM3 {1, 3, 4, 5, 8} {0, 2, 6, 7} ffDm rfDm [(0, false), (2, false)] [] = true := by decide

theorem spa5b_Dm_of_letters {F : S0xFac 9 s0x_S24 x} {MD : ℝ³} (L : LettersDm F MD) : Gen.LexAny F := by
  have fm := ffDm_facts L
  have fr := rfDm_facts L
  rcases L.s012 with h0 | h0 <;> rcases L.s025 with h2 | h2
  · exact lexAny_of_view F levDm ![MD, 0, 0] rimM1 {0, 1, 2, 3, 4, 5, 8} {6, 7} ffDm fm rfDm fr
      [(0, true), (2, true)] ⟨h0, h2⟩ [] trivial okM1
  · exact lexAny_of_view F levDm ![MD, 0, 0] rimM2 {0, 1, 3, 4, 5, 8} {2, 6, 7} ffDm fm rfDm fr
      [(0, true), (2, false)] ⟨h0, h2⟩ [] trivial okM2
  · exact absurd ⟨h0, h2⟩ L.x012
  · exact lexAny_of_view F levDm ![MD, 0, 0] rimM3 {1, 3, 4, 5, 8} {0, 2, 6, 7} ffDm fm rfDm fr
      [(0, false), (2, false)] ⟨h0, h2⟩ [] trivial okM3

/-- Cover: gate `G` (the sign of `<w, B>`, `G < 0` = S3r) decides between Dm and the SPINEA5R pair. -/
theorem spa5b_cover {F : S0xFac 9 s0x_S24 x} {MD : ℝ³} (G Bq : Prop)
    (hDm : G → LettersDm F MD) (hDp : ¬ G → ¬ Bq → LettersDp F MD) (hD : ¬ G → Bq → LettersD F MD) :
    Gen.LexAny F := by
  by_cases hG : G
  · exact spa5b_Dm_of_letters (hDm hG)
  · exact spa5r_cover Bq (hDp hG) (hD hG)

end Minimality.T24.OSpec
