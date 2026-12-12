module

public import Minimality.Type24ViewCell

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.ViewCell

namespace Minimality.OffBandT2Edge02

variable {x : Fin 7 → ℝ³}

/-- Edge-02 lex view `(x0 - x2, x0 - x3, x0 - x4)`. -/
def levE02 : Fin 3 → Lev := ![.pair 0 2, .pair 0 3, .pair 0 4]

theorem e02_f8 (F : S0xFac 9 s0x_S24 x) (h : F.f 8 (x 2) < F.f 8 (x 0)) :
    ⟪F.N 8, (levE02 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ > 0 := by
  have := F.inner_sub 8 0 2
  simp only [levE02, Matrix.cons_val_zero, Lev.vec] 
  rw [this]; linarith

/-- Strict version: `z5 < z3` at level 0. -/
theorem lexAny_of_e02 (F : S0xFac 9 s0x_S24 x) (hf : F.f 8 (x 2) < F.f 8 (x 0))
    (h21 : ⟪x 2, x 0 - x 2⟫ < ⟪x 1, x 0 - x 2⟫) (h16 : ⟪x 1, x 0 - x 2⟫ < ⟪x 6, x 0 - x 2⟫)
    (h63 : ⟪x 6, x 0 - x 2⟫ < ⟪x 3, x 0 - x 2⟫) (h25 : ⟪x 2, x 0 - x 2⟫ < ⟪x 5, x 0 - x 2⟫)
    (h53 : ⟪x 5, x 0 - x 2⟫ < ⟪x 3, x 0 - x 2⟫) : Gen.LexAny F :=
  lexAny_of_cells F levE02 ![0, 0, 0] [[[(8, 0, .pos)]]] (e02_f8 F hf)
    [[(2, 1, 0, .neg)], [(1, 6, 0, .neg)], [(6, 3, 0, .neg)], [(2, 5, 0, .neg)], [(5, 3, 0, .neg)]]
    ⟨h21, h16, h63, h25, h53⟩ [] trivial [] trivial (by decide)

/-- Tie variant: `z5 = z3` at level 0 and `⟪x5, x0 - x3⟫ < ⟪x3, x0 - x3⟫` at level 1. -/
theorem lexAny_of_e02_tie (F : S0xFac 9 s0x_S24 x) (hf : F.f 8 (x 2) < F.f 8 (x 0))
    (h21 : ⟪x 2, x 0 - x 2⟫ < ⟪x 1, x 0 - x 2⟫) (h16 : ⟪x 1, x 0 - x 2⟫ < ⟪x 6, x 0 - x 2⟫)
    (h63 : ⟪x 6, x 0 - x 2⟫ < ⟪x 3, x 0 - x 2⟫) (h25 : ⟪x 2, x 0 - x 2⟫ < ⟪x 5, x 0 - x 2⟫)
    (h53 : ⟪x 5, x 0 - x 2⟫ = ⟪x 3, x 0 - x 2⟫) (h53' : ⟪x 5, x 0 - x 3⟫ < ⟪x 3, x 0 - x 3⟫) :
    Gen.LexAny F :=
  lexAny_of_cells F levE02 ![0, 0, 0] [[[(8, 0, .pos)]]] (e02_f8 F hf)
    [[(2, 1, 0, .neg)], [(1, 6, 0, .neg)], [(6, 3, 0, .neg)], [(2, 5, 0, .neg)], [(5, 3, 0, .zero)],
      [(5, 3, 1, .neg)]]
    ⟨h21, h16, h63, h25, h53, h53'⟩ [] trivial [] trivial (by decide)

/-- Combined: `z5 < z3`, or a level-0 tie broken at level 1. -/
theorem lexAny_of_e02_le (F : S0xFac 9 s0x_S24 x) (hf : F.f 8 (x 2) < F.f 8 (x 0))
    (h21 : ⟪x 2, x 0 - x 2⟫ < ⟪x 1, x 0 - x 2⟫) (h16 : ⟪x 1, x 0 - x 2⟫ < ⟪x 6, x 0 - x 2⟫)
    (h63 : ⟪x 6, x 0 - x 2⟫ < ⟪x 3, x 0 - x 2⟫) (h25 : ⟪x 2, x 0 - x 2⟫ < ⟪x 5, x 0 - x 2⟫)
    (h53 : ⟪x 5, x 0 - x 2⟫ < ⟪x 3, x 0 - x 2⟫ ∨
      (⟪x 5, x 0 - x 2⟫ = ⟪x 3, x 0 - x 2⟫ ∧ ⟪x 5, x 0 - x 3⟫ < ⟪x 3, x 0 - x 3⟫)) :
    Gen.LexAny F := by
  rcases h53 with h | ⟨h, h'⟩
  · exact lexAny_of_e02 F hf h21 h16 h63 h25 h
  · exact lexAny_of_e02_tie F hf h21 h16 h63 h25 h h'

end Minimality.OffBandT2Edge02
