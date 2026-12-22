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

end Minimality.OffBandT2Edge02
