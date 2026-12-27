module

public import Minimality.Cell2Tie
public import Minimality.FootView025

/-!
# Type 24: `o5_of` as a quotient of coordinates of vertex `5`
-/

@[expose] public section

namespace Minimality.A586

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.FootView025
  Minimality.TailK2Close Minimality.T24.TailCerts Minimality.Frame Minimality.CoverOB1 Minimality.C2Tie

variable {x : Fin 7 → ℝ³}

/-! ### Geometry -/

theorem o5f (F : S0xFac 9 s0x_S24 x) : Yf x 5 2 * o5_of x = Yf x 5 0 + Yf x 5 1 - 1 := by
  have hf := (yf52_pos F).ne'
  rw [o5_of]; field_simp

end Minimality.A586
