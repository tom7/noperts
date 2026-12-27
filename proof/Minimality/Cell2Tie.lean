module

public import MathlibSubset
public import Minimality.Cell2CrownA
public import Minimality.Cell2LC

@[expose] public section

/-!
# Type 24: a coordinate of vertex `5` is positive
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
open Minimality.Frame Minimality.CoverOB1 Minimality.TailK2Close
open Minimality.FootView012 Minimality.C2E9 Minimality.ChainAssembly Minimality.LexCell
open Minimality.H24K.SAT Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.C2CrownA
open Minimality.FootView025 Minimality.TailR0Cells Minimality.T24.Corner Minimality.FootView012b

namespace Minimality.C2Tie

variable {x : Fin 7 → ℝ³}

/-- `Y52 = X6(x5) > 0`. -/
theorem yf52_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 2 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 5
  have T := Minimality.T24.M4.type24OfFac F
  have h : Yf x 5 2 = oblX6 x 5 := by simp [Yf, hob]
  rw [h]; exact T.X6_pos (v := 5) (by decide)

end Minimality.C2Tie
