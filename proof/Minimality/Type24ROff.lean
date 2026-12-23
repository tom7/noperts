module

public import MathlibSubset
public import Minimality.M4Sym24
public import Minimality.GenQuad
public import Minimality.Type29.Hole
public import Minimality.TentApex
public import Minimality.Type24OutsideCbar

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.Sym

/-!
# Type 24: S7 `offOB1_closed` on `R_off`

`rOff_closed'` closes `Hole24R` on `ROff` except for the named ties `ROffTie` (`nB = 0`, and `nu346b = 0` with
`nB < 0`, at the edge view `e_b`, or the `pi24` twin).
-/

namespace Minimality.T24.A19

theorem ob1_comp_pi24 (x : Fin 7 → ℝ³) : H24K.SAT.OB1 (x ∘ pi24) ↔ H24K.SAT.OB1 x := by
  unfold H24K.SAT.OB1
  simp only [Function.comp_apply, pi24_0, pi24_1, pi24_2, pi24_6, real_inner_comm (x 6 - x 1) (x 2 - x 1)]
  tauto

end Minimality.T24.A19
