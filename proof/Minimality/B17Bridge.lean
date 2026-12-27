module

public import Minimality.ChainTails3

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner
open Minimality.T24.Sym
open Minimality.CoverOB1

namespace Minimality.B17Bridge

variable {x : Fin 7 → ℝ³}

/-! ## frame coordinates and the mirror rows in inner-product form -/

theorem w_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) : 0 < omega3 x :=
  (ChainTails3.cbarIn_of_coreRestDomain hCR).1

end Minimality.B17Bridge
