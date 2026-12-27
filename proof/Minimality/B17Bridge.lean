module

public import Minimality.Wire60

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17
open Minimality.ChainAssembly Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1

namespace Minimality.B17Bridge

variable {x : Fin 7 → ℝ³}

/-! ## frame coordinates and the mirror rows in inner-product form -/

theorem w_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) : 0 < omega3 x :=
  (ChainTails3.cbarIn_of_coreRestDomain hCR).1

end Minimality.B17Bridge
