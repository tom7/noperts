module

public import Minimality.B17Bridge
public import Minimality.WallU36

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b
open Minimality.T24.Corner Minimality.B17
open Minimality.ChainAssembly Minimality.T24.HC Minimality.T24.Sym
open Minimality.TailK2Close Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.B17Bridge Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1

namespace Minimality.A35

variable {x : Fin 7 → ℝ³}

theorem ll3 {b d e : ℝ³} {v w : Fin 7} (h0 : ⟪x v, b⟫ = ⟪x w, b⟫) (h1 : ⟪x v, d⟫ = ⟪x w, d⟫)
    (h2 : ⟪x v, e⟫ < ⟪x w, e⟫) : LL x b d e v w :=
  Or.inr ⟨by simpa [sub_eq_zero] using h0.symm, Or.inr ⟨by simpa [sub_eq_zero] using h1.symm, by simpa using h2⟩⟩

end Minimality.A35
