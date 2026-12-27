module

public import Minimality.Type24CornerOpen

@[expose] public section

namespace Minimality.G10DUWire

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.Sym
  Minimality.T24.Corner Minimality.T24.Z0

variable {x : Fin 7 → ℝ³}

/-- `¬ HasInwardMotion` from `CoreRestDomain` (its last conjunct). -/
theorem notRupert_of_coreRest {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CoreRestDomain x F s t) :
    ¬ HasInwardMotion (univ.image x) :=
  fun hr => h.2.2.2.2.2.2.2 hr

end Minimality.G10DUWire
