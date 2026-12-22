module

public import Minimality.BoxV012
public import Minimality.G13Corner3
public import Minimality.ChainTails6
public import Minimality.G13Assembly2

@[expose] public section

namespace Minimality.G10DUWire

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.Sym
  Minimality.T24.Corner Minimality.T24.Z0 Minimality.FootView012 Minimality.FootView126
  Minimality.FootView025 Minimality.ChainAssembly Minimality.ChainTails3 Minimality.ChainTails6
  Minimality.G13CornerProof Minimality.BoxV012Proof Minimality.G13Assembly2 Minimality.T24.ChamberAssembly

variable {x : Fin 7 → ℝ³}

/-- `¬ IsRupert` from `CoreRestDomain` (the first disjunct of `CarvedOut`). -/
theorem notRupert_of_coreRest {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : CoreRestDomain x F s t) :
    ¬ IsRupert (univ.image x) :=
  fun hr => h.2.2.2.2.2.2.2 (Or.inl hr)

end Minimality.G10DUWire
