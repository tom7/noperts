module

public import Minimality.M4Type24
public import Minimality.ChainAssembly

/-!
# Type 24: `CbarIn` on `CoreRestDomain`, and `ω₃ ω₄ > 1`
-/

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Sym Minimality.T24.Kenobi Minimality.T24.Z0
open Minimality.T24.ChamberAssembly
open Minimality.Frame Minimality.CoverOB1 Minimality.TailK2Close
open Minimality.FootView012 Minimality.FootView012b
open Minimality.FootView126 Minimality.FootView025
open Minimality.ChainAssembly

namespace Minimality.ChainTails3

/-- `CoreRestDomain` provides `CbarIn x`. -/
public theorem cbarIn_of_coreRestDomain {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) : Minimality.T24.CbarIn x := hCR.2.1.1.1

/-- `1 < omega3 x * omega4 x` on `CbarIn x`. -/
public theorem omega34_gt_one {x : Fin 7 → ℝ³} (hC : Minimality.T24.CbarIn x) :
    1 < omega3 x * omega4 x :=
  Minimality.omega_prod_gt_one hC.1 hC.2.1 hC.2.2.1 hC.2.2.2

end Minimality.ChainTails3
