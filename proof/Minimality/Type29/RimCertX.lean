module

public import Minimality.Type29.RimCert12
public import Minimality.Type29.Exchange

/-!
# Type 29: rim certificates with extra rows, and the exchange of 3 and 4

`RimCertL12` (Type29/RimCert12.lean) is a nonnegative combination of the failure rows of the twelve quadrilateral rims.  `RimCertE` adds finitely many further rows `z_i ≤ z_j` at given views, each with a
nonnegative multiplier; `rim_certE_false` closes every solid on which these rows are known to hold.

`exchange` (Type29/Exchange.lean) gives such rows, in two cases, at the view along the edge 34: either `z5 ≤ z6` and `z5 ≤ z0`, or `z6 ≤ z5` and `z0 ≤ z2` (depths at `Y N (-1) 0 1`).  `RimCertX` asks for a
certificate in each case.  The metric does not occur in it.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts Minimality.H29.RimCerts12

namespace Minimality.H29.RimCertsX

/-- A row `z_i ≤ z_j` at the view `Y N (v 0) (v 1) (v 2)`: the pair `(i, j)` and the coefficients `v`. -/
abbrev Row := (Fin 7 × Fin 7) × (Fin 3 → ℝ)

variable {x : Fin 7 → ℝ³}

/-! ### The two cases of the exchange lemma -/

end Minimality.H29.RimCertsX
