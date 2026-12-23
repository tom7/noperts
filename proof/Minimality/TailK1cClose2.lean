module

public import Minimality.TailK1cClose

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Minimality.TailK1cClose2

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.TailK1Facts Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.TailK2Facts Minimality.TailK2Close
  Minimality.TailWire Minimality.T24.TailCerts Minimality.TailFlipFacet Minimality.TailRowsC
  Minimality.MidAssembly
  Minimality.SeamRoute2 Minimality.MidG0SeamS Minimality.EdgeTieBridge Minimality.EdgeViewLink
  Minimality.SeamGeView32 Minimality.EdgeTieBridge.SeamInst Minimality.RowC01234N
  Minimality.TailK1cClose

/-! ### Part 1: `s < 1` from `D0 > 0` -/

/-! ### Part 2: `l3 > 0` -/

/-! ### Part 3: closer without `hl3` -/

structure K1cLits' (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ) : Prop where
  hA : Y 3 2 * Y 4 0 - Y 3 0 * Y 4 2 < 0
  hpa : Y 3 0 < Y 4 0
  hD0 : 0 < D0f (Y 3) (Y 4) (Y 5) s t
  hLamD : 0 ≤ LamD Y
  hLam2 : 0 < Lam2_244 Y
  h1 : 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * Y 3 0
  h2 : 0 < (Y 4 2 - 1) * Y 3 0 + dD Y 4
  h3 : 0 < (Y 4 2 - 1) * dD Y 5 + dD Y 4 * (1 - Y 5 2)
  h4 : 0 < Y 4 2 * (dD Y 0 - dD Y 5) - Y 5 2 * (dD Y 0 - dD Y 4)
  hQq : 0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
    t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2))

/-! ### Satisfiability: the exact K1c witness `YS461` of `TailK1cClose` -/

end Minimality.TailK1cClose2
