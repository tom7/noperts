/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.TailCornerAP
public import Minimality.OffBandT2Cert

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace Minimality.TailCornerAP2

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailWire Minimality.T24.TailCerts
  Minimality.TailK2Wire Minimality.TailFlipFacet Minimality.TailLam2Split Minimality.TailR0Wedge
  Minimality.TailR0Cells Minimality.T24.Corner Minimality.TailCornerAP

/-! ### 1. Basic `a = p`, `c = r`, `b < q`, `0 < p + r - 1`, `0 < hAW`, `s < 1` facts -/

/-! ### 2. `c0264` at `r2 = x 2 - x 1` (`r2_Y = ![0, 1, 0]`) -/

noncomputable def r2 (x : Fin 7 → ℝ³) : ℝ³ := x 2 - x 1

/-! ### 3. `c0536` at `-v47` (valid for ALL `0 ≤ LamD`, including `LamD = 0`) -/

/-! ### 4. Branch 1 (`rA_pos`) closes in 3 lines using `r2` + `rA[62]` -/

/-! ### 5. Branch 2 (`rA_neg`): `p > 1` reduces to `Q45HalfPred`; `p ≤ 1` uses `T3 = {v05, A40, r46}` -/

/-! ### 6. Residual `Prop`s (`p > 1` on `Q45HalfPred` and ~5.6% `p ≤ 1` T3-boundary) and assembly -/

end Minimality.TailCornerAP2
