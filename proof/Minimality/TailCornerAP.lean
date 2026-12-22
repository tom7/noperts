/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.TailR0Cells

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace Minimality.TailCornerAP

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailWire Minimality.T24.TailCerts
  Minimality.TailK2Wire Minimality.TailFlipFacet Minimality.TailLam2Split Minimality.TailR0Wedge
  Minimality.TailR0Cells Minimality.T24.Corner

/-! ### 1. Carbon A290 Miracle 2 (`0 < f < r < 1`) & `wBv` coordinates (valid for all `p ≤ a`) -/

noncomputable def wBv_Y (x : Fin 7 → ℝ³) : Fin 3 → ℝ :=
  ![Yf x 3 0, 0, Yf x 3 1 + Yf x 3 2 - 1]

noncomputable def wBv (x : Fin 7 → ℝ³) : ℝ³ :=
  emb (frameE x 1 0 2 6) (wBv_Y x)

/-! ### 2. `c0536` closed cell at `-wBv` (`CellLe` on all of `p ≤ a`, `CellAt` when `0 < LamD`) -/

/-! ### 3. Carbon A290 Miracle 3 (`Q4Conic.pos_of_conic` at `wBv`) -/

/-! ### 4. `c0264`, `c0236`, `c0125` instances on `Dcls = 0` (`p ≤ a` / `a = p`) -/

def c0236 : ZMod 4 → Fin 7 := ![0, 2, 3, 6]

def c0125 : ZMod 4 → Fin 7 := ![0, 1, 2, 5]

/-! ### 5. Reduction of `TailDclsZeroCornerCoreOpen` to the remaining Gram/cell gap -/

end Minimality.TailCornerAP
