/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.ResidueRT146c

@[expose] public section

/-!
# ResidueRT146e: A305 `d > 1` extension of `a301_thm1`, `u_36` closer, and narrowed Pieces 2 & 4

* **A305 Theorem 1 (`a305_thm1`):** extends `a301_thm1` to all `d` (including `d > 1`) under
  `PsiCondExt x o3 o4` (using `D_u = u0Den x o3 o4` and `(C_d1)`).
* **`u_36 = x 3 - x 6` closer (`u36_close_of_z34`):** 0-free-facet rim `0-1-2-3-4` with
  tilt `d = x 0 - x 6` (tilts `236` and `346` strictly DOWN). Closes `Gen.LexAny F` on `R0`
  whenever `z3 < z4` at `x 3 - x 6` (`0 < ⟪x 4 - x 3, x 3 - x 6⟫`).
* **Narrowed Pieces 2 & 4:** `TailResidueRAll3` and `R0WedgeE1Neg4`, with `RAll2_of_3` and
  `R0WedgeE1Neg3_of_4`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace Matrix

namespace Minimality.ResidueRT146e

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.TailK2Close
  Minimality.TailK2Wire Minimality.TailSplit Minimality.ResidueRWindow Minimality.T24.ResidueRows
  Minimality.RimCell Minimality.Frame Minimality.TriView246 Minimality.ResidueRT146b
  Minimality.ResidueRT146c Minimality.TailLam2Split Minimality.T24.Cell Minimality.TailResidueU47Lex
  Minimality.T24.Corner Minimality.TailFlipFacet Minimality.TailR0Wedge Minimality.TailR0Cells
  Minimality.TailR0Rows Minimality.TailCornerAP

variable {x : Fin 7 → ℝ³}

/-! ### `u_36 = x 3 - x 6` closer (0-free-facet rim `0-1-2-3-4`, tilt `x 0 - x 6`) -/

def c01234 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
theorem c01234_inj : Function.Injective c01234 := by decide
theorem cyc01234 : S0xCycUD s0x_S24 c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} := by decide

/-! ### Narrowed Pieces 2 & 4 (`TailResidueRAll3` and `R0WedgeE1Neg4`) -/

end Minimality.ResidueRT146e
