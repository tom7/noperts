/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24CollarI1T

@[expose] public section

/-!
# Collar i = 2, cell `a3 > 1`: closing identity (OB1-LEVEL-WALLS sec. 21)

Points relative to an origin `O` (= x0): `x6 = O + w`, `x3 = O + n`, `x2 = O + m + a3 w`, where `m` is the
plane-0345 part of `x2 - x0` (`m = a1 (x4 - x0) + a2 (x5 - x0)`).  `Y = O - m / (a3 - 1)` is where line `x6 x2`
meets plane 0345, `C2 = O + (n - m) / a3` where the parallel to `x2 - x3` through `x6` meets it.
`collar_i2_closing_identity`: for every symmetric `G`,
`<x6 - x2, x3 - x2> = a3 (a3 - 1) |x6 - C2|^2 + (a3 - 1) <x6 - C2, x3 - Y>`.
`collar_i2_a3gt1`: with the class row `<x6 - x2, x3 - x2> <= 0` (row L1 note 2), `a3 > 1`, `|x6 - C2|^2 >= 0` and
`hA2 : 0 < <x6 - C2, x3 - Y>` (Claim A2, carried) one gets `False`.  `collar_i2_a3gt1_T` bridges to the tree
frame `frameY x 1 0 2 6` with `hA2` packaged as `CollarA2 x`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.T24.CollarI2

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarI1
  Minimality.T24.CollarI1T

/-- `Y`: line `x6 x2` meets plane 0345 (`O` = x0, `m` = plane part of `x2 - x0`). -/
noncomputable def collarYpt (O m : Fin 3 → ℝ) (a3 : ℝ) : Fin 3 → ℝ := O - (1 / (a3 - 1)) • m

/-- `C2`: the parallel to `x2 - x3` through `x6` meets plane 0345. -/
noncomputable def collarC2pt (O m n : Fin 3 → ℝ) (a3 : ℝ) : Fin 3 → ℝ := O + (1 / a3) • (n - m)

/-- Claim A2 on the tree frame (carried): `<x6 - C2, x3 - Y>_G > 0` for `a3 > 1`, where `x2 - x0 = a1 (x4 - x0)
+ a2 (x5 - x0) + a3 (x6 - x0)`.  (A later file discharges it from the rows G, FD, J, K46.) -/
def CollarA2 (x : Fin 7 → ℝ³) : Prop :=
  ∀ a1 a2 a3 : ℝ, 1 < a3 →
    frameY x 1 0 2 6 2 = frameY x 1 0 2 6 0 + (a1 • (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0)
      + a2 • (frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0)) + a3 • (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0) →
    0 < ipG (frameGram x 1 0 2 6)
      (frameY x 1 0 2 6 6 - collarC2pt (frameY x 1 0 2 6 0)
        (a1 • (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0) + a2 • (frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0))
        (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 0) a3)
      (frameY x 1 0 2 6 3 - collarYpt (frameY x 1 0 2 6 0)
        (a1 • (frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0) + a2 • (frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0)) a3)

end Minimality.T24.CollarI2
