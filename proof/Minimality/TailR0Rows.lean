module

public import Minimality.TailR0Wedge
public import Minimality.RimCellClosed
public import Minimality.TailR0Cells
public import Minimality.TailCornerAP

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-!
# s590: zero-guard rows on R0 (Carbon A290, Families A and B)

Family B (cell `c0264 U2378 D045` = `TailR0Cells.I2`): the closure point `x2 - x1` fails D1
(`⟪x0 - x2, x2 - x1⟫ < 0` from OB1), so `¬ IsRupert` puts all four diagonal forms at
`rA = wA = (p, W, 0)` at `<= 0` (rows Q4_1..Q4_4 of A290).
Family A (cell `c0536 U1267 D348` = `TailR0Cells.I1`): `-V47` (`V47 = (q - 1) v_47`) is a closure
point and the cell is nonempty (tilt along `x2 - x4`), so the four diagonal forms at `V47` have one
weak sign (dichotomy; excluding the `<= 0` branch needs a strict point, open).
-/

namespace Minimality.TailR0Rows

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.RimCell
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.T24.ResidueRows
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailWire Minimality.T24.TailCerts
  Minimality.TailK2Wire Minimality.TailR0Wedge Minimality.T24.Corner Minimality.TailR0Cells Minimality.TailCornerAP
  Minimality.TailFlipFacet Minimality.TailLam2Split Minimality.TailClassA Minimality.TailClassALits Minimality.TailRowsC

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-! ### 0. Generic: a closure point with a tilt that breaks its ties gives a nonempty cell -/

/-! ### 1. Scalar facts on R0 -/

/-! ### 2. Family B: the four Q4 rows of `c0264` at `wA = rA` -/

/-! ### 3. Family A: the ray `v_47` of `c0536` -/

noncomputable def wB (x : Fin 7 → ℝ³) : ℝ³ := (x 3 - x 6) + (Yf x 3 1) • (x 6 - x 2)

noncomputable def K4 (x : Fin 7 → ℝ³) : ℝ :=
  (Yf x 3 1 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 0 + Yf x 3 2)

/-! ### 4. The named gap -/

end Minimality.TailR0Rows
