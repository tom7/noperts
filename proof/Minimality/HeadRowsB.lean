module

public import Minimality.HeadRowsC0234

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.HeadRowsB

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailRowsE
  Minimality.HeadRowsC0234

/-! ## Item (1): C0234c, rho = (p, W, 0), sigma = x3 - x2 -/

/-! ## Item (2): C2536, rho = (0, -e1, e1 - e2), sigma = x6 - x2 -/

def eD (Y : Fin 7 → Fin 3 → ℝ) (k : Fin 7) : ℝ :=
  (Matrix.of ![Y 6 - Y 4, Y k - Y 4, Y 6 - Y 3]).det
def cD6 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det

set_option hygiene false in
macro "chk2" : tactic => `(tactic| (
  simp only [eD, cD6, dA2, dA6, dB2, dB5, dg, dH0, dH4, dH5, dE0, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2,
    H.hY6]
  try simp only [e30, e31, e32]
  ring))

/-! ## Satisfiability for (2) -/

noncomputable def Yb : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![573993913199/500000000000, 12871799343/20000000000, 1245905786223/1000000000000],
    ![176177/200000, 27873/1000000, 21627/25000],
    ![587533/500000, 181357/500000, 109851/1000000], ![0, 0, 1]]

/-! ## Item (3): head leaf from rows (1) and c0234b + OB1 signs (row a not needed) -/

/-! ## Satisfiability for (3) (and (1)): head shape s208headM16_004885, lam = 1/10 -/

noncomputable def Yc : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![1217986291929/1000000000000, 108206633563/125000000000, 663461143681/250000000000],
    ![1355281/1000000, 1257/125000, 1047411/1000000],
    ![29607/62500, 48443/62500, 297007/1000000], ![0, 0, 1]]

end Minimality.HeadRowsB
