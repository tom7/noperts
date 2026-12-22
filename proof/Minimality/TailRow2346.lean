module

public import Minimality.TailRowsE

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

namespace Minimality.TailRow2346

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE

def dA1 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det
def dA2 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det
def dA6 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
def dB2 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det
def dg (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det
def dD4 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det

def yT (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 2, Y 3, Y 4, Y 6]

set_option hygiene false in
macro "chk" : tactic => `(tactic| (
  simp only [dA1, dA2, dA6, dB2, dg, dD4, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
  try rw [e30, e31, e32]
  ring))

end Minimality.TailRow2346
