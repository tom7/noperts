module

public import Minimality.TailRowsE

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-!
# S225: middle-seam conv-pair fact on the 5-cycle `y = (Y 0, Y 5, Y 2, Y 6, Y 4)`
Carbon A226 part (b): `rho = (0, d5 - F1, F1)`, `sigma = N462 x N250`.
-/

namespace Minimality.SeamRowC05264

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailRowsE

/-- `FF Y i = - det(Y3-Y2, Y5-Y2, Yi-Y2)` (`F_i` of the note; positive for i = 0, 1, 4, 6). -/
def FF (Y : Fin 7 → Fin 3 → ℝ) (i : Fin 7) : ℝ :=
  (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y i - Y 2]).det * (-1)
/-- `d5 = det(Y3-Y2, Y6-Y2, Y5-Y2) = d W + p (1 - e - f)`, `W = q + r - 1`. -/
def DD (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det
/-- The ray `rho = (0, d5 - F1, F1)`, `F1 = d r - f p`. -/
def rhoS (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0), Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0]
/-- `sigma = (a (-c6), D5 (b + c - 1) - a f, f (-b2))`, `-c6 = d+e+f-1`, `-b2 = a+b+c-1`, `D5 = d+e-1`. -/
def sigS (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Y 4 0 * (Y 5 0 + Y 5 1 + Y 5 2 - 1),
    (Y 5 0 + Y 5 1 - 1) * (Y 4 1 + Y 4 2 - 1) - Y 4 0 * Y 5 2,
    Y 5 2 * (Y 4 0 + Y 4 1 + Y 4 2 - 1)]
/-- `M = a (1 - e - f) + d (b + c - 1)`. -/
def MM (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 4 0 * (1 - Y 5 1 - Y 5 2) + Y 5 0 * (Y 4 1 + Y 4 2 - 1)
/-- interior direction used on the two vanishing cell determinants -/
def dirS (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  (FF Y 0 + FF Y 1) • (Y 2 - Y 1) + FF Y 1 • (Y 0 - Y 1)

def yS (Y : Fin 7 → Fin 3 → ℝ) : ZMod 5 → Fin 3 → ℝ := ![Y 0, Y 5, Y 2, Y 6, Y 4]

theorem e3 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) ∧ Y 3 1 = s * Y 4 1 + t * Y 5 1 ∧
      Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
  have h := H.hx3
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun h 0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this
    simp at this; linarith
  · have := congrFun h 1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this
    simp at this; linarith
  · have := congrFun h 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this
    simp at this; linarith

set_option hygiene false in
macro "dexp" : tactic => `(tactic| simp only [FF, DD, rhoS, sigS, MM, dirS, Matrix.det_fin_three,
  Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
  Pi.smul_apply, Pi.add_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6, e.1, e.2.1, e.2.2])

end Minimality.SeamRowC05264
