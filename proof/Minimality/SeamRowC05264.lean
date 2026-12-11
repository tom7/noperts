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

theorem cell_051 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, rhoS Y]).det := by
  have e := e3 H
  have h : (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, rhoS Y]).det = Y 5 0*FF Y 0+(1-Y 5 0)*FF Y 1 := by
    dexp; ring
  rw [h]; exact hE50v1

theorem cell_052 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, rhoS Y]).det := by
  have e := e3 H
  have h : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, rhoS Y]).det = Y 5 0*FF Y 0 := by
    dexp; ring
  rw [h]; exact mul_pos H.p50 H.f0

theorem cell_053 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, rhoS Y]).det := by
  have e := e3 H
  have h : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, rhoS Y]).det = (Y 5 0-Y 3 0)*FF Y 0 := by
    dexp; ring
  rw [h]; exact mul_pos (sub_pos.mpr hdp) H.f0

theorem cell_054 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rhoS Y]).det := by
  have e := e3 H
  have h : s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rhoS Y]).det = (Y 5 0-Y 3 0)*FF Y 0 := by
    dexp; ring
  have hp : 0 < (Y 5 0-Y 3 0)*FF Y 0 := mul_pos (sub_pos.mpr hdp) H.f0
  exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact hp)

theorem cell_056 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, rhoS Y]).det := by
  have e := e3 H
  have h : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, rhoS Y]).det = Y 5 0*FF Y 0+(1-Y 5 0)*DD Y := by
    dexp; ring
  rw [h]; exact hE50v6

theorem cell_520 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 2 - Y 5, Y 0 - Y 5, rhoS Y]).det := by
  have e := e3 H
  have h : (Matrix.of ![Y 2 - Y 5, Y 0 - Y 5, rhoS Y]).det = Y 5 0*FF Y 0 := by
    dexp; ring
  rw [h]; exact mul_pos H.p50 H.f0

theorem cell_521 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, rhoS Y]).det := by
  have e := e3 H
  have h : (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, rhoS Y]).det = Y 5 0*FF Y 1 := by
    dexp; ring
  rw [h]; exact mul_pos H.p50 H.f1

theorem cell_523 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 5, Y 3 - Y 5, rhoS Y]).det = 0 ∧ 0 < (Matrix.of ![Y 2 - Y 5, Y 3 - Y 5, dirS Y]).det := by
  have e := e3 H
  constructor
  · dexp; ring
  · have h : (Matrix.of ![Y 2 - Y 5, Y 3 - Y 5, dirS Y]).det = 2 * FF Y 1 ^ 2 := by
      dexp; ring
    rw [h]; have h1 : 0 < FF Y 1 := H.f1; positivity

theorem cell_524 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, rhoS Y]).det := by
  have e := e3 H
  have h : (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, rhoS Y]).det = Y 5 0*FF Y 4 := by
    dexp; ring
  rw [h]; exact mul_pos H.p50 H.f4

theorem cell_526 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, rhoS Y]).det := by
  have e := e3 H
  have h : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, rhoS Y]).det = Y 5 0*DD Y := by
    dexp; ring
  rw [h]; exact mul_pos H.p50 H.d5

theorem cell_260 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, rhoS Y]).det := by
  have e := e3 H
  have h : (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, rhoS Y]).det = DD Y := by
    dexp; ring
  rw [h]; exact H.d5

theorem cell_261 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, rhoS Y]).det = 0 ∧ 0 < (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, dirS Y]).det := by
  have e := e3 H
  constructor
  · dexp; ring
  · have h : (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, dirS Y]).det = FF Y 1 := by
      dexp; ring
    rw [h]; exact H.f1

theorem cell_263 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 6 - Y 2, Y 3 - Y 2, rhoS Y]).det := by
  have e := e3 H
  have h : (Matrix.of ![Y 6 - Y 2, Y 3 - Y 2, rhoS Y]).det = Y 3 0*DD Y := by
    dexp; ring
  rw [h]; exact mul_pos H.p30 H.d5

theorem cell_264 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, rhoS Y]).det := by
  have e := e3 H
  have h : (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, rhoS Y]).det = Y 4 0*DD Y := by
    dexp; ring
  rw [h]; exact mul_pos H.p40 H.d5

theorem cell_265 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 6 - Y 2, Y 5 - Y 2, rhoS Y]).det := by
  have e := e3 H
  have h : (Matrix.of ![Y 6 - Y 2, Y 5 - Y 2, rhoS Y]).det = Y 5 0*DD Y := by
    dexp; ring
  rw [h]; exact mul_pos H.p50 H.d5

theorem cell_640 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, rhoS Y]).det := by
  have e := e3 H
  have h : s * (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, rhoS Y]).det = (t*Y 5 0-Y 3 0)*FF Y 0-s*(1-Y 4 0)*DD Y := by
    dexp; ring
  have hp : 0 < (t*Y 5 0-Y 3 0)*FF Y 0-s*(1-Y 4 0)*DD Y := hE04v6
  exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact hp)

theorem cell_641 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 4 - Y 6, Y 1 - Y 6, rhoS Y]).det := by
  have e := e3 H
  have h : (Matrix.of ![Y 4 - Y 6, Y 1 - Y 6, rhoS Y]).det = Y 4 0*(DD Y-(Y 5 0*Y 3 2-Y 5 2*Y 3 0)) := by
    dexp; ring
  rw [h]; exact hE46v1

theorem cell_642 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 4 - Y 6, Y 2 - Y 6, rhoS Y]).det := by
  have e := e3 H
  have h : (Matrix.of ![Y 4 - Y 6, Y 2 - Y 6, rhoS Y]).det = Y 4 0*DD Y := by
    dexp; ring
  rw [h]; exact mul_pos H.p40 H.d5

theorem cell_643 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 4 - Y 6, Y 3 - Y 6, rhoS Y]).det := by
  have e := e3 H
  have h : (Matrix.of ![Y 4 - Y 6, Y 3 - Y 6, rhoS Y]).det = (Y 4 0-Y 3 0)*DD Y+Y 3 0*FF Y 4 := by
    dexp; ring
  rw [h]; exact hE46v3

theorem cell_645 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 4 - Y 6, Y 5 - Y 6, rhoS Y]).det := by
  have e := e3 H
  have h : (Matrix.of ![Y 4 - Y 6, Y 5 - Y 6, rhoS Y]).det = (Y 4 0-Y 5 0)*DD Y+Y 5 0*FF Y 4 := by
    dexp; ring
  rw [h]; exact hE46v5

theorem cell_401 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, rhoS Y]).det := by
  have e := e3 H
  have h : s * (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, rhoS Y]).det = (t-1)*FF Y 0+s*(1-Y 4 0)*(FF Y 0-FF Y 1) := by
    dexp; ring
  have hp : 0 < (t-1)*FF Y 0+s*(1-Y 4 0)*(FF Y 0-FF Y 1) := hE04v1
  exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact hp)

theorem cell_402 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, rhoS Y]).det := by
  have e := e3 H
  have h : s * (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, rhoS Y]).det = (t*Y 5 0-Y 3 0)*FF Y 0 := by
    dexp; ring
  have hp : 0 < (t*Y 5 0-Y 3 0)*FF Y 0 := mul_pos (sub_pos.mpr htdp) H.f0
  exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact hp)

theorem cell_403 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, rhoS Y]).det := by
  have e := e3 H
  have h : s * (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, rhoS Y]).det = t*(Y 5 0-Y 3 0)*FF Y 0 := by
    dexp; ring
  have hp : 0 < t*(Y 5 0-Y 3 0)*FF Y 0 := mul_pos (mul_pos H.ht (sub_pos.mpr hdp)) H.f0
  exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact hp)

theorem cell_405 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, rhoS Y]).det := by
  have e := e3 H
  have h : s * (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, rhoS Y]).det = (Y 5 0-Y 3 0)*FF Y 0 := by
    dexp; ring
  have hp : 0 < (Y 5 0-Y 3 0)*FF Y 0 := mul_pos (sub_pos.mpr hdp) H.f0
  exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact hp)

theorem cell_406 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rhoS Y]).det := by
  have e := e3 H
  have h : s * (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rhoS Y]).det = (t*Y 5 0-Y 3 0)*FF Y 0-s*(1-Y 4 0)*DD Y := by
    dexp; ring
  have hp : 0 < (t*Y 5 0-Y 3 0)*FF Y 0-s*(1-Y 4 0)*DD Y := hE04v6
  exact (mul_pos_iff_of_pos_left H.hs).mp (by rw [h]; exact hp)

theorem yS_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : Function.Injective (yS Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc5 i
  have hj := zc5 j
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [yS] at hij; exact absurd hij (hne _ _ (by decide)))

theorem yS_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 5, yS Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

theorem rho_closure {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yS Y)) ∧
      rhoS Y ∈ closure (cellSet (Finset.univ.image Y) (yS Y)) := by
  refine mem_closure_cellSet_dir (d := dirS Y) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc5 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · exact Or.inl (cell_051 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_052 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_053 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_054 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_056 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_520 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_521 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inr (cell_523 H)
  · exact Or.inl (cell_524 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_526 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_260 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inr (cell_261 H)
  · exact Or.inl (cell_263 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_264 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_265 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_640 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_641 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_642 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_643 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_645 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_401 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_402 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_403 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_405 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)
  · exact Or.inl (cell_406 H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5)

theorem sigma_closure {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yS Y))
    (hS1 : -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det ≤
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det)
    (hM0 : 0 ≤ MM Y)
    (hM1 : MM Y ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) :
    sigS Y ∈ closure (convSet (yS Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (yS_inj H) yS_mem hq₀) fun i => ?_
  have e := e3 H
  have hmc6 : 0 < -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := neg_pos.mpr H.c6
  have hmb2 : 0 < -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := neg_pos.mpr H.b2
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · show 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, sigS Y]).det
    have h : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, sigS Y]).det = 0 := by dexp; ring
    rw [h]
  · show 0 ≤ (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, sigS Y]).det
    have h : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, sigS Y]).det =
        (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) * MM Y := by dexp; ring
    rw [h]; exact mul_nonneg hmc6.le hM0
  · show 0 ≤ (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, sigS Y]).det
    have h : (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, sigS Y]).det = 0 := by dexp; ring
    rw [h]
  · show 0 ≤ (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, sigS Y]).det
    have h : (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, sigS Y]).det =
        (-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) *
          ((Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det -
            (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det)) := by dexp; ring
    rw [h]; exact mul_nonneg hmb2.le (by linarith)
  · show 0 ≤ (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, sigS Y]).det
    have h : (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, sigS Y]).det =
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det *
          ((-(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det) - MM Y) := by dexp; ring
    rw [h]; exact mul_nonneg H.a2.le (by linarith)

/-- **S225**: seam conv-pair fact. -/
theorem s225_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hdp : Y 3 0 < Y 5 0) (htdp : Y 3 0 < t * Y 5 0)
    (hE50v1 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1)
    (hE50v6 : 0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y)
    (hE04v1 : 0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1))
    (hE04v6 : 0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y)
    (hE46v1 : 0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)))
    (hE46v3 : 0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4)
    (hE46v5 : 0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4)
    (hS1 : -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det ≤
      (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det)
    (hM0 : 0 ≤ MM Y)
    (hM1 : MM Y ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ sigS Y) ⬝ᵥ rhoS Y := by
  obtain ⟨hq₀, hρ⟩ := rho_closure H hdp htdp hE50v1 hE50v6 hE04v1 hE04v6 hE46v1 hE46v3 hE46v5
  have hσ := sigma_closure H hq₀ hS1 hM0 hM1
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (yS Y)
    (yS_inj H) (Finset.univ.image Y) yS_mem hρ hσ hlt)

/-- Satisfiability: the K02 seam shape satisfies `Facts` and all twelve hypotheses. -/
theorem s225_instance :
    ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), Facts Y s t ∧ Y 3 0 < Y 5 0 ∧ Y 3 0 < t * Y 5 0 ∧
      0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * FF Y 1 ∧
      0 < Y 5 0 * FF Y 0 + (1 - Y 5 0) * DD Y ∧
      0 < (t - 1) * FF Y 0 + s * (1 - Y 4 0) * (FF Y 0 - FF Y 1) ∧
      0 < (t * Y 5 0 - Y 3 0) * FF Y 0 - s * (1 - Y 4 0) * DD Y ∧
      0 < Y 4 0 * (DD Y - (Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0)) ∧
      0 < (Y 4 0 - Y 3 0) * DD Y + Y 3 0 * FF Y 4 ∧
      0 < (Y 4 0 - Y 5 0) * DD Y + Y 5 0 * FF Y 4 ∧
      -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det ≤
        (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det ∧
      0 ≤ MM Y ∧ MM Y ≤ -(Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det := by
  refine ⟨![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![41/40, 299/100, 293/200], ![9/10, 23/20, 3/2],
    ![21/20, 17/20, 1/20], ![0, 0, 1]], 9/10, 23/10, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [Matrix.det_fin_three]
  all_goals norm_num [FF, DD, MM, Matrix.det_fin_three]

end Minimality.SeamRowC05264
