module
public import Minimality.TailRowsE
public import Minimality.TailRow2346

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.TailRowsEG

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE Minimality.TailRow2346

def dF (Y : Fin 7 → Fin 3 → ℝ) (k : Fin 7) : ℝ :=
  (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y k - Y 2]).det * (-1)
def dBk (Y : Fin 7 → Fin 3 → ℝ) (k : Fin 7) : ℝ :=
  (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y k - Y 0]).det
def A4 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 4 0 + Y 4 2 - 1
def e0d (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det

def cr3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
def dotp (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
def nE (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (Y 3 - Y 2) (Y 5 - Y 2)
def nG (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (Y 4 - Y 0) (Y 6 - Y 0)

/-- The common ray `rho = n_E x n_G` of the two tail rows (Carbon A236 (3), (4)). -/
def rho3 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(-dBk Y 2) * dF Y 1 - A4 Y * dF Y 6, Y 4 1 * (dF Y 0 - dF Y 6),
    A4 Y * dF Y 0 - (-dBk Y 2) * dF Y 1]

def dir3 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cr3 (nG Y) (rho3 Y) + cr3 (rho3 Y) (nE Y)

set_option hygiene false in
macro "chk2" : tactic => `(tactic| (
  simp only [dA1, dA2, dA6, dB2, dg, dD4, dF, dBk, A4, e0d, rho3, cr3, nE, nG, dir3, dotp,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply, H.hY0, H.hY1, H.hY2, H.hY6]
  try rw [e30, e31, e32]
  first | ring1 | ring_nf))

lemma x3coords {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) ∧ Y 3 1 = s * Y 4 1 + t * Y 5 1 ∧
      Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun H.hx3 0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith
  · have := congrFun H.hx3 1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith
  · have := congrFun H.hx3 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith

lemma det_eq_dot (u w d : Fin 3 → ℝ) :
    (Matrix.of ![u, w, d]).det = dotp (cr3 u w) d := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, cr3, dotp]; ring

/-! Satisfiable instances. -/

end Minimality.TailRowsEG
