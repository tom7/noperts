module

public import Minimality.HeadRowsB
public import Minimality.K02General
public import Minimality.TailLam2Neg
public import Minimality.RowDirs

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.HeadRowsC01635

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE Minimality.HeadRowsC0234 Minimality.HeadRowsB

def dF (Y : Fin 7 → Fin 3 → ℝ) (k : Fin 7) : ℝ :=
  (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y k - Y 2]).det * (-1)
def cC6 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det

abbrev cr3 := RowDirs.cr3
abbrev dotp := RowDirs.dotp
lemma det_eq_dot (u w d : Fin 3 → ℝ) :
    (Matrix.of ![u, w, d]).det = dotp (cr3 u w) d := RowDirs.det_eq_dot u w d
lemma dirlem (n1 n2 : Fin 3 → ℝ) :
    dotp n1 (cr3 n2 (cr3 n1 n2) + cr3 (cr3 n1 n2) n1) = dotp (cr3 n1 n2) (cr3 n1 n2) ∧
    dotp n2 (cr3 n2 (cr3 n1 n2) + cr3 (cr3 n1 n2) n1) = dotp (cr3 n1 n2) (cr3 n1 n2) :=
  RowDirs.dirlem n1 n2 _ rfl

set_option hygiene false in
macro "chk5" : tactic => `(tactic| (
  simp only [dF, cC6, dA2, dA6, dB2, dB5, dg, dH0, dH4, dH5, dE0, cr3, dotp,
    RowDirs.cr3, RowDirs.dotp, Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
    Pi.add_apply, H.hY0, H.hY1, H.hY2, H.hY6]
  try simp only [e30, e31, e32]
  ring))

/-! ## Row (1): rho = x2 - x3 -/

def nA1 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (Y 3 - Y 6) (Y 2 - Y 6)
def nB1 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (Y 5 - Y 3) (Y 2 - Y 3)

/-! ## Row (5): rho = x2 - x0 -/

def nA5 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (Y 1 - Y 0) (Y 2 - Y 0)

/-! ## Satisfiability at the head shape `Yc` (s208headM16_004885) -/

end Minimality.HeadRowsC01635
