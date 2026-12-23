module

public import Minimality.TailRowsEG
public import Minimality.RowDirs
public import Minimality.HeadRowsC0234

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.TailRowsB

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE Minimality.TailRow2346 Minimality.TailRowsEG

set_option hygiene false in
macro "chk3" : tactic => `(tactic| (
  simp only [dA1, dA2, dA6, dB2, dg, dD4, dF, dBk, A4, e0d, rho3, cr3, nE, nG, dir3, dotp,
    nZ, nA, nC, mc6, D5d, rhoT3, rhoT6, dirT3, dirT6,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply, H.hY0, H.hY1, H.hY2, H.hY6]
  try rw [e30, e31, e32]
  first | ring1 | ring_nf))

lemma dotp_pos0 (r : Fin 3 → ℝ) (h : r 0 ≠ 0) : 0 < dotp r r := RowDirs.dotp_pos0 r h

/-! ## cycle (0,2,6,4) -/

/-! ## Row (4) -/

/-! ## Row (3) -/

/-! ## Row (6) -/

/-! ## Satisfiable instance: tail shape s205M205_002687 of tail_sel.lines (s = 11297/100000,
t = 1231073/1000000); all literals of rows (3) and (6) hold strictly. -/

end Minimality.TailRowsB
