module

public import Minimality.G12Letter
public import Minimality.G13Corner3
public import Minimality.G13TieC
public import Minimality.ViewP

@[expose] public section

set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# G12CellC: reduction of `G12RemCellC` to three scalar conditions (Carbon A398, hand proof formalized)

At the mirror point `y = x o pi24` (with `BoxL2 y F`), `u0 = N7 x N0 = c (E0 + o3 E1)` for a nonzero real `c`
(`E0 = y 0 - y 1`, `E1 = y 2 - y 1`).  The nine sign facts of `P_u70` are, for `c < 0`, facts 1-6
(unconditional) and three conditions `C7 : 1 < r`, `C8`, `C9 : S < 0`.  For `c > 0` (the other orientation of the frame)
the antipodal view `(u0, -v1, -v2)` closes with all signs reversed (`u70n_rupert`).
-/

namespace Minimality.G12CellC

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.ViewCell
  Minimality.G13TieProof Minimality.G13TieCProof Minimality.ViewP Minimality.FootView012
  Minimality.FootView012b Minimality.TailK2Close Minimality.T24 Minimality.CoverOB1
  Minimality.ChainAssembly Minimality.G13Assembly2 Minimality.H24K.SAT Minimality.Frame
  Minimality.RimCell

variable {x : Fin 7 → ℝ³}

/-! ### 1. Vector algebra -/

theorem cross_smul_r (k : ℝ) (a b : ℝ³) : cross a (k • b) = k • cross a b := by
  ext i; fin_cases i <;> simp [cross] <;> ring

/-! ### 2. The nine pairings `<N_t, W>` -/

/-! ### 3. Heights -/

/-! ### 4. Facts 1-6 (unconditional) and the closer for both orientations -/

/-! ### 5. The three conditions and the reduction -/

end Minimality.G12CellC
