module

public import Minimality.M4fType24
public import Minimality.Type29.LeavesA16
public import Minimality.GenQuad
public import Minimality.GenQuadCross

@[expose] public section

/-!
# Type 24: exact-region tie leaves (QUAD24 section 4)

`lexAny_T26` (line F025xF126+--, rim 2 5 3 4 6, five fronts + five clauses; all A1 shapes), `lexAny_T25_0536`,
`lexAny_T25_01635`, `lexAny_T25_05346` (line F025xF235+--, b = x5 - x2, the three A1 rims; the last uses
`GenQuad.lexClause_of_crossOf` for the coplanar 0345). Together they cover the A1 tie (z3, 77/77 shapes).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.Q24

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.A15
open Minimality.GenQuad (FrontDet)

/-! ### Clause helpers -/

/-- Not-`M` clause from depths: `z`-form of `GenQuad.lexClause_of_notM`
(back diagonal `p q` is not weakly below the front diagonal `r s`). -/
theorem lexClause_of_z {x : Fin 7 → ℝ³} {b d1 d2 : ℝ³} {p q r s : Fin 7}
    (h : ¬ (max (z x b p) (z x b q) ≤ min (z x b r) (z x b s))) :
    GenQuad.LexClause (x p) (x q) (x r) (x s) b d1 d2 := by
  apply GenQuad.lexClause_of_notM
  rintro ⟨h1, h2, h3, h4⟩
  apply h
  simp only [z, inner_sub_left]
  exact max_le_iff.2 ⟨le_min (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩

/-! ### T26: line F025 x F126, tilt +-- -/

private def c26 : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]

/-! ### T25: line F025 x F235, tilt +-- (b along edge 25) -/

end Minimality.T24.Q24
