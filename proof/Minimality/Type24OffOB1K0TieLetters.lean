module

public import Minimality.Type24OffOB1Res45
public import Minimality.Type24OffOB1K0G1Tie
public import Minimality.Type24OffOB1K0G1Face7
public import Minimality.Type24OffOB1K0R4Window
public import Minimality.Type24OffOB1K0R4Edge
public import Minimality.Type24OffOB1K0R4E36

/-!
# Type24OffOB1K0TieLetters

Edge-view lex letters lexAny_of_e32a, e32b, e62, e54 for the type-24 K0 tie strata (metric-free: only facet-sign and rim-depth sign hypotheses). (The tie facts k0r47_T3c_empty, k0r47_T3_third, k0r47_T3a_sub_T2 were deleted with Res47, see TOOLBOX-LEAN.)
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.LexCell Minimality.T24.ViewGen Minimality.T24.K0fc

namespace Minimality.T24.K0fc

variable {x : Fin 7 → ℝ³}

/-! ## Letter e32a: view (x3 - x2, x1 - x0), cycle 0 1 6 2 5 -/

/-! ## Letter e32b: view (x3 - x2, x0 - x2), cycle 0 1 6 3 5 -/

def k0tl_c01635 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]

/-! ## Letter e62: view (x6 - x2, x0 - x1), cycle 0 1 6 3 5, vertex 6 on top -/

/-! ## Letter e54: view (x5 - x4, x0 - x1), cycle 0 1 2 3 4 -/

def k0tl_c01234 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

end Minimality.T24.K0fc
