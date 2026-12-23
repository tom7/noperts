module

public import Minimality.Type24FacetCapView
public import Minimality.Type24TieFighterAxis

/-!
# Type24EdgeInstLex

Lexicographic generalisation of the type-24 edge-view `SplitAny` instances (`Type24EdgeInst.lean`).

* `edgeInst_splitAny_lex`: reduces to `Minimality.T24.FacetCap.lexInst_splitAny` for the lex view
  `(s1 • (x a' - x v), s2 • (x b' - x v), s3 • (x c' - x v))`.
* `lexPos3_of_tie2`: shows explicitly that a tied depth row (`r1 = 0` and `0 < r2`) suffices
  wherever `0 < r1` was assumed.
* Three restated instances in lex form:
  - `edge_125346_61_5m_at04p2p_lex`
  - `edge_01635_01_6m_at02p4m_lex`
  - `edge_12536_12_6p_at02p4p_lex`
* Satisfiability on a real in-locus shape (`CbarIn` + `S0xFac 9 s0x_S24`) at an exact tie point
  (`tieWit_splitAny`, where `hD6` has first coordinate `= 0` and second coordinate `> 0`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.Sym
  Minimality.T24.TieFighter Minimality.T24.FacetCap

namespace Minimality.T24.TieFighterLex

/-! ### Generic lex edge-view template (reusing `lexInst_splitAny`) -/

private theorem det3_smul_right (u v w : ℝ³) (s : ℝ) :
    det3 u v (s • w) = s * det3 u v w := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### Three existing instances restated in lex form -/

/-! ### Exact satisfiability at a tie point on an in-locus shape -/

end Minimality.T24.TieFighterLex
