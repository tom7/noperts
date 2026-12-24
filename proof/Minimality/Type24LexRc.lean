module

public import Minimality.Type24HiddenCone
public import Minimality.RimCellClosed
public import Minimality.LexCell
public import Minimality.GenericLeaves
public import Minimality.Type24SAT.Facets24
public import Minimality.SlideDS
public import Minimality.RCell24
public import Minimality.SplitRows
public import Minimality.SilS0XA
public import Minimality.RimOrder
public import Minimality.MonoCorner
public import Minimality.Type21SAT.Lex2

@[expose] public section

/-!
# EM: the lex triple `R^(c)_{±}` of the type-24 hidden-cap cover (Hydrogen task EM)

Formalization of `EMSpec.lean` in module form:
- Frame coordinates `lexRc`, `IsRcView`, `exists_RcView`, `LexCellAt`
- Five rim cycles `c1..c5`, cells `U1..U5`, `D1..D5`, `S0xCycUD`, injectivity
- Order lemmas `orderR1`, `orderR2`, `orderR3`, `orderR4_of_lt`, `orderR4_pos_iff`,
  `orderR4_neg_iff`, `orderR5m`, `orderR5p`, `one_lt_A5`
- Leaves `lexAny_of_Rc`, `lexAny_R1..R5p`, `isRupert_of_lexAny`

Note on `orderR4` from `EMSpec.lean`: for `s = 1`, `RobUniLex ↔ A3 < 1` holds (`orderR4_pos_iff`);
for `s = -1`, `RobUniLex ↔ A3 ≤ 1` holds (`orderR4_neg_iff`) because at the tie `A3 = 1`
positivity `a3, b3 > 0` gives `-1 < b3 - a3 < 1`, making `z 6 < z 0 < z 3 < z 2 < z 5`
strictly unimodal (`RobUniLex` = true while `A3 < 1` is false).  The leaves `lexAny_R4p` and
`lexAny_R4m` only require the `←` direction (`orderR4_of_lt`).
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.EM

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell Minimality.T24.HC Minimality.LexCell

variable {x : Fin 7 → ℝ³}

/-! ## The lex triple of a vertex and the view -/

/-! ## The rims: cycles and cells (engine cells, gated) -/

/-! ## Frame values of the corner coordinates -/

/-! ## (i) The order lemmas (corner coordinates only; `A_v := a_v + b_v`) -/

/-! ## (ii) The leaves -/

/-- Every leaf above yields `IsRupert` (`lexAny_isRupert`). -/
theorem isRupert_of_lexAny (F : S0xFac 9 s0x_S24 x) (h : Gen.LexAny F) : IsRupert (univ.image x) :=
  Gen.lexAny_isRupert F (Minimality.H24.SAT.inj_of_fac F) h

end Minimality.T24.EM
