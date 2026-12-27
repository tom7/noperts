module
public import Minimality.Type24HoleStatement
public import Minimality.Type24BeltCell
public import Minimality.SplitEdgePlane
public import Minimality.Type24HoleAtlas
public import MathlibSubset
public import Minimality.Q45
public import Minimality.FaceChordEdge
public import Minimality.ClosedCellLex
public import Minimality.Tilt
public import Minimality.Type24ROff
public import Minimality.RimOrder
public import Minimality.DepthSeparated
public import Minimality.MonoCorner

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45 Minimality.T24.A19

/-!
# Type 24 off `OB1`: horizontal views on the double wall

On the double wall `a4 = a5 = 1` the faces `126` (`a = 0`) and
`0345` (`a = 1`) are parallel, and every direction `m = α e4 + β e5` (`e4 = x 4 - x 0`, `e5 = x 5 - x 0`) is
horizontal.  For `α, β > 0` (and `0 < s, t < 1 < s + t`) every facet sign of the views `(m, N3, N3)` and
`(-m, N3, N3)` is derived: `012 016 025 046` are down at `m` at level 1 (through `0`), `235 236 346` up (`dw_n6`,
`dw_n7`, `dw_n8`: affine relations on the top face), `0345` / `126` are decided at level 2 (`bs_n53_neg`).  The rims
are `2 5 0 4 6` at `m` (`rimHA`; the top chain `5 0 4` is never peaked at `0`, `dw_vA`) and `1 2 5 3 4 6` at `-m`
(`rimKD`, the K0D rim; `3` is never peaked, `dw_vB`, and `1` never a valley, `dw_lamB`).  So each view is a lex cell
as soon as its two junctions rise: `⟪x 6 - x 4, m⟫` and `⟪x 2 - x 5, m⟫` both positive (`lexAny_of_horizA`) or both
negative (`lexAny_of_horizB`).  `DwHorizOK`: some `α, β > 0` does one of the two.  The K0D view (`α = 1, β = 0`)
is the boundary case of `horizB`, the Bs view (`m = -e4`) a boundary case of the same family.

Residue: `Q45ResSTO` (= `Q45ResSTN` minus `DwHorizCut`), `Q45ResWO`, **`OpenSpecialO`** (implied by `OpenSpecialN`);
on the double wall with the frame signs the residue piece is exactly `¬ DwHorizOK` (`not_dwHorizOK_of_resO`).
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section HorizDW
open Minimality.LexCell

/-- Rim `2 5 0 4 6` of the horizontal view `(m, N3, N3)` (facets `0345 235 236 346` up, `012 016 025 046 126`
down). -/
def rimHA : ZMod 5 → Fin 7 := ![2, 5, 0, 4, 6]
def UHA : Finset (Fin 9) := {3, 6, 7, 8}
def DnHA : Finset (Fin 9) := {0, 1, 2, 4, 5}

/-! ### The residue after the horizontal double-wall views -/

end HorizDW

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

end Minimality.T24.Cell
