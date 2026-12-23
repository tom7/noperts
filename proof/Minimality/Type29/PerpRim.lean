module

public import MathlibSubset
public import Minimality.HeadAltitude
public import Minimality.Type29.Arc6

/-!
# A169, first claim: at the metric perpendicular, `z3 <= 0`

At a view `V = -Y(-A,-w,1)` on the facet-015 plane with `z5 = z1`, the 5-rim `4 1 5 3 2` is a lex cell unless
`z3(V) <= 0` (`z4 < 0`: increasing 4,1,5,3; `z4 >= 0`: 1 is the only minimum because `z2 > z4`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM Minimality.LexCell Minimality.GenQuad

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

namespace QuadView

theorem inner_N_Y {N : NF29 x} {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (v1 v2 v3 : ℝ) (i : Fin 9) :
    ⟪(s0x_fac29 N.facets).N i, Y N v1 v2 v3⟫ = N.D ^ 2 * ffp a b h c e k s t v1 v2 v3 i := by
  rw [inner_Y, ff_eq L]

end QuadView

end Minimality.H29
