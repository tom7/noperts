module

public import Minimality.Type29.PRows

/-!
# Type 29: the rim 01465 at the edge 12

At the view `v = x2 - x1` the rim 01465 (facets 015 and 1456 on one side) can fail only if one of `z1 < z4`, `z4 < z6`, `z6 < z5` is false: `modesE`.
In the frame `U = x3 - x6`, `B = x4 - x6`, `C = x5 - x6` put `D = (1 - t) B + t C = (s + t - 1) (x1 - x4)`, `al = (1 - t) a + s n`, `be = t a - (s - 1) n`, `n = 1 - b - h`.  Three rows:

* `0 ≤ ⟪D, be U + al B⟫`: rim 0143 at the common direction of the facets 035 and 346;
* `0 ≤ ⟪x2 - x1, al B + be C⟫` and `0 ≤ ⟪x2 - x3, al B + be C⟫`: rim 1235 at the common direction of the facets 035 and 1456.

The first gives `z4 < z6` when `e < t k`; with the second, `z6 < z5`; the first and the third give `z1 < z4` when `t (k - 1) < e`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView

namespace Minimality.H29.RimE
open Minimality.H29.Edge34 Minimality.H29.RimX

def cycE : ZMod 5 → Fin 7 := ![0, 1, 4, 6, 5]
def upE : Finset (Fin 9) := {1, 5}
def dnE : Finset (Fin 9) := {0, 2, 3, 4, 6, 7, 8}

section geom
variable {x : Fin 7 → ℝ³}

end geom

end Minimality.H29.RimE
