module

public import Minimality.SignSAT.TRule
public import Minimality.Type08SAT.Shape

@[expose] public section

/-!
# Type 08: the data for the rule and witness rows and the tie rows of the shared bridge (`Minimality.SignSAT`)

* `ruleData`: the facet sets and the silhouette cycles of the 128 facet patterns;
* `tieData`: the line of every pair of facets, as a view with a sign;
* the checks of the data, by the kernel.

The instances are local, as `shape` is: the other files of the type switch them on.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
open Minimality Minimality.H21 Minimality.H29.SAT Minimality.SignSAT
attribute [local instance] Minimality.H08.SAT.shape
namespace Minimality.H08.SAT

/-- The vertex sets of the facets `A = 0123, B = 014, C = 0245, D = 136, E = 146, F = 2356, G = 456`. -/
def f08 : Fin 7 → Finset (Fin 7) :=
  ![{0, 1, 2, 3}, {0, 1, 4}, {0, 2, 4, 5}, {1, 3, 6}, {1, 4, 6}, {2, 3, 5, 6}, {4, 5, 6}]

/-- `patterns.getD p []` is the cycle of the pattern `p` (empty if there is none).  The checks of the rules test it. -/
def patterns : List (List Nat) := [
  [],
  [0, 1, 3, 2],
  [0, 1, 4],
  [0, 2, 3, 1, 4],
  [0, 2, 5, 4],
  [0, 1, 3, 2, 5, 4],
  [0, 1, 4, 5, 2],
  [1, 3, 2, 5, 4],
  [1, 3, 6],
  [0, 1, 6, 3, 2],
  [],
  [0, 2, 3, 6, 1, 4],
  [],
  [0, 1, 6, 3, 2, 5, 4],
  [],
  [1, 4, 5, 2, 3, 6],
  [1, 4, 6],
  [],
  [0, 1, 6, 4],
  [0, 2, 3, 1, 6, 4],
  [],
  [],
  [0, 1, 6, 4, 5, 2],
  [1, 3, 2, 5, 4, 6],
  [1, 3, 6, 4],
  [0, 1, 4, 6, 3, 2],
  [0, 1, 3, 6, 4],
  [0, 2, 3, 6, 4],
  [],
  [],
  [0, 1, 3, 6, 4, 5, 2],
  [2, 3, 6, 4, 5],
  [2, 3, 6, 5],
  [0, 1, 3, 6, 5, 2],
  [],
  [0, 2, 5, 6, 3, 1, 4],
  [0, 2, 3, 6, 5, 4],
  [0, 1, 3, 6, 5, 4],
  [0, 1, 4, 5, 6, 3, 2],
  [1, 3, 6, 5, 4],
  [1, 3, 2, 5, 6],
  [0, 1, 6, 5, 2],
  [],
  [0, 2, 5, 6, 1, 4],
  [0, 2, 3, 1, 6, 5, 4],
  [0, 1, 6, 5, 4],
  [],
  [1, 4, 5, 6],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [1, 3, 2, 5, 6, 4],
  [0, 1, 4, 6, 5, 2],
  [0, 1, 3, 2, 5, 6, 4],
  [0, 2, 5, 6, 4],
  [],
  [],
  [],
  [4, 5, 6],
  [4, 5, 6],
  [],
  [],
  [],
  [0, 2, 5, 6, 4],
  [0, 1, 3, 2, 5, 6, 4],
  [0, 1, 4, 6, 5, 2],
  [1, 3, 2, 5, 6, 4],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [1, 4, 5, 6],
  [],
  [0, 1, 6, 5, 4],
  [0, 2, 3, 1, 6, 5, 4],
  [0, 2, 5, 6, 1, 4],
  [],
  [0, 1, 6, 5, 2],
  [1, 3, 2, 5, 6],
  [1, 3, 6, 5, 4],
  [0, 1, 4, 5, 6, 3, 2],
  [0, 1, 3, 6, 5, 4],
  [0, 2, 3, 6, 5, 4],
  [0, 2, 5, 6, 3, 1, 4],
  [],
  [0, 1, 3, 6, 5, 2],
  [2, 3, 6, 5],
  [2, 3, 6, 4, 5],
  [0, 1, 3, 6, 4, 5, 2],
  [],
  [],
  [0, 2, 3, 6, 4],
  [0, 1, 3, 6, 4],
  [0, 1, 4, 6, 3, 2],
  [1, 3, 6, 4],
  [1, 3, 2, 5, 4, 6],
  [0, 1, 6, 4, 5, 2],
  [],
  [],
  [0, 2, 3, 1, 6, 4],
  [0, 1, 6, 4],
  [],
  [1, 4, 6],
  [1, 4, 5, 2, 3, 6],
  [],
  [0, 1, 6, 3, 2, 5, 4],
  [],
  [0, 2, 3, 6, 1, 4],
  [],
  [0, 1, 6, 3, 2],
  [1, 3, 6],
  [1, 3, 2, 5, 4],
  [0, 1, 4, 5, 2],
  [0, 1, 3, 2, 5, 4],
  [0, 2, 5, 4],
  [0, 2, 3, 1, 4],
  [0, 1, 4],
  [0, 1, 3, 2],
  []]

/-- The facet sets and the cycles. -/
local instance ruleData : RuleData := ⟨f08, patterns⟩
instance : RuleOK :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The view `(number, sign)` along the line of the facets `t` and `s`: row `t`, column `s`. -/
def lineTab : List (List (Nat × Int)) := [
  [(0, 0), (0, -1), (1, 1), (7, -1), (21, 1), (11, 1), (22, 1)],
  [(0, 1), (0, 0), (3, -1), (23, 1), (8, 1), (24, 1), (25, 1)],
  [(1, -1), (3, 1), (0, 0), (26, 1), (27, 1), (13, -1), (18, 1)],
  [(7, 1), (23, -1), (26, -1), (0, 0), (10, -1), (17, 1), (28, 1)],
  [(21, -1), (8, -1), (27, -1), (10, 1), (0, 0), (29, 1), (19, -1)],
  [(11, -1), (24, -1), (13, 1), (17, -1), (29, -1), (0, 0), (20, 1)],
  [(22, -1), (25, -1), (18, -1), (28, -1), (19, 1), (20, -1), (0, 0)]
]

/-- The lines of the pairs of facets. -/
local instance tieData : TieData := ⟨lineTab⟩
instance : TieOK := ⟨by decide +kernel⟩

end Minimality.H08.SAT
