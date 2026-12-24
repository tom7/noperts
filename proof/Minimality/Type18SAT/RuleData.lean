-- Generated; do not edit by hand.
module

public import Minimality.SignSAT.Chain
public import Minimality.SignSAT.TRule
public import Minimality.Type18SAT.Shape

@[expose] public section

/-!
# Type 18: the data for the rule and witness rows and the tie rows of the shared bridge (`Minimality.SignSAT`)

* `ruleData`: the facet sets and the silhouette cycles of the 256 facet patterns;
* `tieData`: the line of every pair of facets, as a view with a sign;
* `chain`: the order in which one bracket gives all orientations;
* the checks of the data, by the kernel.

The instances are local, as `shape` is: the other files of the type switch them on.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
open Minimality Minimality.H21 Minimality.H29.SAT Minimality.SignSAT
attribute [local instance] Minimality.H18.SAT.shape
namespace Minimality.H18.SAT

/-- The vertex sets of the facets. -/
def f18 : Fin 8 → Finset (Fin 7) :=
  ![{0, 1, 4}, {0, 1, 5}, {0, 3, 4}, {0, 3, 5, 6}, {1, 2, 4, 5}, {2, 4, 6}, {2, 5, 6}, {3, 4, 6}]

/-- `patterns.getD p []` is the cycle of the pattern `p` (empty if there is none).  The checks of the rules test it. -/
def patterns : List (List Nat) :=
  [[], [0,1,4], [0,1,5], [0,4,1,5], [0,3,4], [0,1,4,3], [], [0,3,4,1,5], [0,3,6,5], [], [0,1,5,6,3], [0,3,6,5,1,4],
  [0,4,3,6,5], [0,1,4,3,6,5], [0,1,5,6,3,4], [1,4,3,6,5], [1,4,2,5], [0,1,5,2,4], [0,1,4,2,5], [0,4,2,5], [],
  [0,1,5,2,4,3], [], [0,3,4,2,5], [], [], [0,1,4,2,5,6,3], [0,3,6,5,2,4], [], [], [], [2,4,3,6,5], [2,4,6], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [], [], [1,4,6,2,5], [0,1,5,2,6,4], [0,1,4,6,2,5], [0,4,6,2,5], [],
  [0,1,5,2,6,4,3], [], [0,3,4,6,2,5], [], [], [], [], [], [], [], [], [2,5,6], [], [], [], [], [], [], [],
  [0,3,6,2,5], [], [0,1,5,2,6,3], [0,3,6,2,5,1,4], [0,4,3,6,2,5], [0,1,4,3,6,2,5], [0,1,5,2,6,3,4], [1,4,3,6,2,5],
  [1,4,2,6,5], [0,1,5,6,2,4], [0,1,4,2,6,5], [0,4,2,6,5], [], [0,1,5,6,2,4,3], [], [0,3,4,2,6,5], [0,3,6,2,4,1,5],
  [], [0,1,4,2,6,3], [0,3,6,2,4], [], [], [], [2,4,3,6], [2,4,6,5], [], [], [], [], [], [], [], [0,3,6,4,2,5], [],
  [0,1,5,2,4,6,3], [], [], [], [], [], [1,4,6,5], [0,1,5,6,4], [0,1,4,6,5], [0,4,6,5], [], [0,1,5,6,4,3], [],
  [0,3,4,6,5], [0,3,6,4,1,5], [], [0,1,4,6,3], [0,3,6,4], [], [], [], [3,4,6], [3,4,6], [], [], [], [0,3,6,4],
  [0,1,4,6,3], [], [0,3,6,4,1,5], [0,3,4,6,5], [], [0,1,5,6,4,3], [], [0,4,6,5], [0,1,4,6,5], [0,1,5,6,4],
  [1,4,6,5], [], [], [], [], [], [0,1,5,2,4,6,3], [], [0,3,6,4,2,5], [], [], [], [], [], [], [], [2,4,6,5],
  [2,4,3,6], [], [], [], [0,3,6,2,4], [0,1,4,2,6,3], [], [0,3,6,2,4,1,5], [0,3,4,2,6,5], [], [0,1,5,6,2,4,3], [],
  [0,4,2,6,5], [0,1,4,2,6,5], [0,1,5,6,2,4], [1,4,2,6,5], [1,4,3,6,2,5], [0,1,5,2,6,3,4], [0,1,4,3,6,2,5],
  [0,4,3,6,2,5], [0,3,6,2,5,1,4], [0,1,5,2,6,3], [], [0,3,6,2,5], [], [], [], [], [], [], [], [2,5,6], [], [], [],
  [], [], [], [], [], [0,3,4,6,2,5], [], [0,1,5,2,6,4,3], [], [0,4,6,2,5], [0,1,4,6,2,5], [0,1,5,2,6,4],
  [1,4,6,2,5], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [2,4,6], [2,4,3,6,5], [], [], [],
  [0,3,6,5,2,4], [0,1,4,2,5,6,3], [], [], [0,3,4,2,5], [], [0,1,5,2,4,3], [], [0,4,2,5], [0,1,4,2,5], [0,1,5,2,4],
  [1,4,2,5], [1,4,3,6,5], [0,1,5,6,3,4], [0,1,4,3,6,5], [0,4,3,6,5], [0,3,6,5,1,4], [0,1,5,6,3], [], [0,3,6,5],
  [0,3,4,1,5], [], [0,1,4,3], [0,3,4], [0,4,1,5], [0,1,5], [0,1,4], []]

/-- The facet sets and the cycles. -/
local instance ruleData : RuleData := ⟨f18, patterns⟩
instance : RuleOK :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The view `(number, sign)` along the line of the facets `t` and `s`: row `t`, column `s`. -/
def lineTab : List (List (Nat × Int)) := [
  [(0, 0), (0, -1), (3, 1), (21, 1), (8, -1), (22, 1), (23, 1), (24, 1)],
  [(0, 1), (0, 0), (25, 1), (4, -1), (9, 1), (26, 1), (27, 1), (28, 1)],
  [(3, -1), (25, -1), (0, 0), (2, 1), (29, 1), (30, 1), (31, 1), (15, 1)],
  [(21, -1), (4, 1), (2, -1), (0, 0), (32, 1), (33, 1), (20, 1), (17, -1)],
  [(8, 1), (9, -1), (29, -1), (32, -1), (0, 0), (12, -1), (13, 1), (34, 1)],
  [(22, -1), (26, -1), (30, -1), (33, -1), (12, 1), (0, 0), (14, -1), (19, 1)],
  [(23, -1), (27, -1), (31, -1), (20, -1), (13, -1), (14, 1), (0, 0), (35, 1)],
  [(24, -1), (28, -1), (15, -1), (17, 1), (34, -1), (19, -1), (35, -1), (0, 0)]
]

/-- The lines of the pairs of facets. -/
local instance tieData : TieData := ⟨lineTab⟩
instance : TieOK := ⟨by decide +kernel⟩

/-- The bracket that fixes the chirality: positive in the core. -/
def chir : Nat × Nat × Nat × Nat := (0, 1, 3, 4)

/-- The steps from the chirality to all orientations. -/
def chain : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0,0,1,4,3), (2,0,3,4,1), (0,0,1,4,2), (4,1,2,4,0), (0,0,1,4,5), (1,0,1,5,4), (4,1,4,5,0), (1,0,1,5,2),
  (4,1,2,5,0), (1,0,1,5,3), (3,0,3,5,1), (1,0,1,5,6), (3,0,5,6,1), (2,0,3,4,6), (3,0,3,6,4), (7,3,4,6,0),
  (3,0,5,6,2), (6,2,5,6,0), (4,1,2,4,6), (5,2,4,6,1), (5,2,4,6,5), (4,2,4,5,6), (6,2,5,6,3), (3,3,5,6,2)]

theorem chain_ok : chainOK chir chain = true := by decide +kernel

/-- Three facets that show that the chirality bracket is not zero. -/
theorem chir_free : freeOK chir (2, 0, 1) = true := by decide +kernel

end Minimality.H18.SAT
