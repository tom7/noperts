module

public import Minimality.SilS0XC
public import Minimality.SevenTypes
public import Minimality.Type16

@[expose] public section

/-!
# H20S-A: type 20's facets as an `S0xFac`, and the metric-item cells (I_MA, I_MC)

Labels (skeleton = Frame20): `0 m1+, 1 xa, 2 m2+, 3 m1-, 4 m2-, 5 v, 6 xb`.  Facets, indexed as in
`SIL/packages.md` §3.1 (`A..H = 0..7`): `A 134, B 025, C 0135, D 345, E 016, F 026, G 146, H 2456`.
Edges (facet pair): `01 CE, 02 BF, 05 BC, 06 EF, 13 AC, 14 AG, 16 EG, 25 BH, 26 FH, 34 AD, 35 CD,
45 DH, 46 GH`.

Cells (packages §3.3; pattern `A..H`, `t` = up):
* I_MA: `LCG:01625[CvGv]` (up `B E F`), `s05:0162[B^C^]` (literals `A+ G+`).
* I_MC: `s01:0546[C^E^]` (literals `D+ H-`), `s35:1346[C^D^]` (literals `E+ F+ G-`),
  `LCF:01346[C^F^]` (up `B C D F H`), `LBD:2546[B^D^]` (up all but `H`),
  `LAF:01352[AvFv]` (up `B C`).
A line view `L_XY` is `cross (N X) (N Y)`; the frame cell fixes it up to the orientation of the
frame, so each line cell comes with its complemented pattern (`…'`, the view `-u`).
-/

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality
namespace H20S
open Minimality.H21

/-- Facet vertex sets of type 20, `A..H = 0..7`. -/
def h20s_S : Fin 8 → Finset (Fin 7) :=
  ![{1, 3, 4}, {0, 2, 5}, {0, 1, 3, 5}, {3, 4, 5}, {0, 1, 6}, {0, 2, 6}, {1, 4, 6}, {2, 4, 5, 6}]

/-! ### Leaf specifications -/

end H20S
end Minimality
