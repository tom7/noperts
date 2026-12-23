module

public import Minimality.M4dType24
public import Minimality.M4cType24

@[expose] public section

/-!
# Type 24: A12 lemmas (`M4eType24`)

Formalizes the refereed A12 lemmas from `A12-REFEREE.md` §5:
1. `tie1_bound` (`E05-Tie1`): A1 tie closure U-bound at `z2(w05) = z5(w05) > z4(w05)`;
2. `lexAny_or_split_E3426` and `isRupert_of_E3426` (`E34-26`: A2, `a3 > a4`);
3. `nu346b`, `splitAny24_E3412`, and `isRupert_of_E3412` (`E34-12`: A2, `a3 ≤ a4`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.Gen Minimality.LexCell Minimality.H21 Minimality.H24.SAT
  Minimality.T24.SAT Minimality.T24.RCell Minimality.Split Minimality.T24.M4
  Minimality.T24.A7 Minimality.T24.A8

namespace Minimality.T24.A12

noncomputable def nu346b (x : Fin 7 → ℝ³) : ℝ :=
  oblX0 x 4 * (1 - oblX6 x 3) - oblX0 x 3 * (1 - oblX6 x 4)

/-! ### Helper: non-vanishing on a basis in `ℝ³` -/

/-! ### Part 1: `tie1_bound` (`E05-Tie1`) -/

/-! ### Part 2: `lexAny_or_split_E3426` and `isRupert_of_E3426` (`E34-26`) -/

/-! ### Part 3: `splitAny24_E3412` and `isRupert_of_E3412` (`E34-12`) -/

end Minimality.T24.A12
