module

public import Minimality.M4Sym24
public import Minimality.GenericCovector
public import Minimality.M4bType24
public import Minimality.M4Type24

/-!
# Type 24 — Refereed A10 Lemmas (Task CE)

Formalizes the referee-verified lemmas from `A10-REFEREE.md`:
- `ustar_facings`, `splitAny24_Ustar`, `isRupert_of_Ustar`, and `splitAny24_Ustar_twin` (`U*-Split`);
- `e25_bound`, `e25_w05`, and `e25b` (edge `25` U-bounds);
- `u27_bound` and `z5_gt_z4_w05` (the sign-fixed Farkas lemma);
- `lexAny_or_split_E04P4U` (the `(2 6)(4 5)` transport of `lexAny_or_split_E05P5U`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter
open scoped Topology

namespace Minimality.T24.A10

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7
  Minimality.T24.Sym

/-! ### Part 0: Definitions and Transport Helpers -/

noncomputable def Dl (x : Fin 7 → ℝ³) : ℝ :=
  (1 - oblX6 x 3) * (1 - oblX0 x 5) - oblX0 x 3 * oblX6 x 5

noncomputable def u07 (x : Fin 7 → ℝ³) : ℝ³ :=
  (x 0 - x 1) + omega3 x • (x 2 - x 1)

noncomputable def u27 (x : Fin 7 → ℝ³) : ℝ³ :=
  (1 + omega5 x) • (x 0 - x 1) + (omega3 x * omega5 x - 1) • (x 2 - x 1) +
    (1 + omega3 x) • (x 6 - x 1)

/-! ### Part 1: `ustar_facings`, `splitAny24_Ustar`, `isRupert_of_Ustar`, `splitAny24_Ustar_twin` -/

/-! ### Part 2: `e25_bound`, `e25_w05`, and `e25b` -/

/-! ### Part 3: `u27_bound` and `z5_gt_z4_w05` -/

/-! ### Part 4: `lexAny_or_split_E04P4U` via `Sym24` transport -/

end Minimality.T24.A10
