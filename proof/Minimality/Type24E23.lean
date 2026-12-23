module

public import Minimality.Type24W63Radon
public import Minimality.M4Sym24
public import Minimality.Type24Z0
public import Minimality.Type24SAT.K24.Par2546

@[expose] public section

/-!
# Type 24: `E23` mirror, `mustar`/`mu23` coupling, and the `0345` facet cell (`A36`)

Formalizes the A36 referee specs in `Minimality.T24.A20`:
1. `mu23`, `mustar_comp_pi24`, `e23_closes_mu23_pos`: `pi24` transport of `w63_closes_mustar_pos`
   to `E23 = x 3 - x 2` on `{1 < oblX2 x 3, 0 < mu23 x}` with non-tie genericity on `{0,2,3,5,6}`.
2. `mustar_mu23_coupling`, `mustar_eq`, `mu23_eq`, `delta_pos_of_mustar_nonpos`.
3. `facetCell_0345`, `mustar_or_mu23_nonneg`, `mustar_or_mu23_pos`: on `¬ FacetCell24 fs` with
   `be ≤ 1` and `al ≤ 1` (from `par2546_quad`), either `0 ≤ mustar x` or `0 ≤ mu23 x` (strict for
   `be < 1` and `al < 1` under `CbarIn x`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.A20

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.T24.Sym Minimality.T24.M4 Minimality.T24.A15 Minimality.T24.Z0
  Minimality.T24.Par Minimality.T24 Minimality.LexCell

/-! ### 1. `E23` mirror (`mustar_comp_pi24`) -/

/-! ### 2. Coupling & algebraic identities -/

/-! ### 3. `0345` facet cell and `mustar_or_mu23_nonneg` -/

/-! ### 4. The walls `mustar = 0` and `mu23 = 0` (`Task DI`) -/

noncomputable def d3_24 (x : Fin 7 → ℝ³) : ℝ :=
  oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1

noncomputable def d5_24 (x : Fin 7 → ℝ³) : ℝ :=
  oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1

noncomputable def nu0 (x : Fin 7 → ℝ³) : ℝ :=
  d3_24 x * oblX0 x 5 - d5_24 x * oblX0 x 3

noncomputable def nu2 (x : Fin 7 → ℝ³) : ℝ :=
  d3_24 x * oblX2 x 5 - d5_24 x * oblX2 x 3

noncomputable def nu3 (x : Fin 7 → ℝ³) : ℝ := d5_24 x

noncomputable def nu5 (x : Fin 7 → ℝ³) : ℝ := -d3_24 x

private def all6 (f : Fin 6 → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5

end Minimality.T24.A20
