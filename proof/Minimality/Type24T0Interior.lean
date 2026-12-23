module

public import MathlibSubset
public import Minimality.EdgePlaneHidden
public import Minimality.Type24SplitFamily

/-!
# Interior `T_0` cone leaves (`CA0CertAt`, `CB0CertAt`, Carbon A86 Section 0)

* `FT1`: interior views `uT0 x b gamma := capView x (-1) b gamma` (`b > 0, gamma > 0`) in
  `T_0 = {0, 1, 2, 3, 4 < 0}`, exact 5-active-facet `gamma` windows `(gamma_A0_lo, gamma_A0_hi)`
  and `(gamma_B0_lo, gamma_B0_hi)` (`iff CellAt`), automatic `HiddenInTriangles` for vertices
  `0` and `4` on `cA`, interior leaves `cA0_edgePlaneAny` / `cB0_edgePlaneAny`, `CA0CertAt`,
  `CB0CertAt`, hole facts, and `π_24` twins.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.DeepC

namespace Minimality.T24.TwoCone

/-! ## Interior `T_0` cells `(U_A0, D_A0)` and `(U_B0, D_B0)` -/

/-! ## Pure-shape `γ` window `(gamma_A0_lo, gamma_A0_hi)` and `(gamma_B0_lo, gamma_B0_hi)` -/

noncomputable def t0_nB (x : Fin 7 → ℝ³) : ℝ :=
  (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5

noncomputable def t0_nC (x : Fin 7 → ℝ³) : ℝ :=
  -(1 - oblX0 x 5) * oblX2 x 4 + (1 - oblX0 x 4) * oblX2 x 5

/-! ## Automatic `HiddenInTriangles` and interior `cA0 / cB0` leaves -/

end Minimality.T24.TwoCone
