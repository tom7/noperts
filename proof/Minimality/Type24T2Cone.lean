module

public import Minimality.Type24WDCell
public import Minimality.Type24WCOrder
public import Minimality.SameView

/-!
# Hidden-`2` cone `T_2` (`cA2 = ![0, 5, 3, 6, 1]`, `cB2 = ![0, 5, 3, 4, 6, 1]`, Carbon A85)

* `FS2` (`uT2_four_facets`, `cA2_cellAt_iff`, `cB2_cellAt_iff`, `CA2CertAt`, `CB2CertAt`, the
  `cA2_lexAny_of_z0_lt` (Lemma Z) / `uT2_depth_signs` results): the `T_2 = {0, 2, 5, 6, 7}` cone around vertex `2`.
  The per-certificate Edge-Plane arrows and the `TwoConeResidue_FS2` chain were deleted
  (11-27 pass 2); the named residue now goes through the cells (`Type24CellWall`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.DeepC

namespace Minimality.T24.TwoCone

/-! ## `T_2` cone cells `cA2 = ![0, 5, 3, 6, 1]` and `cB2 = ![0, 5, 3, 4, 6, 1]` -/

/-- Rim `cA2 = ![0, 5, 3, 6, 1]` (`3.5.0.1.6` reversed, hiding `2` and `4`). -/
def cA2 : ZMod 5 → Fin 7 := ![0, 5, 3, 6, 1]

/-! ## Task FX: Lemma Z (`cA2` unimodal when `z₀ < z₁`) and Corollary Z1 -/

end Minimality.T24.TwoCone
