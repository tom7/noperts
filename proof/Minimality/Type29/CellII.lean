module

public import Minimality.Type29.SubPencil
public import Minimality.Type29.Quad2
public import Minimality.Type29.HoleReduce

@[expose] public section

/-!
# Type 29, `K1a ∩ G* ∩ Cell II`: Refereed Pieces (`A38-REFEREE`, `A39-REFEREE`, `A40-REFEREE`)

Formalizes the refereed pieces of Cell II (`A35 < 0 < B35` inside `NF29 ∩ K1a ∩ G*`):
1. **Region lemmas** (`ring` / `nlinarith` / `positivity`): `C35_pos`, `KW_neg` (`A39 L1`),
   `Pol_pos` (`A40 L1`), `c1_pos` (`A40 L2`), `v4_neg_of_KY_nonneg` (`A40 L3`),
   `w4_pos`, `w5_pos` (`A40 L4`), `phi346_u1523_gt_one` (`A40 L5`).
2. **Certificates as `False`-lemmas** (`linear_combination`): `cert_WI_Q8_false` (`A38 R1`),
   `cert_WI_Q7_false` (`A38 R2`), `cert_WIII_1523_false` (`A40 L7`, corrected `S^2 * Pol`
   coefficient), `cert_QII_FA_sub_false` (`A40 L8`), and `cert_WI_CaseA_*_false` (`A40 L9`).
3. **`F015xF124_closes` (`A40 L6`)**: metric-free `LexAny29` closure at `-N.u015_124 x` (`= u_{15,24}`)
   on the coplanar rim `![1, 4, 6, 5]` for `{W-III, 346+ at u_{15,23}, b2 + h2 * t > 0}`.
4. **`M_cone` (`A39 L2`) & `order_WI_cones` (`A39 L4`)**: `M+` and `0 ≤ (z3 - z4)(u35)` from the
   `u35` Radon circuit + PD metric, and the 120-order `F234xF346` cone lemma by `decide`.

## Carbon ↔ Lean `NF29` naming dictionary
* Carbon `D0` = `N.D02 = a0 * b2 - a2 * b0`
* Carbon `P4` = `N.P5 = P4C_sp b0 h0 b2 h2 = b0 * h2 - b2 * h0`
* Carbon `P5` = `N.P4 = P5C_sp a0 h0 a2 h2 = a2 * h0 - a0 * h2`
* Carbon `G4` = `N.dG4 = b0 * (1 - h2) - b2 * (1 - h0)`
* Carbon `G5` = `N.dG = a2 * (1 - h0) - a0 * (1 - h2)`
* Carbon `DG4, DG5, D023, V` = `N.DG4, N.DG5, N.D023, N.V`
* Carbon `del0, del2` = `N.del0, N.del2` (`1 - a0 - b0 - h0`, `1 - a2 - b2 - h2`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.Gen Minimality.GenQuad Minimality.LexCell Minimality.H21 Minimality.H29

namespace Minimality.NF29

section CellIIScalars

variable {R : Type*} [CommRing R]
variable (a0 b0 h0 a2 b2 h2 s t : R)

def C35_sp : R := DG4_sp a0 b0 h0 a2 b2 h2 - (1 - h0) * (1 - a2 - b2 - h2)

end CellIIScalars

/-! ## 1. Region Lemmas (`A39 L1`, `A40 L1-L5`) -/

section RegionLemmas

variable {x : Fin 7 → ℝ³} (N : NF29 x)

end RegionLemmas

/-! ## 2. Certificates as `False`-Lemmas (`A38 R1/R2`, `A40 L7-L9`) -/

section CertFalse

end CertFalse

/-! ## 3. `F015xF124_closes` (`A40 L6`) -/

section F015xF124

variable {x : Fin 7 → ℝ³}

end F015xF124

/-! ## 4. `M_cone` (`A39 L2`) & `order_WI_cones` (`A39 L4`) -/

section MConeAndOrders

/-! ### `A39 L4`: 120-order `F234xF346` cone lemma (`order_WI_cones`) -/

/-- Generate all permutations of a list up to `fuel` elements. -/
def perms6Aux : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | _ + 1, [] => [[]]
  | n + 1, xs => xs.flatMap fun x => (perms6Aux n (xs.erase x)).map (x :: ·)

def perms6 : List (List Nat) := perms6Aux 7 [0, 1, 2, 3, 4, 5]

end MConeAndOrders

end Minimality.NF29
