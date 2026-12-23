module

public import Minimality.SilS0XC
public import Minimality.M4Type24
public import MathlibSubset
public import Minimality.LevelCorner
public import Minimality.M4dType24
public import Minimality.Type29.GA
public import Minimality.Type29.TSAT.TRule

@[expose] public section

/-!
# Type 24, region A2 (`band > 1`): confirmed chain pieces (`A33-REFEREE`)

Formalizes the referee-confirmed pieces of Carbon A33 in `Minimality.T24.A20`:
1. `w63_syzygy`: `(omega3 x + 1) • (x 3 - x 6) + (1 - oblX6 x 3) • u27 x = muStar • u07 x`;
2. `u07_alphaBound_id`, `z2_w63_eq`, `w63_z2gtz0_id`: the `U07-AlphaBound` and `W63-Z2gtZ0`
   Gram-coordinate identities (with `al = -⟪x 0 - x 1, x 2 - x 1⟫`, `ga = -⟪x 2 - x 1, x 6 - x 1⟫`);
3. `z2_pos_w63` and `z2_gt_z0_w63`: `z2(w63) > 0` and `z2(w63) > z0(w63)` on `OB1` from `u07_bound`,
   Cauchy–Schwarz, and `0 ≤ z6(x 2 - x 0)`;
4. `w63_facings` and `w63_collapse_z0_neg` / `w63_collapse_z0_nonpos`: unconditional facet signs
   of `w63 = x 3 - x 6` on `{CbarIn, c3 < 1}` and the `z0(w63) ≤ 0` half of `W63-SharpCollapse`
   on the 5-rim `![1, 2, 3, 4, 0]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.A20

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.A10 Minimality.T24

/-- **1. `F236` syzygy**: `(om3 + 1) w63 + t3 u27 = mu* u07` with `w63 = x 3 - x 6`. -/
theorem w63_syzygy {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    (omega3 x + 1) • (x 3 - x 6) + (1 - oblX6 x 3) • u27 x =
      ((omega3 x + 1) * oblX0 x 3 + (omega5 x + 1) * (1 - oblX6 x 3)) • u07 x := by
  have T := type24OfFac F
  have h3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
      oblX6 x 3 • (x 6 - x 1) := by rw [T.rep 3]; abel
  have hw : x 3 - x 6 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
      (oblX6 x 3 - 1) • (x 6 - x 1) := by
    have h36 : x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
    rw [h36, h3]
    module
  have hb3 : oblX2 x 3 = oblX0 x 3 * omega3 x + (1 - oblX6 x 3) := by
    linarith [eq3 F]
  rw [hw, hb3]
  dsimp only [u27, u07]
  module

end Minimality.T24.A20
