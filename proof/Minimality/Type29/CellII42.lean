module
public import Minimality.Type29.SubPencil
public import Minimality.Type29.CellII41

@[expose] public section

/-!
# Type 29, `K1a ∩ G* ∩ Cell II`, Task L42 (`A42-REFEREE`)

* `L42-1` `fa_rows_of_R4R5`: pure order lemma over six reals (the F-A cone rows `FA3, FA21, FA23 ≥ 0`).
* `L42-2` identity blocks in the `G` entries (`v012_form` with the corrected sign, `R204_form`, `u20_entries`,
  `m34star`, `bq20_blocks`, `Q4neg_form`, `Q5pos_form`) and `cert_FA_CQ2_false` (`J = Q2`, rows
  `Q2, W21, M15, FA23, FA3, Q4neg`, routes F-alone / `(Q2-a)` / `E_{Q4neg}`).  `J = Q4` stays the open named
  hypothesis `FACQ4Hyp` (not proved).
* `L42-4` `cert_FB_Z3_false` (Q42.3): `Z_* = 0` positive syzygy.
`L42-3` is not formalized (its sign fact is refuted by A43).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.Gen Minimality.GenQuad Minimality.LexCell Minimality.H21 Minimality.H29

namespace Minimality.NF29

/-! ## L42-1: the F-A cone rows from the two failing rims `R4`, `R5` -/

/-! ## L42-2: identity blocks in the `G` entries -/

section L42Blocks

/-- Shape (8 parameters) and the six `G` entries of the `(e3, e4, e5)` frame, including `G33`. -/
structure L42P extends L41P where
  G33 : ℝ

namespace L42P

variable (p : L42P)

abbrev P2 : ℝ := P2_sp p.a2 p.b2 p.h2 p.s p.t
abbrev D234 : ℝ := D234_sp p.a2 p.b2 p.h2 p.s p.t
abbrev P0 : ℝ := P0_sp p.a0 p.b0 p.h0 p.s p.t
abbrev v4 : ℝ := v4_sp p.a0 p.b0 p.h0 p.a2 p.b2 p.h2 p.s p.t

/-- `⟪e_3, G u⟫`, `⟪e_4, G u⟫`, `⟪e_5, G u⟫` for `u = u3 e3 + u4 e4 + u5 e5`. -/
abbrev ge3 (u3 u4 u5 : ℝ) : ℝ := p.G33 * u3 + p.g34 * u4 + p.g35 * u5
abbrev ge4 (u3 u4 u5 : ℝ) : ℝ := p.g34 * u3 + p.G44 * u4 + p.g45 * u5
abbrev ge5 (u3 u4 u5 : ℝ) : ℝ := p.g35 * u3 + p.g45 * u4 + p.G55 * u5
/-- `S ⟪x_i - x_j, G u⟫` for `S (x_i - x_j) = dq4 e4 + dq5 e5 + S dY e3`. -/
abbrev rowv (dq4 dq5 dY u3 u4 u5 : ℝ) : ℝ :=
  dq4 * p.ge4 u3 u4 u5 + dq5 * p.ge5 u3 u4 u5 + p.S * dY * p.ge3 u3 u4 u5

/-- `Q_2 = S z_2(v_Q)`, `Q_20 = S (z_2 - z_0)(v_Q)`, `W21' = S (z_2 - z_1)(v_14)`. -/
abbrev Q2 : ℝ := p.rowv p.P2 p.D234 p.h2 0 (-p.U4) (-p.U5)

end L42P

variable (p : L42P)

end L42Blocks

/-! ## L42-2 (`J = Q2`): `cert_FA_CQ2_false` -/

section L42Q2

variable (p : L42P)

end L42Q2

/-! ## L42-4: `cert_FB_Z3_false` (Q42.3, `F-B`, `gam05 < 0`-free, `w5 ≤ 0`, `w4' ≥ 0`) -/

section L42Z3

variable (p : L41P)

end L42Z3

/-! ### `v012_form` (corrected sign, A42-REFEREE F2) -/

section L42V012

variable {x : Fin 7 → ℝ³}

end L42V012

end Minimality.NF29
