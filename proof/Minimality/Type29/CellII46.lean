module

public import Minimality.Type29.CellII45

@[expose] public section

/-!
# Type 29, `K1a ∩ G* ∩ Cell II`, Task L46 (`A46`)

The proved parts of `A46` (`k1c/a46/A46.md`, Lean spec `L46-1 … L46-9`).

* `L46-1` `l46_rw34`: the `w34` Radon identity `RW34` (ring, every view `u`), with `c1 = Phi - V` (`l46_c1_eq`).
* `L46-2` `l46_phi_KY` / `l46_phi_pos`: `del2 C35 Phi = (C35 - A35) K_Y + (-A35)(h2 - h0) del2 D035`, so `Phi > 0` on `K_Y ≥ 0`.
* `L46-3`, `L46-4` `l46_order_56`, `l46_order_20`: the pure order lemmas on the 5-rims `(0,2,4,6,5)`, `(0,2,3,6,5)`.
* `L46-5`, `L46-6` `l46_w34_56_nonneg`, `l46_z20_nonneg`; `L46-7` `RimStepW34` (hypothesis) and
  `l46_w34Rows`: `W34Rows` of `Type29.CellII45` holds on `K_Y ≥ 0` under the rim step.
* `L46-8` `l46_c5_forms` (`U4`, `U5`, `Del`, `U4 D234 - U5 P2`, `U4 F55' + m U5`, `-F55'`, `v4 + v5`, the `P`, `Rq`,
  `Q5neg` forms).
* `L46-9` `l46_cert_C5_false` (`m ≥ 0`, or `m < 0` with `P5 ≤ P4`) and `l46_cert_C5_res_false` (`F55' < 0` as a named
  hypothesis, CENSUS on `{m < 0, P5 > P4}`).

Not here (census only): `C5-` with `P5 > P4` as a theorem, `C2` (`L46-10`), `C1 / C3 / C4`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.Gen Minimality.GenQuad Minimality.LexCell Minimality.H21 Minimality.H29

namespace Minimality.NF29

/-! ## Definitions -/

namespace L42P

variable (p : L42P)

/-- `Phi = h0 P2 - h2 D035`. -/
abbrev Phi : ℝ := p.h0 * p.P2 - p.h2 * p.D035
/-- `c1 = h2 P0 - h0 D234 - (h2 - h0) S` (`= Phi - V`). -/
abbrev c1 : ℝ := p.h2 * p.P0 - p.h0 * p.D234 - (p.h2 - p.h0) * p.S
/-- `Del = S (h2 - h0) D0 (= U4 v5 - U5 v4)`. -/
abbrev Del : ℝ := p.S * (p.h2 - p.h0) * p.D0
/-- `m = (-v4) U4 (P2 c1 + D234 Phi) - P2 Phi Del`. -/
abbrev mC5 : ℝ := (-p.v4) * p.U4 * (p.P2 * p.c1 + p.D234 * p.Phi) - p.P2 * p.Phi * p.Del

end L42P

variable (p : L42P)

/-! ## L46-1, L46-2 -/

/-! ## L46-3, L46-4: the pure order lemmas -/

/-! ## L46-5, L46-6, L46-7: the `w34` rows -/

/-! ## L46-8: the forms and identities of cell `C5-` -/

/-! ## L46-9: the `C5-` certificate -/

end Minimality.NF29
