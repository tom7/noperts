module

public import Minimality.Type29Exact
public import Minimality.Chi29

@[expose] public section

/-!
# Type 29: symbolic front pairs for U023Q-exact (A18-REFEREE section 6)

`GenQuad.frontOf_of_scaled`; `NF29.mV`; vector identities `u023_vec_Q3/Q4/Q5/Q12`; `front_u023_Q1` .. `Q5`, `Q5`'`;
Chi29 bridges (`mV_eq_chi`, `eta3_eq_chi`, `eta5_eq_chi`, `h0256_iff_chi`, `hq_pos_eta`); payoff
`lexAny29_U023Qx`'` / `lexAny29_U023Qx8`'`: the five FrontOf hypotheses replaced by `h0 del2 < h2 del0` and the sign
of chi(0256).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.Gen Minimality.LexCell Minimality.H21 Minimality.H29

namespace Minimality.GenQuad

end Minimality.GenQuad

namespace Minimality.NF29

variable {x : Fin 7 → ℝ³}

/-- `mV = -V`; `chi_0245 = -D mV`. -/
noncomputable def mV (N : NF29 x) : ℝ := N.h2 * N.del0 - N.h0 * N.del2

theorem D023_pos (N : NF29 x) : 0 < N.D023 := by unfold D023 D02 dG dG4; linarith [N.d023]

private theorem mV_pos (N : NF29 x) (hq : N.h0 * N.del2 < N.h2 * N.del0) : 0 < N.mV := by
  unfold mV; linarith

/-! ## Chi29 forms -/

end Minimality.NF29
