module

public import Minimality.LCCell
public import Minimality.R16Lex
public import Minimality.HEnd

/-!
# A582: the `LC016` foot-view letter on the R16 tie residue (rims `0-6-3-5` and `0-6-3-2-5`)

Referee of Carbon A582 (w727/a582t).  View `WvC = (u', 0, v')` (`u' = g22 + h02`, `v' = g00 + h02`), facet `016`
edge-on, chord `0-6`, apex `1`.
* `lc016_0635`: `235` down at `WvC` (and `025`, `236` down, `0345`, `346` up) gives the 4-rim `0-6-3-5`; three
  distinct depths close (any 3-cycle is unimodal).
* `lc016_06325`: `235` up gives the 5-rim `0-6-3-2-5`; closes when `z2 < z3`, `z2 < z5`, `z5 < z6` (`h016(5) < 1`).
* Facet signs: `0345` up from `<N3, x6 - x1> ≥ 0`; `346` up from `<N8, x0 - x1> ≥ 0` (on R16: `R16Lex.n8_up`);
  `025` down iff `u' < ω5 v'`, `236` down iff `v' < ω3 u'`; `u', v' > 0` from `OB1`.
Census (w727/a582t, 137 exact slice points: tie, R16, G10DU incl. BoxR1a, hole rows, Cell 1, z5 ≥ max (z2, z3),
σ6 < 0, ¬ Res635): `LC016` (either rim) closes 127; the 10 others have `235` up at `WvC`, `h016(5) ≥ 1`, `e < 1`.
`Ax.m` (`Cell1E2V.e2v_fail'` rows at `x4 - x0`, NOT a module) holds on 135; the 2 others fail `z2 < z5` (both
closed by `LC016`).  No sampled point fails both.  Carbon's `e ≥ 1` is false on 18 of the 137.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.A582

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Kenobi Minimality.T24.HC
  Minimality.Cell2LC Minimality.LCCell Minimality.H24K.SAT Minimality.FootView126 Minimality.LC126Red

variable {x : Fin 7 → ℝ³}

/-! ### `u', v' > 0` from `OB1` -/

/-! ### Facet signs at `WvC` -/

/-! ### Depth comparisons at the foot view -/

theorem depth_lt (hu : 0 < Uu x) (hv : 0 < Vv x) {s t : Fin 7} (h : ⟪x s - x t, WvC x⟫ < 0) :
    ⟪x s, footVec (x 0) (x 6) (x 1)⟫ < ⟪x t, footVec (x 0) (x 6) (x 1)⟫ := by
  have hκ : 0 < (Uu x + Vv x)⁻¹ := inv_pos.2 (by linarith)
  have := depth_smul (Uu x + Vv x)⁻¹ (WvC x) (x s) (x t)
  rw [← footVec_eq_smul x hu hv] at this
  have : (Uu x + Vv x)⁻¹ * ⟪x s - x t, WvC x⟫ < 0 := mul_neg_of_pos_of_neg hκ h
  linarith

/-! ### The 4-rim `0 - 6 - 3 - 5` (`235` down) -/

/-! ### The 5-rim `0 - 6 - 3 - 2 - 5` (`235` up) -/

/-! ### Consumer form on the R16 tie slice -/

end Minimality.A582
