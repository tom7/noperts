module

public import Minimality.Type29.Arc6

/-!
# Type 29: more rim rows (seg14, BD, DE), the BG tilt, and the certificate lemma
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM Minimality.LexCell Minimality.GenQuad

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

open StageG StageGL5

namespace QuadView

/-! ### The three new views

`vSeg`: the edge `x1 x4` (facets 124, 1456 edge-on), `vBD`: the edge `x0 x5` (facets 015, 035 edge-on), `vDE`: line 035/124.
-/

/-! ### Rows -/

/-! ### Rows as linear forms (`form_V_ij`: `z_i ≤ z_j` at the view `V`) -/

/-! ### The BG tilt exists (no parameter `w`) -/

/-! ### The certificate lemma (pure algebra) -/

/-- The coefficients of `lfrm α β γ u q r`. -/
def lfc (α β γ u q r : ℝ) : Fin 6 → ℝ :=
  ![α * u, β * q, γ * r, α * q + β * u, α * r + γ * u, β * r + γ * q]

/-! ### The instance: `z3 ≤ z1` at the arc end `Q` -/

/-! ### Satisfiability of the hypotheses on one exact shape each -/

end QuadView

end Minimality.H29
