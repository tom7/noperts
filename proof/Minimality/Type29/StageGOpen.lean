module

public import Minimality.Type29.StageGOneLeaf
public import Minimality.Type29.TurnBridge

/-!
# Type 29: the domain of the final argument, and the cell V

`StageGDomain`: the normal form in class K1a with the obtuse corner `OB6`, off `Z`.
`CellV`: a part of it with `s < 1`, without noperts (`not_cellV_of_genResid`).
-/

@[expose] public section

set_option autoImplicit false
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

open StageG in
/-- **Cell V**: the domain of `W2.l1_cell'` (leaves seg15 and seg13). -/
def CellV (N : NF29 x) : Prop :=
  N.s < 1 ∧ N.t < 1 ∧ 0 < g5 N ∧ N.a2 + N.h2 < 1

/-- The domain of Stage G: class K1a, obtuse corner `OB6`, off the stratum `Z`. -/
structure StageGDomain (N : NF29 x) : Prop where
  ha2 : N.a2 < 0
  hb0 : 0 < N.b0
  hV : N.V < 0
  hOB : OB6 x
  hZ : ¬ Z29 x

theorem not_cellV_of_genResid (N : NF29 x) (hD : StageGDomain N) (hres : H29GenResid N.facets) :
    ¬ CellV N := fun hC =>
  hD.hZ (W2.l1_cell' N ((W2.v29_eq N).trans_le hD.hV.le)
    ⟨sub_pos.mpr N.hst, hC.1, hC.2.1, hD.hb0, hC.2.2.1, hC.2.2.2⟩ hres hD.hOB)

end Minimality.H29
