module

public import Minimality.Type29.ChamberQuartet

@[expose] public section

/-! A five-rim bridge for the 012 × 1456 view on the other side of the handover. -/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.LexCell

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- The 1,2,3,6,5 rim of the 012 × 1456 view, with the five front
diagonals. The first alternating quartet allows either front diagonal. -/
def ChamberQFiveCell (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let v := chamberQView N
  (∀ i ∈ ({1, 2, 3, 8} : Finset (Fin 9)), 0 < ⟪F.N i, v⟫) ∧
  (∀ i ∈ ({4, 6, 7} : Finset (Fin 9)), ⟪F.N i, v⟫ < 0) ∧
  ChamberQuartet1236 N ∧
  FrontOf (x 2) (x 5) (x 1) (x 3) v ∧
  FrontOf (x 2) (x 5) (x 1) (x 6) v ∧
  FrontOf (x 3) (x 5) (x 1) (x 6) v ∧
  FrontOf (x 3) (x 5) (x 2) (x 6) v

end Minimality.H29
