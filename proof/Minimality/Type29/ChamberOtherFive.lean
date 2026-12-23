module

public import Minimality.Type29.ChamberAxial
public import Minimality.Type29.ChamberFive

@[expose] public section

/-! The second five-rim tilt of 012 × 1456 reduces the positive axial sector. -/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.LexCell Minimality.H29K1 Minimality.H29S Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- The 1,2,3,6,4 rim of the 012 × 1456 view, with the five front
diagonals. The first alternating quartet also permits a coplanar crossing. -/
def ChamberQOtherCell (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let v := chamberQView N
  (∀ i ∈ ({1, 2, 3, 8} : Finset (Fin 9)), 0 < ⟪F.N i, v⟫) ∧
  (∀ i ∈ ({4, 6, 7} : Finset (Fin 9)), ⟪F.N i, v⟫ < 0) ∧
  ChamberQuartet1236 N ∧
  FrontOf (x 1) (x 3) (x 2) (x 4) v ∧
  FrontOf (x 1) (x 6) (x 2) (x 4) v ∧
  FrontOf (x 1) (x 6) (x 3) (x 4) v ∧
  FrontOf (x 2) (x 6) (x 3) (x 4) v

/-- The signs of the two transverse coefficients of the 2−1 edge. -/
def ChamberEdge21Signs (N : NF29 x) : Prop :=
  P2_sp N.a2 N.b2 N.h2 N.s N.t ≤ N.s ∧ N.t ≤ D234_sp N.a2 N.b2 N.h2 N.s N.t

end Minimality.H29
