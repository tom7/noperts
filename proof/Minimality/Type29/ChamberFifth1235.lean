module

public import MathlibSubset
public import Basic
public import Minimality.SVC
public import Minimality.Type29.LeavesA16
public import Minimality.Type29.SubPencil

@[expose] public section

/-! The 1235 quadrilateral at the fifth corner edge. -/

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.LexCell Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- Facet signs for the 1235 rim when both tangent facets are tilted back. -/
def ChamberFifth1235 (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  let v := x 5 - x 6
  (∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 9)), 0 < ⟪F.N i, v⟫) ∧
  (∀ i ∈ ({4, 6} : Finset (Fin 9)), ⟪F.N i, v⟫ < 0)

end Minimality.H29

end
