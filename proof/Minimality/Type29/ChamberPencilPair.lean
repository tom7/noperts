module

public import MathlibSubset
public import Minimality.Type29.LeavesA16
public import Minimality.Type29.SubPencil

@[expose] public section

/-! The edge 14 and facet 346 quadrilaterals above the t = 1 wall. -/

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.LexCell
open Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- A ray in the nonnegative corner cone of facet 346 has rim 0143 after a tilt,
with segment 13 in front of 04. The positive coefficient of edge 46 guarantees
strictness in the metric comparison with edge 14. -/
def Chamber346Quad (N : NF29 x) : Prop :=
  let F := s0x_fac29 N.facets
  ∃ (a b : ℝ) (tilt : ℝ³), 0 ≤ a ∧ 0 < b ∧
    let q := a • (x 3 - x 6) + b • (x 4 - x 6)
    (∀ i ∈ ({0, 2, 4, 6} : Finset (Fin 9)), LexPos3 ⟪F.N i, q⟫ ⟪F.N i, tilt⟫ 0) ∧
    (∀ i ∈ ({1, 3, 5, 7, 8} : Finset (Fin 9)), LexPos3 (-⟪F.N i, q⟫) (-⟪F.N i, tilt⟫) 0) ∧
    FrontOf (x 1) (x 3) (x 0) (x 4) q

/-- The two quadrilateral failures are incompatible for every weak obtuse metric. -/
def ChamberPencilPair (N : NF29 x) : Prop :=
  1 < N.t ∧ 0 < N.dG4 ∧ 0 < 1 - N.b0 - N.h0 ∧ Chamber346Quad N

end Minimality.H29

end
