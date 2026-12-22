module

public import Minimality.SilS0XC
public import Minimality.Type24SAT.Facets24
public import Minimality.HiddenCap
public import Minimality.RimCellClosed

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset

namespace Minimality.H21

/-- **Type 24 quad coplanarity from facet 3 (0345).** -/
theorem type24_quad_coplanar {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x) :
    ⟪F.N 3, x 3 - x 0⟫ = 0 ∧ ⟪F.N 3, x 4 - x 0⟫ = 0 ∧ ⟪F.N 3, x 5 - x 0⟫ = 0 := by
  have z0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have z3 : F.f 3 (x 3) = 0 := F.zero 3 3 (by decide)
  have z4 : F.f 3 (x 4) = 0 := F.zero 3 4 (by decide)
  have z5 : F.f 3 (x 5) = 0 := F.zero 3 5 (by decide)
  refine ⟨by rw [F.inner_sub, z3, z0, sub_self],
          by rw [F.inner_sub, z4, z0, sub_self],
          by rw [F.inner_sub, z5, z0, sub_self]⟩

end Minimality.H21
