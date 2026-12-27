module

public import Minimality.Cell2E9
public import Minimality.Type24VVFree

@[expose] public section

/-!
# Type 24: depths in oblique coordinates
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC

namespace Minimality.C2E9

variable {x : Fin 7 → ℝ³}

/-- Depth relation at any view `w`: `<x v - x1, w>` in the frame `x0,x2,x6` at `x1`. -/
theorem depth_rel (F : S0xFac 9 s0x_S24 x) (w : ℝ³) (v : Fin 7) :
    ⟪x v, w⟫ - ⟪x 1, w⟫ = oblX0 x v * (⟪x 0, w⟫ - ⟪x 1, w⟫) +
      oblX2 x v * (⟪x 2, w⟫ - ⟪x 1, w⟫) + oblX6 x v * (⟪x 6, w⟫ - ⟪x 1, w⟫) := by
  have e : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    rw [(Minimality.T24.M4.type24OfFac F).rep v]; abel
  rw [← inner_sub_left, e]
  simp only [inner_add_left, real_inner_smul_left, inner_sub_left]

end Minimality.C2E9
