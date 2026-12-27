module

public import Minimality.Cell2LC

@[expose] public section

set_option autoImplicit false

/-!
# Type 24: the facet functions as inner products with the normals

`b17_frep`: the value of a facet function at a vertex.
-/

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24

namespace Minimality.B17

variable {x : Fin 7 → ℝ³}

/-! ## (3) strict rows at `E` -/

/-- Affine functional of a facet in oblique coordinates at `x1`. -/
theorem b17_frep (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    F.f t (x v) - F.f t (x 1) = oblX0 x v * (F.f t (x 0) - F.f t (x 1)) +
      oblX2 x v * (F.f t (x 2) - F.f t (x 1)) + oblX6 x v * (F.f t (x 6) - F.f t (x 1)) := by
  have h := congrArg (fun y => ⟪F.N t, y⟫) (Minimality.Cell2LC.hrep x F v)
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
  exact h

end Minimality.B17
