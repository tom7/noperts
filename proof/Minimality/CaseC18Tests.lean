module

public import Minimality.CaseC09Cross
public import Minimality.CaseC18Frame

@[expose] public section

/-!
# Type 18, acute case (c): lengths in the frame

The squared length `a11 = ‖u₁‖²` and the inner product `a12 = ⟪u₁, u₂⟫` of a `Frame18`, and the case split
on `Fin 7`.
-/

namespace Minimality.CaseC18

open Finset Filter Minimality.CaseC09
open scoped RealInnerProductSpace Topology

namespace Shape18
variable (S : Shape18)

end Shape18

namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

noncomputable def a11 (_F : Frame18 x) : ℝ := ⟪x 3 - x 5, x 3 - x 5⟫
noncomputable def a12 (_F : Frame18 x) : ℝ := ⟪x 3 - x 5, x 4 - x 5⟫

end Frame18

lemma fin7_cases (j : Fin 7) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
  revert j; decide

namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

end Frame18

namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

end Frame18

namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

end Frame18
namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

end Frame18

namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

end Frame18

namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

end Frame18
namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

end Frame18

end Minimality.CaseC18

end
