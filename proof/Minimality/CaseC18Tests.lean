module

public import Minimality.CaseC09Cross
public import Minimality.CaseC18Frame

@[expose] public section

/-!
# Type 18, acute case (c): the crossing tests at the shape's own metric
(`FEWER-FACES-PROOFS.md` §27, continued (2) and (4))

Each test is a rim cycle of the seven points with a view `u` and a tilt `v` in frame coordinates,
the determinant tests `ST` (generated, one lemma per cycle / hidden point), and the open depth
condition at the frame's metric `diag(A, g)`.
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
/-! ### Theorem 5 with `W = F2` (27.17; type 18) -/

namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

end Frame18

end Minimality.CaseC18

end
