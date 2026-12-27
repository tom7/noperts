module

public import Minimality.CornerFrame

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Type 24: the orientation of the frame at vertex `1`
-/

namespace Minimality.ViewP

open scoped RealInnerProductSpace
open Finset Minimality Minimality.Frame Minimality.RimCell

/-- Orientation sign of `frameE x 1 0 2 6`: `+1` if `det > 0`, `-1` if `det < 0`. -/
noncomputable def orientSign (x : Fin 7 → ℝ³) : ℝ :=
  if 0 < (frameE x 1 0 2 6).det then 1 else -1

theorem orientSign_ne_zero (x : Fin 7 → ℝ³) : orientSign x ≠ 0 := by
  unfold orientSign; split_ifs <;> norm_num

end Minimality.ViewP
