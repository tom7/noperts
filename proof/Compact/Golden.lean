module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-!
# The golden ratio
-/

namespace Compact

/-- The golden ratio. -/
noncomputable def golden : ℝ := (1 + √5) / 2

local notation "φ" => golden

theorem golden_sq : φ ^ 2 = φ + 1 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold golden; linarith

theorem golden_one_lt : 1 < φ := by
  have := Real.lt_sqrt (x := 1) (y := 5) (by norm_num) |>.mpr (by norm_num)
  unfold golden; linarith

theorem golden_pos : 0 < φ := one_pos.trans golden_one_lt
theorem golden_lower : 144 / 89 ≤ φ := by nlinarith [golden_sq, golden_one_lt]
theorem golden_upper : φ ≤ 89 / 55 := by nlinarith [golden_sq, golden_one_lt]

end Compact

end
