module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! Generic kernel replay for a sparse weighted linear sign certificate. -/

namespace Minimality.Type29.SparseSignReplay

open scoped BigOperators

private def eval {n : ℕ} (row : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ j, row j * x j

end Minimality.Type29.SparseSignReplay

end
