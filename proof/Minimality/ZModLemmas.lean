module

public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Cyclic index lemmas for `ZMod 4` and `ZMod 5`

The successor / predecessor tables and the case split of `ZMod k` for k = 4, 5, stated once.
-/

namespace Minimality

theorem zmod4_add_one : (0 : ZMod 4) + 1 = 1 ∧ (1 : ZMod 4) + 1 = 2 ∧ (2 : ZMod 4) + 1 = 3 ∧
    (3 : ZMod 4) + 1 = 0 := by decide

theorem zmod4_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide

theorem zmod5_add_one :
    (0 : ZMod 5) + 1 = 1 ∧ (1 : ZMod 5) + 1 = 2 ∧ (2 : ZMod 5) + 1 = 3 ∧ (3 : ZMod 5) + 1 = 4 ∧
      (4 : ZMod 5) + 1 = 0 := by decide

theorem zmod5_sub_one :
    (0 : ZMod 5) - 1 = 4 ∧ (1 : ZMod 5) - 1 = 0 ∧ (2 : ZMod 5) - 1 = 1 ∧ (3 : ZMod 5) - 1 = 2 ∧
      (4 : ZMod 5) - 1 = 3 := by decide

theorem zmod5_cases (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide

theorem zmod5_pairs : ∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 →
    (i = 0 ∧ (j = 2 ∨ j = 3 ∨ j = 4)) ∨ (i = 1 ∧ (j = 3 ∨ j = 4 ∨ j = 0)) ∨
    (i = 2 ∧ (j = 4 ∨ j = 0 ∨ j = 1)) ∨ (i = 3 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) ∨
    (i = 4 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) := by decide

end Minimality

end
