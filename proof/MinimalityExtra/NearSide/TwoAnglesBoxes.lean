module

public import MinimalityExtra.NearSide.TwoAnglesTerms

/-!
# One wrong sign on the near side: the signs of the polynomials for two angles

For both charts and all eight corners, the numerators `Chart.angleK` and `Chart.angleT` are nonnegative on the unit cube. In most cases the cube need not be
divided: all Bernstein coefficients are nonnegative.
-/

@[expose] public section

namespace MinimalityExtra.OneWrongSignAngles

open BoxCertificate Halves

set_option maxRecDepth 10000

/-- The unit cube, for the denominator `n`. -/
def cube (n : ℕ) : List (ℕ × ℕ) := [(0, n), (0, n), (0, n), (0, n), (0, n), (0, n)]

-- One test after the other, because of the memory.
set_option Elab.async false

theorem testK₁_0 : Halves.test 1 (.num 0 - chart₁.angleK (chart₁.corner 0)) leaf (cube 1) = true := by decide +kernel
theorem testK₁_1 : Halves.test 1 (.num 0 - chart₁.angleK (chart₁.corner 1)) leaf (cube 1) = true := by decide +kernel
theorem testK₁_2 : Halves.test 1 (.num 0 - chart₁.angleK (chart₁.corner 2)) leaf (cube 1) = true := by decide +kernel
theorem testK₁_3 : Halves.test 1 (.num 0 - chart₁.angleK (chart₁.corner 3)) leaf (cube 1) = true := by decide +kernel
theorem testK₁_4 : Halves.test 1 (.num 0 - chart₁.angleK (chart₁.corner 4)) leaf (cube 1) = true := by decide +kernel
theorem testK₁_5 : Halves.test 1 (.num 0 - chart₁.angleK (chart₁.corner 5)) leaf (cube 1) = true := by decide +kernel
theorem testK₁_6 : Halves.test 1 (.num 0 - chart₁.angleK (chart₁.corner 6)) leaf (cube 1) = true := by decide +kernel
theorem testK₁_7 : Halves.test 1 (.num 0 - chart₁.angleK (chart₁.corner 7)) leaf (cube 1) = true := by decide +kernel

theorem testK₂_0 : Halves.test 1 (.num 0 - chart₂.angleK (chart₂.corner 0)) leaf (cube 1) = true := by decide +kernel
theorem testK₂_1 : Halves.test 1 (.num 0 - chart₂.angleK (chart₂.corner 1)) leaf (cube 1) = true := by decide +kernel
theorem testK₂_2 : Halves.test 1 (.num 0 - chart₂.angleK (chart₂.corner 2)) leaf (cube 1) = true := by decide +kernel
theorem testK₂_3 : Halves.test 2 (.num 0 - chart₂.angleK (chart₂.corner 3)) (cut 0 leaf leaf) (cube 2) = true := by decide +kernel
theorem testK₂_4 : Halves.test 1 (.num 0 - chart₂.angleK (chart₂.corner 4)) leaf (cube 1) = true := by decide +kernel
theorem testK₂_5 : Halves.test 1 (.num 0 - chart₂.angleK (chart₂.corner 5)) leaf (cube 1) = true := by decide +kernel
theorem testK₂_6 : Halves.test 2 (.num 0 - chart₂.angleK (chart₂.corner 6)) (cut 1 leaf leaf) (cube 2) = true := by decide +kernel
theorem testK₂_7 : Halves.test 2 (.num 0 - chart₂.angleK (chart₂.corner 7)) (cut 1 leaf (cut 0 leaf (cut 2 leaf leaf))) (cube 2) = true := by decide +kernel

theorem testT₁_0 : Halves.test 1 (.num 0 - chart₁.angleT (chart₁.corner 0)) leaf (cube 1) = true := by decide +kernel
theorem testT₁_1 : Halves.test 1 (.num 0 - chart₁.angleT (chart₁.corner 1)) leaf (cube 1) = true := by decide +kernel
theorem testT₁_2 : Halves.test 1 (.num 0 - chart₁.angleT (chart₁.corner 2)) leaf (cube 1) = true := by decide +kernel
theorem testT₁_3 : Halves.test 1 (.num 0 - chart₁.angleT (chart₁.corner 3)) leaf (cube 1) = true := by decide +kernel
theorem testT₁_4 : Halves.test 1 (.num 0 - chart₁.angleT (chart₁.corner 4)) leaf (cube 1) = true := by decide +kernel
theorem testT₁_5 : Halves.test 1 (.num 0 - chart₁.angleT (chart₁.corner 5)) leaf (cube 1) = true := by decide +kernel
theorem testT₁_6 : Halves.test 1 (.num 0 - chart₁.angleT (chart₁.corner 6)) leaf (cube 1) = true := by decide +kernel
theorem testT₁_7 : Halves.test 1 (.num 0 - chart₁.angleT (chart₁.corner 7)) leaf (cube 1) = true := by decide +kernel

theorem testT₂_0 : Halves.test 1 (.num 0 - chart₂.angleT (chart₂.corner 0)) leaf (cube 1) = true := by decide +kernel
theorem testT₂_1 : Halves.test 1 (.num 0 - chart₂.angleT (chart₂.corner 1)) leaf (cube 1) = true := by decide +kernel
theorem testT₂_2 : Halves.test 1 (.num 0 - chart₂.angleT (chart₂.corner 2)) leaf (cube 1) = true := by decide +kernel
theorem testT₂_3 : Halves.test 1 (.num 0 - chart₂.angleT (chart₂.corner 3)) leaf (cube 1) = true := by decide +kernel
theorem testT₂_4 : Halves.test 1 (.num 0 - chart₂.angleT (chart₂.corner 4)) leaf (cube 1) = true := by decide +kernel
theorem testT₂_5 : Halves.test 1 (.num 0 - chart₂.angleT (chart₂.corner 5)) leaf (cube 1) = true := by decide +kernel
theorem testT₂_6 : Halves.test 1 (.num 0 - chart₂.angleT (chart₂.corner 6)) leaf (cube 1) = true := by decide +kernel
theorem testT₂_7 : Halves.test 1 (.num 0 - chart₂.angleT (chart₂.corner 7)) leaf (cube 1) = true := by decide +kernel

theorem nonneg_of_test {t : Term} {C : Halves} {n : ℕ} (hn : 0 < n) (h : C.test n (.num 0 - t) (cube n) = true) {x₀ x₁ x₂ x₃ x₄ x₅ : ℝ} (h₀ : 0 ≤ x₀ ∧ x₀ ≤ 1)
    (h₁ : 0 ≤ x₁ ∧ x₁ ≤ 1) (h₂ : 0 ≤ x₂ ∧ x₂ ≤ 1) (h₃ : 0 ≤ x₃ ∧ x₃ ≤ 1) (h₄ : 0 ≤ x₄ ∧ x₄ ≤ 1) (h₅ : 0 ≤ x₅ ∧ x₅ ≤ 1) :
    0 ≤ t.val fun i => [x₀, x₁, x₂, x₃, x₄, x₅].getD i 0 := by
  have b : ∀ {x : ℝ}, 0 ≤ x ∧ x ≤ 1 → ((0 : ℕ) : ℝ) ≤ (n : ℕ) * x ∧ ((n : ℕ) : ℝ) * x ≤ (n : ℕ) := fun h => by
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨by rw [Nat.cast_zero]; exact mul_nonneg n0 h.1, mul_le_of_le_one_right n0 h.2⟩
  have := C.sound hn h (z := [x₀, x₁, x₂, x₃, x₄, x₅]) ⟨b h₀, b h₁, b h₂, b h₃, b h₄, b h₅, trivial⟩
  rw [Term.val_sub, Term.val_num, Nat.cast_zero] at this
  linarith only [this]

end MinimalityExtra.OneWrongSignAngles
