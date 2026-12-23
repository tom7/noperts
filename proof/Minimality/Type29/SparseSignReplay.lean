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

private def coeff {m n : ℕ} (rows : Fin m → Fin n → ℝ)
    (weight : Fin m → ℝ) (j : Fin n) : ℝ :=
  ∑ i, weight i * rows i j

private def eval {n : ℕ} (row : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ j, row j * x j

private theorem weightedRows_neg {m n : ℕ}
    (rows : Fin m → Fin n → ℝ) (weight : Fin m → ℝ) (x : Fin n → ℝ)
    (j₀ : Fin n)
    (hcoeff : ∀ j, coeff rows weight j ≤ 0)
    (hstrict : coeff rows weight j₀ < 0)
    (hx : ∀ j, 0 ≤ x j) (hx₀ : 0 < x j₀) :
    ∑ i, weight i * eval (rows i) x < 0 := by
  have heq : (∑ i, weight i * eval (rows i) x) =
      ∑ j, coeff rows weight j * x j := by
    simp only [eval, coeff]
    calc
      (∑ i, weight i * ∑ j, rows i j * x j) =
          ∑ i, ∑ j, weight i * (rows i j * x j) := by simp [Finset.mul_sum]
      _ = ∑ j, ∑ i, weight i * (rows i j * x j) := Finset.sum_comm
      _ = ∑ j, (∑ i, weight i * rows i j) * x j := by
        apply Finset.sum_congr rfl
        intro j hj
        calc
          (∑ i, weight i * (rows i j * x j)) =
              ∑ i, (weight i * rows i j) * x j := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
          _ = (∑ i, weight i * rows i j) * x j := by rw [Finset.sum_mul]
  rw [heq]
  have hrest : (∑ j ∈ Finset.univ.erase j₀,
      coeff rows weight j * x j) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    exact mul_nonpos_of_nonpos_of_nonneg (hcoeff j) (hx j)
  have hdecomp : (∑ j, coeff rows weight j * x j) =
      coeff rows weight j₀ * x j₀ +
        ∑ j ∈ Finset.univ.erase j₀, coeff rows weight j * x j := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun j => coeff rows weight j * x j) (Finset.mem_univ j₀)]
  rw [hdecomp]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos hstrict hx₀) hrest

/-- If each input row is nonnegative on a nonnegative vector, but a
nonnegative weighted combination has nonpositive coefficients and a strict
negative coefficient in a positive coordinate, the rows are infeasible. -/
theorem rows_infeasible_of_sparse_certificate {m n : ℕ}
    (rows : Fin m → Fin n → ℝ) (weight : Fin m → ℝ) (x : Fin n → ℝ)
    (j₀ : Fin n)
    (hweight : ∀ i, 0 ≤ weight i)
    (hrows : ∀ i, 0 ≤ ∑ j, rows i j * x j)
    (hcoeff : ∀ j, ∑ i, weight i * rows i j ≤ 0)
    (hstrict : ∑ i, weight i * rows i j₀ < 0)
    (hx : ∀ j, 0 ≤ x j) (hx₀ : 0 < x j₀) : False := by
  have hweighted_nonneg : 0 ≤ ∑ i, weight i * eval (rows i) x := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (hweight i) (hrows i)
  have hweighted_neg := weightedRows_neg rows weight x j₀ hcoeff hstrict hx hx₀
  linarith

end Minimality.Type29.SparseSignReplay

end
