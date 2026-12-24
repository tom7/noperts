module

public import Simplex5.Simplex5Lift

/-!
# Long edges

If the means of two rows are at a squared distance above 9/4, then the rows
have different majority labels in one triangle (`long_edge`). The labels are the
largest and the smallest vertex in the direction of the difference. The
distance is bounded in terms of the sum of the two misses.
-/

@[expose] public section

namespace Simplex5

open scoped RealInnerProductSpace

local notation "E5" => EuclideanSpace ℝ (Fin 5)

variable {x y w : Fin 6 → ℝ}

/-- A mean of numbers which are at most `g i - c` except at `i`. -/
theorem sum_le_of_gap (hw : Row w) (g : Fin 6 → ℝ) (i : Fin 6) (c : ℝ)
    (h : ∀ k, k ≠ i → g k ≤ g i - c) : ∑ k, w k * g k ≤ g i - (1 - w i) * c := by
  have a : ∀ k ∈ Finset.univ, w k * g k ≤ w k * (g i - c) + if k = i then w k * c else 0 := by
    intro k _
    split_ifs with e
    · subst e
      linarith
    · linarith [mul_le_mul_of_nonneg_left (h k e) (hw.nonneg k)]
  refine (Finset.sum_le_sum a).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw.tot, Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ite_true]
  ring

theorem inner_mean (w : Fin 6 → ℝ) (v : E5) : ⟪v, mean w⟫ = ∑ k, w k * ⟪v, vertex k⟫ := by
  simp only [mean, inner_sum, real_inner_smul_right]

/-- The mean relative to a point. -/
theorem mean_sub (hw : Row w) (c : E5) : mean w - c = ∑ k, w k • (vertex k - c) := by
  simp only [mean, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw.tot, one_smul]

theorem norm_mean_sub_le (hw : Row w) (i : Fin 6) :
    ‖mean w - vertex i‖ ≤ (1 - w i) * √3 := by
  rw [mean_sub hw]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, Real.norm_of_nonneg (hw.nonneg _)]
  refine (sum_le_of_gap hw (fun k => ‖vertex k - vertex i‖) i (-√3) fun k _ => ?_).trans_eq ?_
  · rw [sub_self, norm_zero, sub_neg_eq_add, zero_add]
    exact Real.le_sqrt_of_sq_le (dist_le_three k i)
  · simp

/-- Twice the distance from a midpoint to a vertex. -/
theorem norm_add_edges_le {i k : Fin 6} (ne : k ≠ i) (j : Fin 6) :
    ‖(vertex i - vertex j) + (vertex k - vertex j)‖ ≤ 3 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  have tab : ∀ i j k, k ≠ i → 2 * len i j + 2 * len k j ≤ len i k + 441 := by decide +kernel
  have t : 2 * (len i j : ℝ) + 2 * len k j ≤ len i k + 441 := by exact_mod_cast tab i j k ne
  have p := parallelogram_law_with_norm ℝ (vertex i - vertex j) (vertex k - vertex j)
  rw [sub_sub_sub_cancel_right] at p
  linarith [dist_vertex i j, dist_vertex k j, dist_vertex i k]

/-- The change of the edge from `i` to `j` when one end moves to another vertex. -/
theorem inner_edge_le {i j k : Fin 6} (ne : i ≠ j) (s : Same i j) (hk : k ≠ i) :
    2 * ⟪vertex i - vertex j, vertex k - vertex i⟫ ≤ -3 := by
  have tab : ∀ i j k, i ≠ j → Same i j → k ≠ i → 147 + len j k ≤ len j i + len k i := by
    decide +kernel
  have t : 147 + (len j k : ℝ) ≤ len j i + len k i := by exact_mod_cast tab i j k ne s hk
  rw [← neg_sub (vertex j) (vertex i), inner_neg_left, inner_edges]
  linarith

/-- The length of the difference, for any two labels in one triangle. -/
theorem dist_mean_le_misses (hx : Row x) (hy : Row y) {i j : Fin 6} (ne : i ≠ j)
    (s : Same i j) : ‖mean x - mean y‖ ^ 2 ≤
      3 - 3 * ((1 - x i) + (1 - y j)) * (1 - ((1 - x i) + (1 - y j))) := by
  -- Moving one end of the edge changes the squared length by at least 3 times the miss.
  have move {w : Fin 6 → ℝ} (hw : Row w) {i j : Fin 6} (ne : i ≠ j) (s : Same i j) :
      2 * ⟪vertex i - vertex j, mean w - vertex i⟫ ≤ -(1 - w i) * 3 := by
    rw [mean_sub hw, inner_sum, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans_le ((sum_le_of_gap hw
      (fun k => 2 * ⟪vertex i - vertex j, vertex k - vertex i⟫) i 3 fun k h => ?_).trans_eq ?_)
    · rw [real_inner_smul_right]
      ring
    · simpa using inner_edge_le ne s h
    · simp only [sub_self, inner_zero_right]
      ring
  have a := move hx ne s
  have b := move hy ne.symm s.symm
  have c := (norm_sub_le (mean x - vertex i) (mean y - vertex j)).trans
    (add_le_add (norm_mean_sub_le hx i) (norm_mean_sub_le hy j))
  rw [← add_mul] at c
  have d := pow_le_pow_left₀ (norm_nonneg _) c 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at d
  have e : mean x - mean y =
      (vertex i - vertex j) + ((mean x - vertex i) - (mean y - vertex j)) := by abel
  rw [← neg_sub (vertex i) (vertex j), inner_neg_left] at b
  rw [e, norm_add_sq_real, dist_same ne s, inner_sub_right]
  linarith

/-- The computation for `long_edge`. Here `n` is the length, `g` the range of the
vertices in the direction of the difference times `n`, `d` the length of the
edge and `e` the sum of the misses. -/
theorem long_edge_real {n g d e : ℝ} (n0 : 3/2 < n) (d3 : d ^ 2 = 3) (e0 : 0 ≤ e)
    (gn : n ^ 2 ≤ g) (gd : g ≤ n * d) (h : n ^ 2 ≤ g - e * (2 * g - 3 * n)) :
    e < 1/2 ∧ n ^ 2 ≤ 3 - 3/2 * e := by
  have p : 0 < n := by linarith
  have e1 : e < 1/2 := by
    by_contra c
    have c := not_lt.mp c
    have a := mul_le_mul_of_nonneg_right gn (show 0 ≤ 2 * e - 1 by linarith)
    have b := mul_pos (mul_pos (show 0 < e by linarith) p) (show 0 < n - 3/2 by linarith)
    nlinarith
  refine ⟨e1, ?_⟩
  have q : 0 ≤ 1 - 2 * e := by linarith
  have a := mul_le_mul_of_nonneg_right gd q
  have b : n ≤ d * (1 - 2 * e) + 3 * e := by
    refine le_of_mul_le_mul_left ?_ p
    linarith
  have c := pow_le_pow_left₀ p.le b 2
  have f := mul_nonneg (mul_nonneg e0 q) (sq_nonneg (d - 3/2))
  have k : (d * (1 - 2 * e) + 3 * e) ^ 2 =
      (1 - 2 * e) * d ^ 2 + 9/2 * e - 2 * (e * (1 - 2 * e) * (d - 3/2) ^ 2) := by ring
  rw [k, d3] at c
  linarith

theorem long_edge (hx : Row x) (hy : Row y) (h : 9/4 < ‖mean x - mean y‖ ^ 2) :
    ∃ i j : Fin 6, i ≠ j ∧ Same i j ∧ (1 - x i) + (1 - y j) < 1/2 ∧
      ‖mean x - mean y‖ ^ 2 ≤ 3 - 3/2 * ((1 - x i) + (1 - y j)) := by
  set W := mean x - mean y with hW
  have n0 : 3/2 < ‖W‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  obtain ⟨i, hi⟩ := Finite.exists_max fun k => ⟪W, vertex k⟫
  obtain ⟨j, hj⟩ := Finite.exists_min fun k => ⟪W, vertex k⟫
  have w : ‖W‖ ^ 2 = ∑ k, x k * ⟪W, vertex k⟫ + ∑ k, y k * -⟪W, vertex k⟫ := by
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [← inner_mean, ← inner_mean, ← sub_eq_add_neg, ← inner_sub_right, ← hW,
      real_inner_self_eq_norm_sq]
  have gn : ‖W‖ ^ 2 ≤ ⟪W, vertex i⟫ - ⟪W, vertex j⟫ := by
    have a := sum_le_of_gap hx (fun k => ⟪W, vertex k⟫) i 0 fun k _ => by simpa using hi k
    have b := sum_le_of_gap hy (fun k => -⟪W, vertex k⟫) j 0 fun k _ => by simpa using hj k
    rw [w]
    linarith
  have gd : ⟪W, vertex i⟫ - ⟪W, vertex j⟫ ≤ ‖W‖ * ‖vertex i - vertex j‖ := by
    rw [← inner_sub_right]
    exact real_inner_le_norm _ _
  have r : 3/2 < ‖vertex i - vertex j‖ := n0.trans_le
    (le_of_mul_le_mul_left (by linarith) (show 0 < ‖W‖ by linarith))
  have r2 : 9/4 < ‖vertex i - vertex j‖ ^ 2 := by nlinarith
  have ne : i ≠ j := by
    rintro rfl
    norm_num at r2
  have s : Same i j := by
    by_contra c
    rw [dist_opposite c] at r2
    norm_num at r2
  -- No other vertex is close to the two extreme ones in this direction.
  have a := sum_le_of_gap hx (fun k => ⟪W, vertex k⟫) i
    (2 * (⟪W, vertex i⟫ - ⟪W, vertex j⟫) - 3 * ‖W‖) fun k e => by
      have q := (real_inner_le_norm W _).trans
        (mul_le_mul_of_nonneg_left (norm_add_edges_le e j) (norm_nonneg W))
      simp only [inner_add_right, inner_sub_right] at q
      linarith
  have b := sum_le_of_gap hy (fun k => -⟪W, vertex k⟫) j
    (2 * (⟪W, vertex i⟫ - ⟪W, vertex j⟫) - 3 * ‖W‖) fun k e => by
      have q := (neg_le_abs _).trans ((abs_real_inner_le_norm W _).trans
        (mul_le_mul_of_nonneg_left (norm_add_edges_le e i) (norm_nonneg W)))
      simp only [inner_add_right, inner_sub_right] at q
      linarith
  obtain ⟨e1, e2⟩ := long_edge_real n0 (dist_same ne s)
    (add_nonneg (sub_nonneg.mpr (hx.le_one i)) (sub_nonneg.mpr (hy.le_one j))) gn gd (by
      rw [w]
      linarith)
  exact ⟨i, j, ne, s, e1, e2⟩

end Simplex5
