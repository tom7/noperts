module

public import SimplexN.SimplexNGeometry

/-!
# Distances between means

This follows `Simplex5Rows`. The *majority label* of a row is the one with weight
above 1/2, if there is one, and its *miss* is the rest of the weight. A row with miss at
most `e` at the label `i` has a mean of the form `(1 - e) V_i + e X'`, where `X'` is
the mean of another row. The bounds then follow from Jensen's inequality for
squared distances and the table of distances.
-/

@[expose] public section

namespace SimplexN

open scoped RealInnerProductSpace

local notation "E" n => EuclideanSpace ℝ (Fin n)

variable {N : ℕ} {x y : Label N → ℝ}

/-- Jensen's inequality for the squared distance to `z`. -/
theorem jensen (hx : Row x) (P : Label N → E (N + 5)) (z : E (N + 5)) {c : Label N → ℝ}
    (h : ∀ j, ‖P j - z‖ ^ 2 ≤ c j) : ‖∑ j, x j • P j - z‖ ^ 2 ≤ ∑ j, x j * c j := by
  set X := ∑ j, x j • P j with hX
  have zero : ∑ j, x j * ⟪X - z, P j - X⟫ = 0 := by
    simp only [← real_inner_smul_right]
    rw [← inner_sum]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hx.tot, one_smul, ← hX,
      sub_self, inner_zero_right]
  have le (j) : x j * (‖X - z‖ ^ 2 + 2 * ⟪X - z, P j - X⟫) ≤ x j * c j := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (h j)) (hx.nonneg j)
    have e := norm_add_sq_real (X - z) (P j - X)
    rw [show X - z + (P j - X) = P j - z by abel] at e
    linarith [sq_nonneg ‖P j - X‖]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ => le j)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hx.tot, one_mul,
    mul_left_comm _ (2 : ℝ), ← Finset.mul_sum, zero, mul_zero, add_zero]

/-! ## Any two rows -/

/-- Common labels of the two rows are the reason for the last term. -/
theorem dist_mean_le (hx : Row x) (hy : Row y) :
    ‖mean x - mean y‖ ^ 2 ≤ 3 - 3 * ∑ k, y k * x k := by
  have one (k) : ‖vertex k - mean x‖ ^ 2 ≤ 3 * (1 - x k) := by
    rw [norm_sub_rev]
    refine (jensen hx vertex (vertex k) (c := fun j => 3 - if j = k then 3 else 0)
      fun j => ?_).trans_eq ?_
    · split_ifs with e
      · simp [e]
      · linarith [dist_le_three j k]
    · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx.tot, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
  rw [norm_sub_rev]
  refine (jensen hy vertex (mean x) one).trans_eq ?_
  have e (k) : y k * (3 * (1 - x k)) = y k * 3 - 3 * (y k * x k) := by ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hy.tot, one_mul]

theorem dist_mean_le_three (hx : Row x) (hy : Row y) : ‖mean x - mean y‖ ^ 2 ≤ 3 := by
  have s : 0 ≤ ∑ k, y k * x k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hy.nonneg k) (hx.nonneg k)
  linarith [dist_mean_le hx hy]

/-- The diameter is not attained by a positive row. -/
theorem dist_mean_lt_three (hx : Row x) (hy : Row y) (pos : ∀ d, 0 < x d) :
    ‖mean x - mean y‖ ^ 2 < 3 := by
  obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, 0 < y k :=
    Finset.exists_lt_of_sum_lt (by rw [hy.tot, Finset.sum_const_zero]; exact zero_lt_one)
  have s : 0 < ∑ k, y k * x k :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hy.nonneg j) (pos j).le)
      ⟨k, Finset.mem_univ k, mul_pos hk (pos k)⟩
  linarith [dist_mean_le hx hy]

/-! ## Rows with the same majority label -/

/-- The mean is a combination of the matched vertex with the mean of another
row, whose weight at `i` is `1 - (1 - x i) / e`. -/
theorem split_row (hx : Row x) {i : Label N} {e : ℝ} (e0 : 0 < e) (h : 1 - x i ≤ e) :
    ∃ x' : Label N → ℝ, Row x' ∧ x' i = 1 - (1 - x i) / e ∧
      mean x = (1 - e) • vertex i + e • mean x' := by
  refine ⟨fun j => x j / e + if j = i then 1 - 1 / e else 0, ⟨fun j => ?_, ?_⟩, ?_, ?_⟩
  · split_ifs with c
    · subst c
      have := (div_le_one e0).mpr h
      rw [sub_div] at this
      linarith
    · rw [add_zero]
      exact div_nonneg (hx.nonneg j) e0.le
  · simp only [Finset.sum_add_distrib, ← Finset.sum_div, hx.tot, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  · simp only [ite_true]
    ring
  · have c (j) : e * (x j / e) = x j := by field_simp
    have d : e * (1 - 1 / e) = e - 1 := by field_simp
    simp only [mean, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, smul_add, Finset.smul_sum, smul_smul, c, d]
    module

theorem dist_mean_same (hx : Row x) (hy : Row y) {i : Label N} {e : ℝ} (e0 : 0 < e)
    (xi : 1 - x i ≤ e) (yi : 1 - y i ≤ e) : ‖mean x - mean y‖ ^ 2 ≤ 3 * e ^ 2 := by
  obtain ⟨x', hx', -, ex⟩ := split_row hx e0 xi
  obtain ⟨y', hy', -, ey⟩ := split_row hy e0 yi
  rw [ex, ey, show (1 - e) • vertex i + e • mean x' - ((1 - e) • vertex i + e • mean y') =
    e • (mean x' - mean y') by module, norm_smul, mul_pow, Real.norm_of_nonneg e0.le]
  linarith [mul_le_mul_of_nonneg_left (dist_mean_le_three hx' hy') (sq_nonneg e)]

/-! ## Rows with majority labels in different triangles -/

/-- Squared distance of two midpoints. -/
theorem dist_midpoints (a b c d : E (N + 5)) :
    ‖((1/2 : ℝ) • a + (1/2 : ℝ) • b) - ((1/2 : ℝ) • c + (1/2 : ℝ) • d)‖ ^ 2 =
      (‖a - c‖ ^ 2 + ‖a - d‖ ^ 2 + ‖b - c‖ ^ 2 + ‖b - d‖ ^ 2 - ‖a - b‖ ^ 2 - ‖c - d‖ ^ 2) / 4 := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm a b, real_inner_comm a c, real_inner_comm a d, real_inner_comm b c,
    real_inner_comm b d, real_inner_comm c d]
  ring

/-- Midpoints of edges at the vertices `i` and `k` of different triangles. The
squared distance 99/49 is attained only at the vertex `i` itself. -/
theorem dist_midpoints_le {i k : Label N} (opp : ¬ ClassEq i k) (j l : Label N) :
    ‖((1/2 : ℝ) • vertex i + (1/2 : ℝ) • vertex j) -
      ((1/2 : ℝ) • vertex k + (1/2 : ℝ) • vertex l)‖ ^ 2 ≤
        99/49 - if j = i then 0 else 3/196 := by
  have h : len i k + len i l + len j k + len j l +
      (if j = i then 0 else 3) ≤ 396 + len i j + len k l := by
    have := len_opposite opp
    have := len_le i l
    have := len_le j k
    have := len_le j l
    by_cases ji : j = i
    · subst ji
      by_cases kl : k = l
      · subst kl
        simp only [ite_true]
        omega
      · have := le_len kl
        simp only [ite_true]
        omega
    · have := le_len (Ne.symm ji)
      rw [ite_eq_right ji]
      by_cases kl : k = l
      · subst kl
        omega
      have := le_len kl
      by_cases jk : j = k
      · subst jk
        have := len_self j
        omega
      by_cases il : i = l
      · subst il
        have := len_self i
        have := len_comm i j
        have := len_comm i k
        omega
      omega
  rw [dist_midpoints]
  simp only [dist_vertex]
  split_ifs at h ⊢ <;> rify at h <;> linarith

/-- The mean as a combination of midpoints of edges at the majority vertex. -/
theorem mean_midpoints (hx : Row x) {i : Label N} (h : 1/2 < x i) :
    ∃ x' : Label N → ℝ, Row x' ∧ x' i = 2 * x i - 1 ∧
      mean x = ∑ j, x' j • ((1/2 : ℝ) • vertex i + (1/2 : ℝ) • vertex j) := by
  obtain ⟨x', hx', a, b⟩ :=
    split_row hx (by norm_num : (0 : ℝ) < 1/2) (by linarith : 1 - x i ≤ 1/2)
  refine ⟨x', hx', by rw [a]; ring, ?_⟩
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hx'.tot, smul_comm _ (1/2 : ℝ),
    ← Finset.smul_sum]
  rw [b, mean]
  module

/-- Both weights can be one. A miss of the first row makes the bound strict. -/
theorem dist_mean_opposite_le (hx : Row x) (hy : Row y) {i k : Label N} (opp : ¬ ClassEq i k)
    (xi : 1/2 < x i) (yk : 1/2 < y k) :
    ‖mean x - mean y‖ ^ 2 ≤ 99/49 - 3/98 * (1 - x i) := by
  obtain ⟨x', hx', ei, ex⟩ := mean_midpoints hx xi
  obtain ⟨y', hy', -, ey⟩ := mean_midpoints hy yk
  have one (j) : ‖(1/2 : ℝ) • vertex i + (1/2 : ℝ) • vertex j - mean y‖ ^ 2 ≤
      99/49 - if j = i then 0 else 3/196 := by
    have h := jensen hy' (fun l => (1/2 : ℝ) • vertex k + (1/2 : ℝ) • vertex l)
      ((1/2 : ℝ) • vertex i + (1/2 : ℝ) • vertex j)
      (c := fun _ => 99/49 - if j = i then 0 else 3/196) fun l => by
        rw [norm_sub_rev]
        exact dist_midpoints_le opp j l
    rwa [← ey, ← Finset.sum_mul, hy'.tot, one_mul, norm_sub_rev] at h
  rw [ex]
  refine (jensen hx' _ _ one).trans_eq ?_
  have e (j) : x' j * (99/49 - if j = i then 0 else 3/196) =
      x' j * (99/49 - 3/196) + if j = i then x' j * (3/196) else 0 := by
    split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, hx'.tot, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ei]
  ring

theorem dist_mean_opposite (hx : Row x) (hy : Row y) (pos : ∀ d, 0 < x d) {i k : Label N}
    (opp : ¬ ClassEq i k) (xi : 1/2 < x i) (yk : 1/2 < y k) :
    ‖mean x - mean y‖ ^ 2 < 99/49 := by
  obtain ⟨j, ne⟩ := exists_ne i
  have h := Finset.add_le_sum (s := Finset.univ) (fun l _ => (pos l).le) (Finset.mem_univ i)
    (Finset.mem_univ j) ne.symm
  rw [hx.tot] at h
  linarith [dist_mean_opposite_le hx hy opp xi yk, pos j]

/-- The second row can be a single vertex. -/
theorem dist_mean_vertex (hx : Row x) {i d : Label N} (opp : ¬ ClassEq i d) (xi : 1/2 < x i) :
    ‖mean x - vertex d‖ ^ 2 ≤ 99/49 := by
  have hd : Row (fun j => if j = d then 1 else 0) :=
    ⟨fun j => by split_ifs <;> norm_num, by simp⟩
  have e : mean (fun j => if j = d then 1 else 0) = vertex d := by simp [mean]
  have h := dist_mean_opposite_le hx hd opp xi (by norm_num)
  rw [e] at h
  linarith [hx.le_one i]

end SimplexN
