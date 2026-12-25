module

public import TriTet6.TriTet6Rows
public import TriTet6.TriTet6Long

/-!
# The score inequality

An upper bound for a weighted sum of squared distances between the means
`X, Y, Z` of matched rows and the mean `D` of any row (`score`). With
`v = 1/ρ - 1` the sum is `v ‖X - Y‖² - 2 ⟪X - D, Y - D⟫ + l ‖Z - D‖²`. First let `D`
be a vertex. No angle between edges is obtuse, so the dot product is
nonnegative, and if `D` is in the group of `K`, the labels `I` and `J` alone give
enough. The step to the mean of any row uses that the sum is convex in `D` for
`l ≥ 2`.
-/

@[expose] public section

namespace TriTet6

open scoped RealInnerProductSpace

local notation "E6" => EuclideanSpace ℝ (Fin 6)

variable {x y z p : Fin 7 → ℝ} {I J K : Fin 7}

/-- The majority labels `I, J, K` of the rows `x, y, z` of `A, C, Q`. -/
structure Matched (x y z : Fin 7 → ℝ) (I J K : Fin 7) : Prop where
  same : Same I J
  opp : ¬ Same I K
  zK : 1/2 < z K
  long : ‖mean x - mean y‖ ^ 2 ≤ 3 - 3/2 * ((1 - x I) + (1 - y J))

/-! ## The dot product -/

theorem inner_means (hx : Row x) (hy : Row y) (c : E6) : ⟪mean x - c, mean y - c⟫ =
    ∑ i, ∑ j, x i * (y j * ⟪vertex i - c, vertex j - c⟫) := by
  rw [mean_sub hx, mean_sub hy, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem inner_means_term_nonneg (hx : Row x) (hy : Row y) (d i j : Fin 7) :
    0 ≤ x i * (y j * ⟪vertex i - vertex d, vertex j - vertex d⟫) :=
  mul_nonneg (hx.nonneg i) (mul_nonneg (hy.nonneg j) (inner_edges_nonneg d i j))

theorem inner_means_nonneg (hx : Row x) (hy : Row y) (d : Fin 7) :
    0 ≤ ⟪mean x - vertex d, mean y - vertex d⟫ := by
  rw [inner_means hx hy]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    inner_means_term_nonneg hx hy d i j

/-- Only the labels `I` and `J` are retained. -/
theorem inner_means_ge (hx : Row x) (hy : Row y) {d : Fin 7} (hI : I ≠ d) (hJ : J ≠ d) :
    x I * y J * (253/392) ≤ ⟪mean x - vertex d, mean y - vertex d⟫ := by
  rw [inner_means hx hy]
  calc
    _ ≤ x I * (y J * ⟪vertex I - vertex d, vertex J - vertex d⟫) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (inner_edges_ge hI hJ)
        (mul_nonneg (hx.nonneg I) (hy.nonneg J))
    _ ≤ ∑ j, x I * (y j * ⟪vertex I - vertex d, vertex j - vertex d⟫) :=
      Finset.single_le_sum (fun j _ => inner_means_term_nonneg hx hy d I j) (Finset.mem_univ J)
    _ ≤ _ := Finset.single_le_sum
      (f := fun i => ∑ j, x i * (y j * ⟪vertex i - vertex d, vertex j - vertex d⟫))
      (fun i _ => Finset.sum_nonneg fun j _ => inner_means_term_nonneg hx hy d i j)
      (Finset.mem_univ I)

/-! ## The inequality -/

/-- The weighted sum for a point `D`, with `v = 1/ρ - 1`. -/
noncomputable def scoreForm (x y z : Fin 7 → ℝ) (v l : ℝ) (D : E6) : ℝ :=
  v * ‖mean x - mean y‖ ^ 2 - 2 * ⟪mean x - D, mean y - D⟫ + l * ‖mean z - D‖ ^ 2

theorem scoreForm_eq (x y z : Fin 7 → ℝ) (r l : ℝ) (D : E6) :
    r * ‖mean x - mean y‖ ^ 2 - ‖mean x - D‖ ^ 2 - ‖mean y - D‖ ^ 2 + l * ‖mean z - D‖ ^ 2 =
      scoreForm x y z (r - 1) l D := by
  have h := norm_sub_sq_real (mean x - D) (mean y - D)
  rw [sub_sub_sub_cancel_right] at h
  rw [scoreForm]
  linarith

/-- The inequality for a vertex. -/
theorem score_vertex (hx : Row x) (hy : Row y) (hz : Row z) (m : Matched x y z I J K) {v l : ℝ}
    (hv : 1 ≤ v) (hl : 2 ≤ l) (d : Fin 7) :
    scoreForm x y z v l (vertex d) ≤ 3 * v + 3 - 2 * (841/392) + 3 * l := by
  have x1 := hx.le_one I
  have y1 := hy.le_one J
  have long := mul_le_mul_of_nonneg_left m.long (by linarith : 0 ≤ v)
  have miss : 0 ≤ (v - 1) * ((1 - x I) + (1 - y J)) := mul_nonneg (by linarith) (by linarith)
  rw [scoreForm]
  by_cases h : Same K d
  · have hI : I ≠ d := by
      rintro rfl
      exact m.opp h.symm
    have hJ : J ≠ d := by
      rintro rfl
      exact m.opp (m.same.trans h.symm)
    have dot := inner_means_ge hx hy hI hJ
    have dist : ‖mean z - vertex d‖ ^ 2 ≤ 3 := by
      refine (jensen hz vertex (vertex d) fun i => dist_le_three i d).trans_eq ?_
      rw [← Finset.sum_mul, hz.tot, one_mul]
    have far := mul_le_mul_of_nonneg_left dist (by linarith : 0 ≤ l)
    have both : 0 ≤ (1 - x I) * (1 - y J) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have dot := inner_means_nonneg hx hy d
    have far := mul_le_mul_of_nonneg_left (dist_mean_vertex hz h m.zK) (by linarith : 0 ≤ l)
    nlinarith

/-- The form is convex in `D`. The quadratic part is `(l - 2) ‖D‖²`. -/
theorem scoreForm_convex (hp : Row p) {v l : ℝ} (hl : 2 ≤ l) :
    scoreForm x y z v l (mean p) ≤ ∑ d, p d * scoreForm x y z v l (vertex d) := by
  let a : E6 := (2 : ℝ) • (mean x + mean y) - (2 * l) • mean z
  let c : ℝ := v * ‖mean x - mean y‖ ^ 2 - 2 * ⟪mean x, mean y⟫ + l * ‖mean z‖ ^ 2
  have e (D : E6) : scoreForm x y z v l D = c + ⟪a, D⟫ + (l - 2) * ‖D‖ ^ 2 := by
    simp only [scoreForm, a, c, norm_sub_sq_real (mean z) D, inner_sub_left, inner_sub_right,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm D (mean y)]
    ring
  have q : ‖mean p‖ ^ 2 ≤ ∑ d, p d * ‖vertex d‖ ^ 2 := by
    simpa only [mean, sub_zero] using
      jensen hp vertex 0 (c := fun d => ‖vertex d‖ ^ 2) fun d => by rw [sub_zero]
  have s : ∑ d, p d * scoreForm x y z v l (vertex d) =
      c + ⟪a, mean p⟫ + (l - 2) * ∑ d, p d * ‖vertex d‖ ^ 2 := by
    have t (d : Fin 7) : p d * (c + ⟪a, vertex d⟫ + (l - 2) * ‖vertex d‖ ^ 2) =
        p d * c + p d * ⟪a, vertex d⟫ + (l - 2) * (p d * ‖vertex d‖ ^ 2) := by ring
    simp only [e, t, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp.tot, one_mul,
      inner_mean]
  rw [s, e]
  linarith [mul_le_mul_of_nonneg_left q (by linarith : 0 ≤ l - 2)]

/-- The inequality for the mean of any row. -/
theorem score (hx : Row x) (hy : Row y) (hz : Row z) (hp : Row p) (m : Matched x y z I J K)
    {ρ l : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1/2) (hl : 2 ≤ l) :
    1/ρ * ‖mean x - mean y‖ ^ 2 - ‖mean x - mean p‖ ^ 2 - ‖mean y - mean p‖ ^ 2 +
      l * ‖mean z - mean p‖ ^ 2 ≤ 3 * (1/ρ) - 2 * (841/392) + 3 * l := by
  have r : 1 ≤ 1/ρ - 1 := by
    have : 2 ≤ 1/ρ := by
      rw [le_div_iff₀ h0]
      linarith
    linarith
  rw [scoreForm_eq]
  calc
    _ ≤ ∑ d, p d * scoreForm x y z (1/ρ - 1) l (vertex d) := scoreForm_convex hp hl
    _ ≤ ∑ d, p d * (3 * (1/ρ - 1) + 3 - 2 * (841/392) + 3 * l) := Finset.sum_le_sum fun d _ =>
      mul_le_mul_of_nonneg_left (score_vertex hx hy hz m r hl d) (hp.nonneg d)
    _ = _ := by
      rw [← Finset.sum_mul, hp.tot]
      ring

end TriTet6
