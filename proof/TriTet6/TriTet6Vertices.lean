module

public import NopertND
public import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# The 6-simplex on a triangle and a tetrahedron

A regular triangle and a regular tetrahedron with the same edge length √3, in
perpendicular subspaces of ℝ⁶, with their centers 1/7 apart along the sixth axis.
The seven vertices span ℝ⁶, so their convex hull is a 6-simplex. This is the join
of the two, somewhat squashed: the 6-simplex would be regular if the
centers were √(7/8) apart. Two vertices of the triangle, or two of the tetrahedron,
have the squared distance 3. A vertex of the triangle and one of the
tetrahedron have the squared distance 1 + 9/8 + 1/49 = 841/392.
-/

@[expose] public section

namespace TriTet6

open scoped RealInnerProductSpace

local notation "E6" => EuclideanSpace ℝ (Fin 6)

/-- The vertices. The first three are the triangle, and the last four the tetrahedron. -/
noncomputable def vertex : Fin 7 → E6 :=
  ![!₂[1, 0, 0, 0, 0, -1/14],
    !₂[-1/2, √3/2, 0, 0, 0, -1/14],
    !₂[-1/2, -√3/2, 0, 0, 0, -1/14],
    !₂[0, 0, √6/4, √6/4, √6/4, 1/14],
    !₂[0, 0, √6/4, -√6/4, -√6/4, 1/14],
    !₂[0, 0, -√6/4, √6/4, -√6/4, 1/14],
    !₂[0, 0, -√6/4, -√6/4, √6/4, 1/14]]

open Classical in
noncomputable def vertices : Finset E6 := Finset.univ.image vertex

theorem coe_vertices : (vertices : Set E6) = Set.range vertex := by
  simp [vertices]

/-! ## Distances -/

/-- The labels `i` and `j` are both in the triangle or both in the
tetrahedron. We call these two sets of labels *groups*. -/
def Same (i j : Fin 7) : Prop := i.val < 3 ↔ j.val < 3

instance (i j : Fin 7) : Decidable (Same i j) := by unfold Same; infer_instance

theorem Same.symm {i j : Fin 7} (h : Same i j) : Same j i := Iff.symm h

theorem Same.trans {i j k : Fin 7} (h : Same i j) (g : Same j k) : Same i k := Iff.trans h g

theorem ne_of_not_same {i j : Fin 7} (h : ¬ Same i j) : i ≠ j := fun e => h (e ▸ Iff.rfl)

/-- The squared distance of two vertices, times 392. Statements about all
vertices reduce to finite tables of these numbers. -/
def len (i j : Fin 7) : ℕ := if i = j then 0 else if Same i j then 1176 else 841

theorem dist_vertex (i j : Fin 7) : ‖vertex i - vertex j‖ ^ 2 = (len i j : ℝ) / 392 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [vertex, len, Same, EuclideanSpace.norm_sq_eq, Fin.sum_univ_six] <;>
    nlinarith [h3, h6]

theorem dist_same {i j : Fin 7} (ne : i ≠ j) (s : Same i j) :
    ‖vertex i - vertex j‖ ^ 2 = 3 := by
  rw [dist_vertex, len, ite_eq_right ne, ite_eq_left s]
  norm_num

theorem dist_opposite {i j : Fin 7} (s : ¬ Same i j) :
    ‖vertex i - vertex j‖ ^ 2 = 841/392 := by
  rw [dist_vertex, len, ite_eq_right (ne_of_not_same s), ite_eq_right s]
  norm_num

theorem dist_le_three (i j : Fin 7) : ‖vertex i - vertex j‖ ^ 2 ≤ 3 := by
  rw [dist_vertex, len]
  split_ifs <;> norm_num

/-- The dot product of two edges at the vertex `u`. -/
theorem inner_edges (u v w : Fin 7) : ⟪vertex v - vertex u, vertex w - vertex u⟫ =
    ((len v u : ℝ) + len w u - len v w) / 784 := by
  have h := norm_sub_sq_real (vertex v - vertex u) (vertex w - vertex u)
  rw [sub_sub_sub_cancel_right, dist_vertex, dist_vertex, dist_vertex] at h
  linarith

/-- No angle between two edges is obtuse. -/
theorem inner_edges_nonneg (u v w : Fin 7) :
    0 ≤ ⟪vertex v - vertex u, vertex w - vertex u⟫ := by
  have tab : ∀ u v w, len v w ≤ len v u + len w u := by decide +kernel
  have h : (len v w : ℝ) ≤ len v u + len w u := by exact_mod_cast tab u v w
  rw [inner_edges]
  linarith

theorem inner_edges_ge {u v w : Fin 7} (hv : v ≠ u) (hw : w ≠ u) :
    253/392 ≤ ⟪vertex v - vertex u, vertex w - vertex u⟫ := by
  have tab : ∀ u v w, v ≠ u → w ≠ u → len v w + 506 ≤ len v u + len w u := by decide +kernel
  have h : (len v w : ℝ) + 506 ≤ len v u + len w u := by exact_mod_cast tab u v w hv hw
  rw [inner_edges]
  linarith

/-! ## The simplex is solid -/

theorem vertex_injective : Function.Injective vertex := by
  intro i j e
  by_contra ne
  have h := dist_vertex i j
  rw [e, sub_self, norm_zero, len, ite_eq_right ne] at h
  split_ifs at h <;> norm_num at h

theorem card_vertices : vertices.card = 7 := by
  classical
  rw [vertices, Finset.card_image_of_injective _ vertex_injective]
  simp

/-- The seven vertices do not lie in a hyperplane. -/
theorem affineSpan_vertices : affineSpan ℝ (vertices : Set E6) = ⊤ := by
  rw [coe_vertices, eq_top_iff]
  intro x _
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  -- The barycentric coordinates of `x`.
  let w : Fin 7 → ℝ := ![(1/2 - 7 * x 5) / 3 + 2/3 * x 0,
    (1/2 - 7 * x 5) / 3 - x 0 / 3 + x 1 / √3, (1/2 - 7 * x 5) / 3 - x 0 / 3 - x 1 / √3,
    (1/2 + 7 * x 5) / 4 + √6/6 * (x 2 + x 3 + x 4),
    (1/2 + 7 * x 5) / 4 + √6/6 * (x 2 - x 3 - x 4),
    (1/2 + 7 * x 5) / 4 + √6/6 * (-x 2 + x 3 - x 4),
    (1/2 + 7 * x 5) / 4 + √6/6 * (-x 2 - x 3 + x 4)]
  have tot : ∑ i, w i = 1 := by
    simp [w, Fin.sum_univ_seven]
    ring
  have e : x = ∑ i, w i • vertex i := by
    ext i
    fin_cases i <;> simp [w, vertex, Fin.sum_univ_seven]
    · ring
    · field_simp
      ring
    · linear_combination (-x 2 / 6) * h6
    · linear_combination (-x 3 / 6) * h6
    · linear_combination (-x 4 / 6) * h6
    · ring
  rw [e, ← Finset.univ.affineCombination_eq_linear_combination vertex w tot]
  exact affineCombination_mem_affineSpan tot vertex

end TriTet6
