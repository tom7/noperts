module

public import NopertND
public import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# The 5-simplex on two triangles

Two equilateral triangles of circumradius 1 in perpendicular planes of ℝ⁵, with
their centers 1/7 apart along the fifth axis. The six vertices span ℝ⁵, so
their convex hull is a 5-simplex. Two vertices of the same triangle have the
squared distance 3, and two vertices of different triangles 99/49.
-/

@[expose] public section

namespace Simplex5

open scoped RealInnerProductSpace

local notation "E5" => EuclideanSpace ℝ (Fin 5)

/-- The vertices. The first three are one triangle, and the last three the other. -/
noncomputable def vertex : Fin 6 → E5 :=
  ![!₂[1, 0, 0, 0, -1/14],
    !₂[-1/2, √3/2, 0, 0, -1/14],
    !₂[-1/2, -√3/2, 0, 0, -1/14],
    !₂[0, 0, 1, 0, 1/14],
    !₂[0, 0, -1/2, √3/2, 1/14],
    !₂[0, 0, -1/2, -√3/2, 1/14]]

open Classical in
noncomputable def vertices : Finset E5 := Finset.univ.image vertex

theorem coe_vertices : (vertices : Set E5) = Set.range vertex := by
  simp [vertices]

/-! ## Distances -/

/-- The labels `i` and `j` belong to the same triangle. -/
def Same (i j : Fin 6) : Prop := i.val < 3 ↔ j.val < 3

instance (i j : Fin 6) : Decidable (Same i j) := by unfold Same; infer_instance

theorem Same.symm {i j : Fin 6} (h : Same i j) : Same j i := Iff.symm h

theorem Same.trans {i j k : Fin 6} (h : Same i j) (g : Same j k) : Same i k := Iff.trans h g

theorem ne_of_not_same {i j : Fin 6} (h : ¬ Same i j) : i ≠ j := fun e => h (e ▸ Iff.rfl)

/-- The squared distance of two vertices, times 49. Statements about all
vertices reduce to finite tables of these numbers. -/
def len (i j : Fin 6) : ℕ := if i = j then 0 else if Same i j then 147 else 99

theorem dist_vertex (i j : Fin 6) : ‖vertex i - vertex j‖ ^ 2 = (len i j : ℝ) / 49 := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [vertex, len, Same, EuclideanSpace.norm_sq_eq, Fin.sum_univ_five] <;>
    nlinarith [hs]

theorem dist_same {i j : Fin 6} (ne : i ≠ j) (s : Same i j) :
    ‖vertex i - vertex j‖ ^ 2 = 3 := by
  rw [dist_vertex, len, ite_eq_right ne, ite_eq_left s]
  norm_num

theorem dist_opposite {i j : Fin 6} (s : ¬ Same i j) :
    ‖vertex i - vertex j‖ ^ 2 = 99/49 := by
  rw [dist_vertex, len, ite_eq_right (ne_of_not_same s), ite_eq_right s]
  norm_num

theorem dist_le_three (i j : Fin 6) : ‖vertex i - vertex j‖ ^ 2 ≤ 3 := by
  rw [dist_vertex, len]
  split_ifs <;> norm_num

/-- The dot product of two edges at the vertex `u`. -/
theorem inner_edges (u v w : Fin 6) : ⟪vertex v - vertex u, vertex w - vertex u⟫ =
    ((len v u : ℝ) + len w u - len v w) / 98 := by
  have h := norm_sub_sq_real (vertex v - vertex u) (vertex w - vertex u)
  rw [sub_sub_sub_cancel_right, dist_vertex, dist_vertex, dist_vertex] at h
  linarith

/-- No angle between two edges is obtuse. -/
theorem inner_edges_nonneg (u v w : Fin 6) :
    0 ≤ ⟪vertex v - vertex u, vertex w - vertex u⟫ := by
  have tab : ∀ u v w, len v w ≤ len v u + len w u := by decide +kernel
  have h : (len v w : ℝ) ≤ len v u + len w u := by exact_mod_cast tab u v w
  rw [inner_edges]
  linarith

theorem inner_edges_ge {u v w : Fin 6} (hv : v ≠ u) (hw : w ≠ u) :
    51/98 ≤ ⟪vertex v - vertex u, vertex w - vertex u⟫ := by
  have tab : ∀ u v w, v ≠ u → w ≠ u → len v w + 51 ≤ len v u + len w u := by decide +kernel
  have h : (len v w : ℝ) + 51 ≤ len v u + len w u := by exact_mod_cast tab u v w hv hw
  rw [inner_edges]
  linarith

/-! ## The simplex is solid -/

theorem vertex_injective : Function.Injective vertex := by
  intro i j e
  by_contra ne
  have h := dist_vertex i j
  rw [e, sub_self, norm_zero, len, ite_eq_right ne] at h
  split_ifs at h <;> norm_num at h

theorem card_vertices : vertices.card = 6 := by
  classical
  rw [vertices, Finset.card_image_of_injective _ vertex_injective]
  simp

/-- The six vertices do not lie in a hyperplane. -/
theorem affineSpan_vertices : affineSpan ℝ (vertices : Set E5) = ⊤ := by
  rw [coe_vertices, eq_top_iff]
  intro x _
  -- The barycentric coordinates of `x`.
  let w : Fin 6 → ℝ := ![(1/2 - 7 * x 4) / 3 + 2/3 * x 0,
    (1/2 - 7 * x 4) / 3 - x 0 / 3 + x 1 / √3, (1/2 - 7 * x 4) / 3 - x 0 / 3 - x 1 / √3,
    (1/2 + 7 * x 4) / 3 + 2/3 * x 2,
    (1/2 + 7 * x 4) / 3 - x 2 / 3 + x 3 / √3, (1/2 + 7 * x 4) / 3 - x 2 / 3 - x 3 / √3]
  have tot : ∑ i, w i = 1 := by
    simp [w, Fin.sum_univ_six]
    ring
  have e : x = ∑ i, w i • vertex i := by
    ext i
    fin_cases i <;> simp [w, vertex, Fin.sum_univ_six] <;> field_simp <;> ring
  rw [e, ← Finset.univ.affineCombination_eq_linear_combination vertex w tot]
  exact affineCombination_mem_affineSpan tot vertex

end Simplex5
