module

public import Minimality.SilS0XC

/-!
# A segment from a vertex of degree 3 passes through the triangle of its neighbors

Let `v` be a vertex of a solid with only three neighbors, and let `w` be another vertex that is on none of the three faces at `v`. Then the segment
from `v` to `w` passes through the interior of the triangle of the three neighbors.

Why: The three faces at `v` bound a cone, and its edges go through the three neighbors. The vertex `w` is strictly inside the cone. So the ray from
`v` to `w` passes through the triangle. It gets there before it comes to `w`: Otherwise `w` would be in the tetrahedron with the corners `v` and
its neighbors, and not a vertex of the solid.

**When to use it.** The point where they meet is a mean of `v` and `w`, and also a mean of the three neighbors. So in each direction, `v` and `w`
are not both higher than all three neighbors, and not both lower. This is true at every view and for all lengths and angles, and it excludes some
of the ways in which an outline can have two peaks. For an example, see `EdgeViewsOfType24.lean`.

* `exists_crossing` is the statement about a cone with three faces.
* `exists_crossing_of_faces` is for a solid that is given by its list of faces. All hypotheses about the list can be proved by `decide`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityLibrary.VertexOfDegreeThree

/-- **Coordinates from three planes.** The plane `ℓ i = 0` contains the vectors `e j` with `j ≠ i`, but not `e i`. Then the coordinate of a
vector `p` along `e i` is `ℓ i p / ℓ i (e i)`. -/
theorem eq_sum_of_planes {ℓ : Fin 3 → ℝ³ →ₗ[ℝ] ℝ} {e : Fin 3 → ℝ³} (hd : ∀ i, ℓ i (e i) ≠ 0) (h0 : ∀ i j, j ≠ i → ℓ i (e j) = 0) (p : ℝ³) :
    p = ∑ i, (ℓ i p / ℓ i (e i)) • e i := by
  have coord : ∀ (g : Fin 3 → ℝ) i, ℓ i (∑ j, g j • e j) = g i * ℓ i (e i) := by
    intro g i
    rw [map_sum, sum_eq_single i (fun j _ hj => by rw [map_smul, h0 i j hj, smul_zero]) (fun h => absurd (mem_univ i) h), map_smul, smul_eq_mul]
  have li : LinearIndependent ℝ e := Fintype.linearIndependent_iff.2 fun g hg i =>
    (mul_eq_zero.1 ((coord g i).symm.trans (by rw [hg, map_zero]))).resolve_right (hd i)
  have hp : p ∈ Submodule.span ℝ (Set.range e) := by
    rw [li.span_eq_top_of_card_eq_finrank (by simp)]
    trivial
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hp
  exact sum_congr rfl fun i _ => by rw [coord g i, mul_div_cancel_right₀ _ (hd i)]

/-- **A segment through the triangle at a tip.** The three planes `ℓ i = ℓ i v` go through `v`. The points `y i` are on the three edges of
the cone at `v`, and `w` is strictly inside the cone, but not in the tetrahedron `v`, `y 0`, `y 1`, `y 2`. Then the segment `vw` passes
through the interior of the triangle of the `y i`. -/
theorem exists_crossing {ℓ : Fin 3 → ℝ³ →ₗ[ℝ] ℝ} {v w : ℝ³} {y : Fin 3 → ℝ³} (hd : ∀ i, ℓ i (y i - v) < 0) (h0 : ∀ i j, j ≠ i → ℓ i (y j - v) = 0)
    (hin : ∀ i, ℓ i (w - v) < 0) (hw : w ∉ convexHull ℝ (insert v (Set.range y))) :
    ∃ a : Fin 3 → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i = 1 ∧ ∑ i, a i • y i ∈ openSegment ℝ v w := by
  -- the coordinates of `w` along the three edges
  obtain ⟨c, hc, hwc⟩ : ∃ c : Fin 3 → ℝ, (∀ i, 0 < c i) ∧ w - v = ∑ i, c i • (y i - v) :=
    ⟨_, fun i => div_pos_of_neg_of_neg (hin i) (hd i), eq_sum_of_planes (fun i => (hd i).ne) h0 (w - v)⟩
  have hS : ∑ i, c i • y i = w - v + (∑ i, c i) • v := by
    rw [hwc, sum_smul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [smul_sub, sub_add_cancel]
  -- the point `w` is beyond the triangle, or else it would be in the tetrahedron
  have h1 : 1 < ∑ i, c i := by
    by_contra! hle
    refine hw ?_
    have hy : ∀ i, y i ∈ convexHull ℝ (insert v (Set.range y)) := fun i => subset_convexHull ℝ _ (Or.inr ⟨i, rfl⟩)
    have hv : v ∈ convexHull ℝ (insert v (Set.range y)) := subset_convexHull ℝ _ (Or.inl rfl)
    have hmem := (convex_convexHull ℝ (insert v (Set.range y))).sum_mem (t := univ) (w := fun o : Option (Fin 3) => o.elim (1 - ∑ i, c i) c)
      (z := fun o => o.elim v y) (by rintro (_ | i) -; exacts [sub_nonneg.2 hle, (hc i).le]) (by simp [Fintype.sum_option])
      (by rintro (_ | i) -; exacts [hv, hy i])
    rw [Fintype.sum_option] at hmem
    simp only [Option.elim_none, Option.elim_some] at hmem
    rw [hS] at hmem
    convert hmem using 1
    module
  have hs : 0 < ∑ i, c i := by linarith only [h1]
  refine ⟨fun i => (∑ i, c i)⁻¹ * c i, fun i => mul_pos (inv_pos.2 hs) (hc i), by rw [← mul_sum, inv_mul_cancel₀ hs.ne'],
    1 - (∑ i, c i)⁻¹, (∑ i, c i)⁻¹, sub_pos.2 (inv_lt_one_of_one_lt₀ h1), inv_pos.2 hs, sub_add_cancel _ _, ?_⟩
  simp only [mul_smul]
  rw [← smul_sum, hS, smul_add, smul_smul, inv_mul_cancel₀ hs.ne']
  module

/-- **The same from a list of faces.** The faces `t 0`, `t 1`, `t 2` contain the vertex `v`, but not `w`, and each `y i` is on the two faces
`t j` with `j ≠ i`. The vertex `w` is the only one that is on all faces in the set `R`. For a given type, all of this can be decided. -/
theorem exists_crossing_of_faces {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : Minimality.H21.S0xFac m S x) {v w : Fin n} {y : Fin 3 → Fin n}
    {t : Fin 3 → Fin m} (R : Finset (Fin m)) (h : ∀ i, v ∈ S (t i) ∧ w ∉ S (t i) ∧ y i ∉ S (t i) ∧ ∀ j, j ≠ i → y j ∈ S (t i))
    (hw : ∀ r ∈ R, w ∈ S r) (hR : ∀ j, j ≠ w → ∃ r ∈ R, j ∉ S r) :
    ∃ a : Fin 3 → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i = 1 ∧ ∑ i, a i • x (y i) ∈ openSegment ℝ (x v) (x w) := by
  have value : ∀ i k, innerₗ ℝ³ (F.N (t i)) (x k - x v) = F.f (t i) (x k) := fun i k => by
    rw [innerₗ_apply_apply, F.inner_sub, F.zero _ v (h i).1, sub_zero]
  refine exists_crossing (ℓ := fun i => innerₗ ℝ³ (F.N (t i))) (fun i => (value i _).trans_lt (F.neg _ _ (h i).2.2.1))
    (fun i j hj => (value i _).trans (F.zero _ _ ((h i).2.2.2 j hj))) (fun i => (value i _).trans_lt (F.neg _ _ (h i).2.1)) fun hmem => ?_
  -- the sum of the normals of the faces in `R` is an outer normal at `w` alone
  have low : ∀ j, j ≠ w → ⟪∑ r ∈ R, F.N r, x j⟫ < ⟪∑ r ∈ R, F.N r, x w⟫ := by
    intro j hj
    rw [← sub_neg, ← inner_sub_right, sum_inner, sum_congr rfl fun r hr => (F.inner_sub r j w).trans (by rw [F.zero r w (hw r hr), sub_zero])]
    obtain ⟨r, hr, hjr⟩ := hR j hj
    exact sum_neg' (fun r _ => F.le r j) ⟨r, hr, F.neg r j hjr⟩
  have hsub : insert (x v) (Set.range fun i => x (y i)) ⊆ {p | ⟪∑ r ∈ R, F.N r, p⟫ < ⟪∑ r ∈ R, F.N r, x w⟫} := by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact low v fun e => (h 0).2.1 (e ▸ (h 0).1)
    · exact low (y i) fun e => (h (i + 1)).2.1 (e ▸ (h (i + 1)).2.2.2 i ((by decide : ∀ i : Fin 3, i ≠ i + 1) i))
  have hlt : ⟪∑ r ∈ R, F.N r, x w⟫ < ⟪∑ r ∈ R, F.N r, x w⟫ := convexHull_min hsub (convex_halfSpace_lt (innerₗ ℝ³ (∑ r ∈ R, F.N r)).isLinear _) hmem
  exact lt_irrefl _ hlt

end MinimalityLibrary.VertexOfDegreeThree
