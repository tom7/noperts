module

public import Simplex5.Simplex5Vertices
public import Mathlib.Analysis.Convex.Combination

/-!
# A passage in coordinates

A passage puts each vertex of the inner shadow into the interior of the outer
one, so it is a convex combination of the outer shadow vertices with positive
weights (`Coupling`). The same combination of the vertices themselves is a
point of the outer simplex above it, its *lift* `mean (K.a i)`.

If a vector and its lift have the same shadow, then the lift is at least as
long as the shadow of the vector. The shadow of a vector `x` loses exactly the
square of its height, the dot product with the last row of the rotation. So
the edges and segments of the inner simplex which are nearly horizontal are
hardly longer than their lifts (`edge_le`, `segment_le`). The rest of the
proof uses only these inequalities, and nothing else about the two rotations.
-/

@[expose] public section

namespace Simplex5

open scoped Matrix RealInnerProductSpace
open NopertND

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E5" => EuclideanSpace ℝ (Fin 5)
local notation "M5" => Matrix (Fin 5) (Fin 5) ℝ

/-! ## Shadows -/

/-- The shadow of a point under `R`. -/
noncomputable def view (R : M5) : E5 →ₗ[ℝ] E4 := (proj (n := 5)).comp R.toEuclideanLin

theorem view_apply (R : M5) (x : E5) (i : Fin 4) : view R x i = R i.castSucc ⬝ᵥ x.ofLp := rfl

/-- The shadow of a vector loses the square of its height. -/
theorem norm_view {R : M5} (h : Rᵀ * R = 1) (x : E5) :
    ‖view R x‖ ^ 2 = ‖x‖ ^ 2 - (R 4 ⬝ᵥ x.ofLp) ^ 2 := by
  have e : (R *ᵥ x.ofLp) ⬝ᵥ (R *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h, Matrix.vecMul_one]
  have f : ∑ i, (R i ⬝ᵥ x.ofLp) ^ 2 = ∑ i, x i ^ 2 := by
    simpa only [dotProduct, Matrix.mulVec, ← sq] using e
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← f,
    Fin.sum_univ_castSucc (fun i : Fin 5 => (R i ⬝ᵥ x.ofLp) ^ 2)]
  simp only [view_apply]
  exact (add_sub_cancel_right (∑ i : Fin 4, (R i.castSucc ⬝ᵥ x.ofLp) ^ 2) _).symm

/-- A vector is no longer than another one with the same shadow, up to its height. -/
theorem norm_le_of_view_eq {R S : M5} (hR : Rᵀ * R = 1) (hS : Sᵀ * S = 1) {x y : E5}
    (e : view R x = view S y) : ‖x‖ ^ 2 - (R 4 ⬝ᵥ x.ofLp) ^ 2 ≤ ‖y‖ ^ 2 := by
  rw [← norm_view hR, e, norm_view hS]
  linarith [sq_nonneg (S 4 ⬝ᵥ y.ofLp)]

/-! ## Rows of weights -/

/-- The weights of a convex combination of the six vertices. -/
structure Row (w : Fin 6 → ℝ) : Prop where
  nonneg : ∀ d, 0 ≤ w d
  tot : ∑ d, w d = 1

theorem Row.le_one {w : Fin 6 → ℝ} (h : Row w) (i : Fin 6) : w i ≤ 1 :=
  h.tot ▸ Finset.single_le_sum (fun d _ => h.nonneg d) (Finset.mem_univ i)

/-- The convex combination of the vertices. -/
noncomputable def mean (w : Fin 6 → ℝ) : E5 := ∑ d, w d • vertex d

/-! ## Couplings -/

/-- Every vertex of the inner shadow is a convex combination of the vertices of
the outer shadow, with positive weights. -/
structure Coupling (R S : M5) where
  a : Fin 6 → Fin 6 → ℝ
  pos : ∀ i j, 0 < a i j
  tot : ∀ i, ∑ j, a i j = 1
  offset : E4
  eq : ∀ i, offset + view R (vertex i) = ∑ j, a i j • view S (vertex j)

/-- An interior point of the hull of six points is a combination of them with
positive weights. -/
theorem exists_pos_weights (q : Fin 6 → E4) {y : E4}
    (hy : y ∈ interior (convexHull ℝ (Set.range q))) :
    ∃ w : Fin 6 → ℝ, (∀ a, 0 < w a) ∧ ∑ a, w a = 1 ∧ y = ∑ a, w a • q a := by
  -- A point `z` of the hull, slightly farther away from the mean `b` than `y`.
  let b : E4 := ∑ a, (1/6 : ℝ) • q a
  have near : ∀ᶠ t : ℝ in nhds 0, y + t • (y - b) ∈ convexHull ℝ (Set.range q) := by
    have c : Filter.Tendsto (fun t : ℝ => y + t • (y - b)) (nhds 0) (nhds y) :=
      (by fun_prop : Continuous fun t : ℝ => y + t • (y - b)).tendsto' 0 y (by simp)
    exact c.eventually (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.mp near
  obtain ⟨t, t0, tr⟩ := exists_between r0
  have hz := hr (y := t) (by rwa [Real.dist_eq, sub_zero, abs_of_pos t0])
  rw [convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨s, u, hu, tot, eq⟩ := hz
  rw [s.affineCombination_eq_linear_combination q u tot] at eq
  let v : Fin 6 → ℝ := fun a => if a ∈ s then u a else 0
  have v0 (a) : 0 ≤ v a := by
    simp only [v]
    split_ifs with h
    exacts [hu a h, le_rfl]
  have vtot : ∑ a, v a = 1 := by simpa [v, Finset.sum_ite_mem] using tot
  have veq : ∑ a, v a • q a = y + t • (y - b) := by
    simpa [v, ite_smul, Finset.sum_ite_mem] using eq
  have p : 0 < 1 + t := by linarith
  refine ⟨fun a => (v a + t / 6) / (1 + t), fun a => ?_, ?_, ?_⟩
  · have := v0 a
    positivity
  · rw [← Finset.sum_div, Finset.sum_add_distrib, vtot, div_eq_one_iff_eq p.ne']
    simp
    ring
  · have e (a) : ((v a + t / 6) / (1 + t)) • q a =
        (1 + t)⁻¹ • (v a • q a + t • (1/6 : ℝ) • q a) := by module
    simp only [e]
    rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.smul_sum, veq,
      show y + t • (y - b) + t • ∑ a, (1/6 : ℝ) • q a = (1 + t) • y by simp only [b]; module,
      inv_smul_smul₀ p.ne']

/-- The shadow of the simplex is the hull of the shadows of the vertices. -/
theorem shadow_eq (S : M5) :
    {x | ∃ p ∈ convexHull ℝ (vertices : Set E5), proj (n := 5) (S.toEuclideanLin p) = x} =
      convexHull ℝ (Set.range fun i => view S (vertex i)) := by
  have h := (view S).image_convexHull (Set.range vertex)
  rw [← Set.range_comp, ← coe_vertices] at h
  exact h

theorem exists_coupling (h : IsRupertND (n := 5) vertices) :
    ∃ R S : M5, Rᵀ * R = 1 ∧ Sᵀ * S = 1 ∧ Nonempty (Coupling R S) := by
  obtain ⟨R, hR, offset, S, hS, sub⟩ := h
  have orth {U : M5} (h : U ∈ Matrix.specialOrthogonalGroup (Fin 5) ℝ) : Uᵀ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp h).1
  have int (i) : offset + view R (vertex i) ∈
      interior (convexHull ℝ (Set.range fun j => view S (vertex j))) := by
    rw [← shadow_eq]
    refine sub ⟨vertex i, subset_convexHull ℝ _ ?_, rfl⟩
    rw [coe_vertices]
    exact ⟨i, rfl⟩
  choose a pos tot eq using fun i => exists_pos_weights _ (int i)
  exact ⟨R, S, orth hR, orth hS, ⟨a, pos, tot, offset, eq⟩⟩

namespace Coupling

variable {R S : M5} (K : Coupling R S)

theorem row (i : Fin 6) : Row (K.a i) := ⟨fun j => (K.pos i j).le, K.tot i⟩

/-- The lift of an inner vertex has the right shadow. -/
theorem view_lift (i : Fin 6) : view S (mean (K.a i)) = K.offset + view R (vertex i) := by
  rw [K.eq, mean]
  simp only [map_sum, map_smul]

end Coupling

/-! ## Heights -/

/-- The height of a vertex along `u`. -/
noncomputable def height (u : Fin 5 → ℝ) (i : Fin 6) : ℝ := u ⬝ᵥ (vertex i).ofLp

variable {R S : M5}

/-- An edge of the inner simplex is no longer than its lift, up to the
difference of the heights. -/
theorem edge_le (K : Coupling R S) (hR : Rᵀ * R = 1) (hS : Sᵀ * S = 1) (i j : Fin 6) :
    ‖vertex i - vertex j‖ ^ 2 - (height (R 4) i - height (R 4) j) ^ 2 ≤
      ‖mean (K.a i) - mean (K.a j)‖ ^ 2 := by
  have h := norm_le_of_view_eq hR hS (x := vertex i - vertex j)
    (y := mean (K.a i) - mean (K.a j)) (by
      simp only [map_sub, K.view_lift]
      abel)
  rwa [WithLp.ofLp_sub, dotProduct_sub] at h

/-- A horizontal segment from a vertex to a point of an edge is no longer than
its lift. -/
theorem segment_le (K : Coupling R S) (hR : Rᵀ * R = 1) (hS : Sᵀ * S = 1) (i j l : Fin 6)
    {t : ℝ} (h : height (R 4) i = (1 - t) * height (R 4) j + t * height (R 4) l) :
    ‖vertex i - (1 - t) • vertex j - t • vertex l‖ ^ 2 ≤
      ‖mean (K.a i) - (1 - t) • mean (K.a j) - t • mean (K.a l)‖ ^ 2 := by
  have flat : R 4 ⬝ᵥ (vertex i - (1 - t) • vertex j - t • vertex l).ofLp = 0 := by
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    unfold height at h
    linarith
  have h := norm_le_of_view_eq hR hS (x := vertex i - (1 - t) • vertex j - t • vertex l)
    (y := mean (K.a i) - (1 - t) • mean (K.a j) - t • mean (K.a l)) (by
      simp only [map_sub, map_smul, K.view_lift]
      module)
  rwa [flat, zero_pow two_ne_zero, sub_zero] at h

end Simplex5
