module
public import Duopyramid.DuopyramidView
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Analysis.InnerProductSpace.Convex

/-! The triangular duopyramid has no strict four-dimensional Rupert passage. -/

@[expose] public section
namespace TriangularDuopyramid
open Wiring

theorem momentBound : MomentBound := by
  intro R hr s t p hc
  by_cases h : EqualTilt R
  · exact bound_of_equal_tilt hr h hc
  obtain ⟨B,cert⟩ := view_certificate hr h
  exact Nuclear.bound hr B (orthonormal_iff_ite.mp B.orthonormal)
    prices (by norm_num [prices,Fin.sum_univ_three]) cert hc

theorem isNypert : IsNypert := isNypert_of_momentBound momentBound

open scoped RealInnerProductSpace
local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- Full dimensionality follows from the tight frame identity. A normal
to all vertex differences has constant score, hence zero score by centering. -/
theorem solid : (interior (convexHull ℝ (vertices : Set E4))).Nonempty := by
  have mem (i) : vertex i ∈ (vertices : Set E4) := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have full : vectorSpan ℝ (vertices : Set E4) = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro x hx
    have eq (i) : ⟪x,vertex i⟫ = ⟪x,vertex 0⟫ := by
      have q := (Submodule.mem_orthogonal _ x).mp hx _ (vsub_mem_vectorSpan ℝ (mem i) (mem 0))
      rw [vsub_eq_sub,real_inner_comm,inner_sub_right] at q
      exact sub_eq_zero.mp q
    have z : ⟪x,vertex 0⟫ = 0 := by
      have q := congrArg (fun v => ⟪x,v⟫) centers.1
      simp only [inner_add_right,inner_zero_right] at q
      linarith [eq 1,eq 2]
    have q := frame x
    simp [fun i => (eq i).trans z] at q
    simpa using q
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  apply top_unique
  intro x _
  have h : x -ᵥ vertex 0 ∈ (affineSpan ℝ (vertices : Set E4)).direction := by
    rw [direction_affineSpan,full]
    trivial
  simpa using AffineSubspace.vadd_mem_of_mem_direction h (subset_affineSpan ℝ _ (mem 0))

/-- All six points are genuine vertices, since they lie on the same sphere. -/
theorem extreme : (convexHull ℝ (vertices : Set E4)).extremePoints ℝ = vertices := by
  have sphere : (vertices : Set E4) ⊆ Metric.sphere 0 2 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    have sq : ‖vertex i‖ ^ 2 = 4 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [PiLp.inner_apply]
      fin_cases i <;> norm_num [vertex,Fin.sum_univ_four,Real.mul_self_sqrt]
    rw [Metric.mem_sphere,dist_zero_right]
    nlinarith [norm_nonneg (vertex i)]
  have sub := convexHull_min (sphere.trans Metric.sphere_subset_closedBall)
    (convex_closedBall (0 : E4) 2)
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  intro x hx
  have hs := sphere hx
  rw [← frontier_closedBall (0 : E4) two_ne_zero, frontier, Metric.closure_closedBall] at hs
  have e := (strictConvex_closedBall ℝ (0 : E4) 2).sdiff_interior_subset_extremePoints hs
  exact ⟨subset_convexHull ℝ _ hx,fun _ hy _ hz => e.2 (sub hy) (sub hz)⟩

theorem six_point_counterexample :
    ∃ V : Finset E4, V.card = 6 ∧ (convexHull ℝ (V : Set E4)).extremePoints ℝ = V ∧
       (interior (convexHull ℝ (V : Set E4))).Nonempty ∧
      ¬ NopertND.IsRupertND (n := 3) V :=
  ⟨vertices,card_vertices,extreme,solid,isNypert⟩

end TriangularDuopyramid
