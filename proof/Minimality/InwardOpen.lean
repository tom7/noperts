module

public import Minimality.FirstOrder

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Filter

/-! # Having an inward motion is an open condition

If the solid spanned by finitely many points has an inward motion, then the solids spanned by nearby points have one too,
at the same view and with the same motion: one step of the motion takes every point into the interior of the shadow, and this
survives a small change of the points. -/
namespace Minimality

/-- If the hull of the points `v` contains a ball, then the hull of nearby points contains the ball of half the radius
in its interior. -/
theorem mem_interior_convexHull_of_close {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Finite ι] {v w : ι → E} {z x : E} {r : ℝ} (hball : Metric.ball z r ⊆ convexHull ℝ (Set.range v))
    (hw : ∀ i, ‖w i - v i‖ < r / 2) (hx : x ∈ Metric.ball z (r / 2)) : x ∈ interior (convexHull ℝ (Set.range w)) := by
  refine mem_interior.2 ⟨Metric.ball z (r / 2), fun x hx => ?_, Metric.isOpen_ball, hx⟩
  have hr : 0 < r / 2 := Metric.pos_of_mem_ball hx
  by_contra hxw
  have hc : IsClosed (convexHull ℝ (Set.range w)) :=
    ((Set.finite_range w).isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hc hxw
  obtain ⟨y, hy⟩ : ∃ y : E, ∀ a, f a = ⟪y, a⟫ :=
    ⟨(InnerProductSpace.toDual ℝ E).symm f, fun a => (InnerProductSpace.toDual_symm_apply).symm⟩
  have hvle : ∀ a ∈ convexHull ℝ (Set.range v), ⟪y, a⟫ ≤ u + ‖y‖ * (r / 2) := by
    intro a ha
    refine convexHull_min (t := {a | ⟪y, a⟫ ≤ u + ‖y‖ * (r / 2)}) ?_
      (convex_halfSpace_le (innerₛₗ ℝ y).isLinear _) ha
    rintro _ ⟨i, rfl⟩
    have h3 := h1 _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
    have h4 : ⟪y, v i - w i⟫ ≤ ‖y‖ * ‖v i - w i‖ := real_inner_le_norm _ _
    have h5 : ‖y‖ * ‖v i - w i‖ ≤ ‖y‖ * (r / 2) :=
      mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact (hw i).le) (norm_nonneg _)
    rw [hy] at h3
    rw [inner_sub_right] at h4
    change ⟪y, v i⟫ ≤ u + ‖y‖ * (r / 2)
    linarith
  rw [hy] at h2
  have hz : z ∈ convexHull ℝ (Set.range v) := hball (Metric.mem_ball_self (by linarith))
  have hy0 : y ≠ 0 := by
    rintro rfl
    obtain ⟨_, i, -⟩ := convexHull_nonempty_iff.mp ⟨z, hz⟩
    have := h1 _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
    rw [hy] at this
    simp only [inner_zero_left] at this h2
    linarith
  have hy1 : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have h6 : x + (r / 2 / ‖y‖) • y ∈ convexHull ℝ (Set.range v) := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    have h7 : ‖(r / 2 / ‖y‖) • y‖ = r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy1.ne']
    calc ‖x + (r / 2 / ‖y‖) • y - z‖ = ‖(x - z) + (r / 2 / ‖y‖) • y‖ := by congr 1; abel
      _ ≤ ‖x - z‖ + ‖(r / 2 / ‖y‖) • y‖ := norm_add_le _ _
      _ < r := by rw [h7]; linarith
  have h8 := hvle _ h6
  have h9 : r / 2 / ‖y‖ * ‖y‖ ^ 2 = ‖y‖ * (r / 2) := by field_simp
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h9] at h8
  linarith

/-- If `p a` lies in the interior of the hull of the points `v a i`, the same is true for all parameters near `a`. -/
theorem eventually_mem_interior_convexHull {A E ι : Type*} [TopologicalSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Finite ι] {p : A → E} {v : A → ι → E} {a : A} (hp : ContinuousAt p a)
    (hv : ∀ i, ContinuousAt (fun b => v b i) a) (h : p a ∈ interior (convexHull ℝ (Set.range (v a)))) :
    ∀ᶠ b in 𝓝 a, p b ∈ interior (convexHull ℝ (Set.range (v b))) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ h
  have h1 : ∀ᶠ b in 𝓝 a, ∀ i, ‖v b i - v a i‖ < r / 2 := eventually_all.2 fun i => by
    simpa [dist_eq_norm] using Metric.continuousAt_iff'.1 (hv i) (r / 2) (half_pos hr)
  filter_upwards [h1, hp (Metric.ball_mem_nhds _ (half_pos hr))] with b hb hpb
  exact mem_interior_convexHull_of_close (hball.trans interior_subset) hb hpb

/-- The shadow of a hull is the hull of the projections. -/
theorem shadow_image_univ {ι : Type*} [Fintype ι] (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : ι → ℝ³) :
    proj_xy '' convexHull ℝ (((univ.image v).image Q.toEuclideanLin : Finset ℝ³) : Set ℝ³) =
      convexHull ℝ (Set.range fun i => proj_xy (Q.toEuclideanLin (v i))) := by
  rw [show (proj_xy : ℝ³ → ℝ²) = projL from rfl, projL.isLinear.image_convexHull]
  congr 1
  ext y
  simp

/-- **Having an inward motion is an open condition** on the points. -/
theorem HasInwardMotion.eventually {ι : Type*} [Fintype ι] {v : ι → ℝ³} (h : HasInwardMotion (univ.image v)) :
    ∀ᶠ w in 𝓝 v, HasInwardMotion (univ.image w) := by
  obtain ⟨Q, hQ, ω, τ, hF⟩ := h
  have key : ∀ i, ∀ᶠ w : ι → ℝ³ in 𝓝 v, IsInwardAt
      (proj_xy '' convexHull ℝ (((univ.image w).image Q.toEuclideanLin : Finset ℝ³) : Set ℝ³))
      (proj_xy (Q.toEuclideanLin (w i))) (screenVel ω τ (Q.toEuclideanLin (w i))) := by
    intro i
    obtain ⟨ε, hε, hin⟩ := hF _ (mem_image_of_mem _ (mem_image_of_mem v (mem_univ i)))
    rw [shadow_image_univ] at hin
    have hQc : Continuous Q.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
    have hAc : Continuous (crossMatrix ω).toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
    have hPc : Continuous proj_xy := (LinearMap.continuous_of_finiteDimensional projL :)
    have hc : ∀ j, Continuous fun w : ι → ℝ³ => proj_xy (Q.toEuclideanLin (w j)) := fun j =>
      hPc.comp (hQc.comp (continuous_apply j))
    have hs : Continuous fun w : ι → ℝ³ => screenVel ω τ (Q.toEuclideanLin (w i)) :=
      hPc.comp ((hAc.comp (hQc.comp (continuous_apply i))).add continuous_const)
    filter_upwards [eventually_mem_interior_convexHull (v := fun (w : ι → ℝ³) j => proj_xy (Q.toEuclideanLin (w j)))
      ((hc i).add (hs.const_smul ε)).continuousAt (fun j => (hc j).continuousAt) hin] with w hw
    refine ⟨ε, hε, ?_⟩
    rw [shadow_image_univ]
    exact hw
  filter_upwards [eventually_all.2 key] with w hw
  refine ⟨Q, hQ, ω, τ, fun y hy => ?_⟩
  obtain ⟨_, hz, rfl⟩ := mem_image.1 hy
  obtain ⟨i, -, rfl⟩ := mem_image.1 hz
  exact hw i

/-- `HasInwardMotion.eventually` with a radius. -/
theorem HasInwardMotion.exists_radius {ι : Type*} [Fintype ι] {v : ι → ℝ³} (h : HasInwardMotion (univ.image v)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ι → ℝ³, (∀ i, ‖w i - v i‖ < ε) → HasInwardMotion (univ.image w) := by
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 h.eventually
  exact ⟨ε, hε, fun w hw => H ((dist_pi_lt_iff hε).2 fun i => by simpa [dist_eq_norm] using hw i)⟩

end Minimality
