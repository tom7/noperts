module

public import BalancedSupport.Rupert
public import BalancedSupport.ViewAntipode

@[expose] public section

/-!
# Shadows that fit, with contact

A Rupert pose asks that the inner shadow lies in the *interior* of the outer shadow. Here the two outlines may
touch, and the inner shadow may even stick out by a distance `η`:
`FitsWithin η p S` says that the inner shadow lies in the closed `η`-neighborhood of the outer shadow. For `η = 0` this
is the inclusion in the closed outer shadow, so every Rupert pose has it (`FitsWithin.of_rupert`).

The allowance `η` is what makes such statements stable: If every point of a solid moves by at most `δ`, then a fit of
the new solid is a fit within `2 δ` of the old one, in the same pose.

- `not_fitsWithin_of_balanced_support`: a strict balanced-support inequality excludes the fit.
- `FitsWithin` depends only on the two shadows, and does not change if both are moved by the same isometry of the
  plane.
-/

namespace Noperts

open scoped RealInnerProductSpace

/-- The inner shadow lies in the closed `η`-neighborhood of the outer shadow. -/
def FitsWithin (η : ℝ) (p : MatrixPose) (S : Set ℝ³) : Prop :=
  innerShadow p S ⊆ Metric.cthickening η (outerShadow p S)

/-- A Rupert pose is a fit. -/
theorem FitsWithin.of_rupert {η : ℝ} {p : MatrixPose} {S : Set ℝ³} (h : RupertPose p S) :
    FitsWithin η p S :=
  subset_closure.trans (h.trans (interior_subset.trans (Metric.self_subset_cthickening _)))

theorem FitsWithin.mono {η η' : ℝ} (hη : η ≤ η') {p : MatrixPose} {S : Set ℝ³} (h : FitsWithin η p S) :
    FitsWithin η' p S :=
  h.trans (Metric.cthickening_mono hη _)

/-- Two poses with the same shadows fit equally well. -/
theorem fitsWithin_congr {η : ℝ} {p q : MatrixPose} {S : Set ℝ³} (hi : innerShadow q S = innerShadow p S)
    (ho : outerShadow q S = outerShadow p S) : FitsWithin η q S ↔ FitsWithin η p S := by
  unfold FitsWithin
  rw [hi, ho]

/-- An isometry of the plane applied to both shadows changes nothing. -/
theorem fitsWithin_of_isometry {η : ℝ} {p q : MatrixPose} {S : Set ℝ³} {f : ℝ² → ℝ²} (hf : Isometry f)
    (hi : innerShadow q S = f '' innerShadow p S) (ho : outerShadow q S = f '' outerShadow p S) :
    FitsWithin η q S ↔ FitsWithin η p S := by
  unfold FitsWithin
  rw [hi, ho, Set.image_subset_iff]
  refine forall₂_congr fun x _ => ?_
  simp only [Set.mem_preimage, Metric.mem_cthickening_iff, Metric.infEDist_image hf]

theorem isometry_flip_y : Isometry flip_y := by
  refine AddMonoidHomClass.isometry_of_norm flip_y fun x => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp [flip_y, flip_y_mat, Matrix.vecHead, Matrix.vecTail]

theorem isometry_rotR (δ : ℝ) : Isometry (rotR δ) := by
  refine AddMonoidHomClass.isometry_of_norm (rotR δ) fun x => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp [rotR, Matrix.vecHead, Matrix.vecTail]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq δ

theorem fitsWithin_viewAntipode_iff {η : ℝ} (p : MatrixPose) (S : Set ℝ³) :
    FitsWithin η p.viewAntipode S ↔ FitsWithin η p S :=
  fitsWithin_of_isometry isometry_flip_y (p.innerShadow_viewAntipode S) (p.outerShadow_viewAntipode S)

theorem fitsWithin_rotateBy_iff {η : ℝ} (p : MatrixPose) (δ : ℝ) (S : Set ℝ³) :
    FitsWithin η (p.rotateBy δ) S ↔ FitsWithin η p S :=
  fitsWithin_of_isometry (isometry_rotR δ) (p.innerShadow_rotateBy δ S) (p.outerShadow_rotateBy δ S)

namespace BalancedSupport

/-- A half-plane that contains `V` contains the closed `η`-neighborhood of the hull of `V` up to `η ‖u‖`. -/
theorem inner_le_of_mem_cthickening_convexHull {V : Set ℝ²} {u x : ℝ²} {c η : ℝ} (hη : 0 ≤ η)
    (hV : ∀ y ∈ V, ⟪u, y⟫ ≤ c) (hx : x ∈ Metric.cthickening η (convexHull ℝ V)) :
    ⟪u, x⟫ ≤ c + η * ‖u‖ := by
  have hhull : ∀ y ∈ convexHull ℝ V, ⟪u, y⟫ ≤ c := fun y hy =>
    convexHull_min (t := {y | ⟪u, y⟫ ≤ c}) hV
      (convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear c) hy
  have key : ∀ ε : ℝ, 0 < ε → ⟪u, x⟫ ≤ c + (η + ε) * ‖u‖ := by
    intro ε hε
    obtain ⟨y, hy, hd⟩ := Metric.mem_thickening_iff.mp
      (Metric.cthickening_subset_thickening' (by linarith) (by linarith : η < η + ε) _ hx)
    have h1 : ⟪u, x⟫ = ⟪u, y⟫ + ⟪u, x - y⟫ := by rw [inner_sub_right]; ring
    have h2 : ⟪u, x - y⟫ ≤ ‖u‖ * ‖x - y‖ := real_inner_le_norm _ _
    rw [dist_eq_norm] at hd
    nlinarith [hhull y hy, norm_nonneg u, mul_le_mul_of_nonneg_left hd.le (norm_nonneg u)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := key (ε / (‖u‖ + 1)) (by positivity)
  have hle : ε / (‖u‖ + 1) * ‖u‖ ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg u]
  nlinarith

/-- **Balanced support, strict form.** The directions `u i` balance with the weights `μ i ≥ 0`, and the outer
point `Qi i` is up to `defect i` the last one in the direction `u i`. If the weighted displacement is larger
than all defects and the allowance `η` together, then the inner shadow does not even fit within `η`. In contrast to
`not_rupertPose_of_balanced_support_with_defect_points`, the directions and weights may vanish. -/
theorem not_fitsWithin_of_balanced_support {ι κ : Type} [Fintype ι] [Fintype κ]
    (poly : Polyhedron ι ℝ³) (p : MatrixPose) {η : ℝ} (hη : 0 ≤ η)
    (innerPt : κ → ℝ³) (Qi : κ → ι) (μ : κ → ℝ) (u : κ → ℝ²) (defect : κ → ℝ)
    (hin : ∀ i, innerPt i ∈ poly.hull) (hμ : ∀ i, 0 ≤ μ i) (hbalance : ∑ i, μ i • u i = 0)
    (hsupport : ∀ i y, y ∈ outerVertexSet p poly →
      ⟪u i, y⟫ ≤ ⟪u i, proj_xyL (p.outerRot.val.toEuclideanLin (poly.v (Qi i)))⟫ + defect i)
    (hdisplacement : ∑ i, μ i * defect i + η * ∑ i, μ i * ‖u i‖ < ∑ i, μ i *
      ⟪u i, proj_xyL (p.innerRot.val.toEuclideanLin (innerPt i)) -
        proj_xyL (p.outerRot.val.toEuclideanLin (poly.v (Qi i)))⟫) :
    ¬ FitsWithin η p poly.hull := by
  intro hfit
  have hle (i : κ) : ⟪u i, proj_xyL (p.innerRot.val.toEuclideanLin (innerPt i)) + p.innerOffset⟫ ≤
      ⟪u i, proj_xyL (p.outerRot.val.toEuclideanLin (poly.v (Qi i)))⟫ + defect i + η * ‖u i‖ := by
    refine inner_le_of_mem_cthickening_convexHull hη (hsupport i) ?_
    rw [← project_inner_apply, ← outerShadow_poly_hull_eq]
    exact hfit ⟨innerPt i, hin i, rfl⟩
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hle i) (hμ i)
  rw [sum_weighted_inner_add_eq μ u _ p.innerOffset hbalance] at hsum
  have hsplit : ∑ i, μ i * (⟪u i, proj_xyL (p.outerRot.val.toEuclideanLin (poly.v (Qi i)))⟫ + defect i +
      η * ‖u i‖) = ∑ i, μ i * ⟪u i, proj_xyL (p.outerRot.val.toEuclideanLin (poly.v (Qi i)))⟫ +
        ∑ i, μ i * defect i + η * ∑ i, μ i * ‖u i‖ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit] at hsum
  simp_rw [inner_sub_right, mul_sub, Finset.sum_sub_distrib] at hdisplacement
  linarith

end BalancedSupport

end Noperts
