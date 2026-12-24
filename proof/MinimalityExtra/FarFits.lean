module

public import MinimalityExtra.NearShell
public import Pipeline.AsymmetricModel
public import Pipeline.FarTree

/-!
# From valid far tables to the fits of a solid

`fitsOnlyWithin_of_farTables`: Let `v` be rational points for which the four far tables of `Pipeline.FarTree` are valid, with the
ball `|w| ≤ 1 / R`. Then a shadow of `v` fits into a shadow of `v`, even with contact, only if the relative rotation has a Cayley vector
of length at most `1 / R` (`FitsOnlyWithin`). This is a Lean proof. The validity of the tables is its hypothesis, and for a particular solid
a compiled program verifies it.
-/

@[expose] public section

namespace MinimalityExtra
open Noperts Noperts.Pipeline

/-- A shadow that fits, in terms of the matrix pose. -/
theorem fitsWithin_of_shadowFits {n : ℕ} {v : Fin n → ℝ³} {Ri Ro : Matrix (Fin 3) (Fin 3) ℝ}
    (hRi : Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hRo : Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {o : EuclideanSpace ℝ (Fin 2)} (h : ShadowFits v Ri o Ro) :
    FitsWithin 0 (MatrixPose.mk ⟨Ri, hRi⟩ ⟨Ro, hRo⟩ o) (convexHull ℝ (Set.range v)) := by
  set p : MatrixPose := MatrixPose.mk ⟨Ri, hRi⟩ ⟨Ro, hRo⟩ o
  have ho : convexHull ℝ (Set.range fun j => proj_xy (Ro.toEuclideanLin (v j))) ⊆
      outerShadow p (convexHull ℝ (Set.range v)) := by
    let f : ℝ³ →ᵃ[ℝ] ℝ² := (proj_xyL.toLinearMap.toAffineMap).comp (PoseLike.outer p)
    have himage : outerShadow p (convexHull ℝ (Set.range v)) = convexHull ℝ (f '' Set.range v) :=
      AffineMap.image_convexHull f _
    rw [himage]
    refine convexHull_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨v j, ⟨j, rfl⟩, by simp only [proj_xy_eq_proj_xyL]; rfl⟩
  refine subset_trans ?_ (ho.trans (Metric.self_subset_cthickening _))
  let f : ℝ³ →ᵃ[ℝ] ℝ² := (proj_xyL.toLinearMap.toAffineMap).comp (PoseLike.inner p)
  have himage : innerShadow p (convexHull ℝ (Set.range v)) = convexHull ℝ (f '' Set.range v) :=
    AffineMap.image_convexHull f _
  rw [himage]
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  have e : f (v i) = o + proj_xy (Ri.toEuclideanLin (v i)) := by
    show proj_xyL (PoseLike.inner p (v i)) = _
    rw [BalancedSupport.project_inner_apply, add_comm, proj_xy_eq_proj_xyL]
  rw [e]
  exact h i

/-- **The far part for a list of rational points without symmetry**, given valid far tables. -/
theorem fitsOnlyWithin_of_farTables {n : ℕ} [NeZero n] {v : Fin n → Fin 3 → ℚ}
    (hv : ∀ i, (1 / 100 : ℚ) ≤ v i 0 ^ 2 + v i 1 ^ 2 + v i 2 ^ 2 ∧
      v i 0 ^ 2 + v i 1 ^ 2 + v i 2 ^ 2 ≤ (1 - 1 / 10 ^ 12) ^ 2) {R : ℕ}
    (h : @FarTree.FarTablesValid (SolidModel.ofVertices n v hv) 0 (1 / R ^ 2)) :
    FitsOnlyWithin (fun i => toR3 (v i)) R := by
  let _ : SolidModel := SolidModel.ofVertices n v hv
  refine FitsOnlyWithin.of_cayley fun Ri hRi Ro hRo o hf => ?_
  have hfit := fitsWithin_of_shadowFits hRi hRo hf
  rw [← hull_ofVertices n v hv] at hfit
  obtain ⟨x, y, z, hw, e⟩ := FarTree.exists_cayley_of_farTablesValid le_rfl h exactModel _ (by simpa using hfit)
  refine ⟨x, y, z, e, (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans ?_⟩
  push_cast
  rw [one_div]
  exact mul_inv_le_one

end MinimalityExtra
