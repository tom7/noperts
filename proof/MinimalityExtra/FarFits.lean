module

public import MinimalityExtra.IntegerSolid
public import MinimalityExtra.NearShell
public import Pipeline.AsymmetricModel
public import Pipeline.FarTree

/-!
# From valid far tables to the fits of a solid

`fitsOnlyWithin_of_farTables`: Let `v` be rational points for which the four far tables of `Pipeline.FarTree` are valid, with the
ball `|w| ≤ 1 / R`. Then a shadow of `v` fits into a shadow of `v`, even with contact, only if the relative rotation has a Cayley vector
of length at most `1 / R` (`FitsOnlyWithin`). This is a Lean proof. The validity of the tables is its hypothesis, and for a particular solid
a compiled program verifies it. `IntegerSolid.fitsOnlyWithin_points` is the same for integer points that are divided by a number.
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

namespace MinimalityExtra.IntegerSolid
open Noperts Noperts.Pipeline
open NearCover (V3)

variable {n : ℕ} {P : List V3}

/-- **The far part**: valid far tables of the rational points `q`, which are the integer points divided by `D`. -/
theorem fitsOnlyWithin_points [NeZero n] {q : Fin n → Fin 3 → ℚ} {D : ℚ} {R : ℕ}
    (hq : ∀ i, q i 0 = (entry P i).1 / D ∧ q i 1 = (entry P i).2.1 / D ∧ q i 2 = (entry P i).2.2 / D)
    (hv : ∀ i, (1 / 100 : ℚ) ≤ q i 0 ^ 2 + q i 1 ^ 2 + q i 2 ^ 2 ∧ q i 0 ^ 2 + q i 1 ^ 2 + q i 2 ^ 2 ≤ (1 - 1 / 10 ^ 12) ^ 2)
    (h : @FarTree.FarTablesValid (SolidModel.ofVertices n q hv) 0 (1 / R ^ 2)) : FitsOnlyWithin (points n P) R := by
  refine FitsOnlyWithin.of_smul (c := 1 / (D : ℝ)) ?_
  have e : (fun i => (1 / (D : ℝ)) • points n P i) = fun i => toR3 (q i) := by
    funext i
    obtain ⟨h0, h1, h2⟩ := hq i
    ext c
    fin_cases c
    · simp [points, vec, toR3, h0]; ring
    · simp [points, vec, toR3, h1]; ring
    · simp [points, vec, toR3, h2]; ring
  rw [e]
  exact MinimalityExtra.fitsOnlyWithin_of_farTables hv h

end MinimalityExtra.IntegerSolid
