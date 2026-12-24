module

public import MinimalityExtra.OnlyLocal
public import SeptopertM18.FarTree

@[expose] public section

/-!
# The SeptopertM18 fits into itself only near the trivial poses

`shadowFits_septopertM18_of_farTables`: four valid far trees (`SolutionTree.Table.ValidFar`) for the ball `|w| ≤ ρ`
(`FarTablesValid ρ`) give `ShadowFitsOnlyNearSymmetry (septopertM18Pulled 0) (2 ρ)`. This is a Lean proof; the
validity of the trees is its only hypothesis, and the program `checkSeptopertM18Far` checks it as compiled code for
`ρ = 1/200`.
With `PulledSeptopertM18HasOnlyLocalPassages` we get solids with small passages, all of them near the trivial poses.
-/

namespace MinimalityExtra.OnlyLocalM18

open Noperts SeptopertM18 SeptopertM18.SolutionTree Noperts.Pipeline

theorem septopertM18Pulled_zero (i : Fin 7) : septopertM18Pulled 0 i = toR3 (vertexQ i) := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [septopertM18Pulled, toR3, vertexQ]

/-- A shadow that fits, in terms of the matrix pose. -/
theorem fitsWithin_of_shadowFits {Ri Ro : Matrix (Fin 3) (Fin 3) ℝ}
    (hRi : Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hRo : Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {o : EuclideanSpace ℝ (Fin 2)} (h : ShadowFits (septopertM18Pulled 0) Ri o Ro) :
    FitsWithin 0 (MatrixPose.mk ⟨Ri, hRi⟩ ⟨Ro, hRo⟩ o) solid := by
  have hv : septopertM18Pulled 0 = poly.v := funext septopertM18Pulled_zero
  rw [hv] at h
  set p : MatrixPose := MatrixPose.mk ⟨Ri, hRi⟩ ⟨Ro, hRo⟩ o
  have ho : outerShadow p solid = convexHull ℝ (Set.range fun j => proj_xy (Ro.toEuclideanLin (poly.v j))) := by
    rw [solid, BalancedSupport.outerShadow_poly_hull_eq]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, by simp only [proj_xy_eq_proj_xyL]; rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, by simp only [proj_xy_eq_proj_xyL]; rfl⟩
  refine subset_trans ?_ (Metric.self_subset_cthickening _)
  rw [ho]
  rintro _ ⟨v, hv, rfl⟩
  let f : ℝ³ →ᵃ[ℝ] ℝ² := (proj_xyL.toLinearMap.toAffineMap).comp (PoseLike.inner p)
  have himage : f '' poly.hull ⊆ convexHull ℝ (Set.range fun j => proj_xy (Ro.toEuclideanLin (poly.v j))) := by
    rw [Polyhedron.hull, AffineMap.image_convexHull]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have e : f (poly.v i) = o + proj_xy (Ri.toEuclideanLin (poly.v i)) := by
      show proj_xyL (PoseLike.inner p (poly.v i)) = _
      rw [BalancedSupport.project_inner_apply, add_comm, proj_xy_eq_proj_xyL]
    rw [e]
    exact h i
  exact himage ⟨v, hv, rfl⟩

/-- **The SeptopertM18 fits into itself only near its trivial poses**, given valid far trees: Every entry of the
inner rotation is within `2 ρ` of a trivial pose. (The remaining rotation is at most `2 arctan ρ`. For `ρ = 1/200` this is
about 0.573 degrees.) -/
theorem shadowFits_septopertM18_of_farTables {ρ : ℚ} (hρ : 0 < ρ) (h : FarTablesValid ρ) :
    ShadowFitsOnlyNearSymmetry (septopertM18Pulled 0) (2 * ρ) := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  intro Ri hRi Ro hRo o hfit
  have hfit' := fitsWithin_of_shadowFits hRi hRo hfit
  obtain ⟨g, hg, hn⟩ := nearTrivial_of_farTablesValid h _ hfit'
  refine ⟨g, hg.1, ⟨0, ?_⟩, hn.abs_entry_lt (by positivity) ?_⟩
  · have hv : septopertM18Pulled 0 = fun i => toR3 (vertexQ i) := funext septopertM18Pulled_zero
    simpa [hv] using hg.2
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [pow_pos hρ' 4]

/-- **The pulled SeptopertM18 has only local passages**, given valid far trees: For all small `h > 0` it is locally
Rupert, and all its passages are within `2 ρ` of its trivial poses. -/
theorem pulled_septopertM18_of_farTables {ρ : ℚ} (hρ : 0 < ρ) (h : FarTablesValid ρ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      IsLocallyRupert (Finset.univ.image (septopertM18Pulled h)) ∧
      HasOnlyPassagesNearSymmetry (septopertM18Pulled h) (2 * ρ) :=
  pulledSeptopertM18HasOnlyLocalPassages _ (shadowFits_septopertM18_of_farTables hρ h)

end MinimalityExtra.OnlyLocalM18
