module

public import MinimalityExtra.NineFacesNearViews
public import MinimalityExtra.NineFacesRigid

/-!
# The solid with nine faces has no passage near the trivial poses, with an explicit radius

The solid of `MinimalityExtra.NineFacesRigid`, given by nine planes with integer normals, has 14 vertices (`nineVertices`).
`nineFaces_near`: if one shadow fits into another, even with contact, and the relative rotation has an angle `θ` with
`tan (θ / 2) ≤ 1 / 256` (that is, up to 0.447 degrees), then the two copies have the same orientation.
-/

@[expose] public section

namespace MinimalityExtra
open Matrix Noperts
open scoped RealInnerProductSpace

/-- The vertices of the solid with nine faces. -/
noncomputable def nineVertices (i : Fin 14) : ℝ³ := (NineFaces.den : ℝ)⁻¹ • WideCover.toR (NineFaces.pts.getD i (0, 0, 0))

namespace NineFacesNear

theorem den_pos : 0 < NineFaces.den := by decide +kernel

theorem toR_eq (i : Fin 14) : WideCover.toR (NineFaces.pts.getD i (0, 0, 0)) = (NineFaces.den : ℝ) • nineVertices i := by
  have : (NineFaces.den : ℝ) ≠ 0 := by exact_mod_cast den_pos.ne'
  rw [nineVertices, smul_inv_smul₀ this]

theorem pts_eq : pts = NineFaces.pts := by decide +kernel

theorem scaled : NearCover.Scaled nineVertices NineFaces.den pts := by
  rw [pts_eq]
  refine ⟨den_pos, rfl, fun i => ?_⟩
  have e := toR_eq i
  generalize NineFaces.pts.getD i (0, 0, 0) = p at e
  refine ⟨?_, ?_, ?_⟩
  · simpa [WideCover.toR] using congrFun (congrArg (fun p : ℝ³ => p.ofLp) e) 0
  · simpa [WideCover.toR] using congrFun (congrArg (fun p : ℝ³ => p.ofLp) e) 1
  · simpa [WideCover.toR] using congrFun (congrArg (fun p : ℝ³ => p.ofLp) e) 2

end NineFacesNear

/-- The points `nineVertices` span the polytope with the nine given planes. -/
theorem hull_nineVertices : convexHull ℝ (Set.range nineVertices) = {x : ℝ³ | ∀ f, ⟪nineFaceNormals f, x⟫ ≤ 1000} := by
  rw [WideCover.hull_of_planes NineFacesNear.den_pos NineFaces.planes NineFacesNear.toR_eq (WideCover.isBounded_of_coords NineFaces.bounds)]
  ext x
  simp only [NineFaces.nrm_eq]
  exact Iff.of_eq (by push_cast; rfl)

/-- **No fit near the trivial poses, with an explicit radius.** The relative rotation has the Cayley vector `(x, y, z)`. Its length is
the tangent of half the angle. -/
theorem nineFaces_near_cayley {Ro : Matrix (Fin 3) (Fin 3) ℝ} (hRo : Ro ∈ specialOrthogonalGroup (Fin 3) ℝ) {x y z : ℝ}
    (hx : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 / 256 ^ 2) {o : EuclideanSpace ℝ (Fin 2)}
    (h : ShadowFits nineVertices (Ro * cayleyMatrix x y z) o Ro) : x = 0 ∧ y = 0 ∧ z = 0 :=
  NearCover.cayley_eq_zero_of_shadowFits NineFacesNear.scaled NineFacesNear.rows_ok NineFacesNear.good hRo
    (by show ((256 : ℕ) : ℝ) ^ 2 * _ ≤ 1; push_cast; linarith) h

/-- The same for two rotations: the trace of `Roᵀ Ri` is `1 + 2 cos θ`, and `196607 / 65537` belongs to `tan (θ / 2) = 1 / 256`. -/
theorem nineFaces_near {Ri Ro : Matrix (Fin 3) (Fin 3) ℝ} (hRi : Ri ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hRo : Ro ∈ specialOrthogonalGroup (Fin 3) ℝ) (hnear : 196607 / 65537 ≤ (Roᵀ * Ri).trace) {o : EuclideanSpace ℝ (Fin 2)}
    (h : ShadowFits nineVertices Ri o Ro) : Ri = Ro :=
  NearCover.eq_of_shadowFits NineFacesNear.scaled NineFacesNear.rows_ok NineFacesNear.good (by decide) hRi hRo
    (by show (3 * ((256 : ℕ) : ℝ) ^ 2 - 1) / (((256 : ℕ) : ℝ) ^ 2 + 1) ≤ _; norm_num at hnear ⊢; exact hnear) h

end MinimalityExtra
