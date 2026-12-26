module

public import CompactEightFaces.Cert
public import Compact.Robust
public import MinimalityExtra.EightFaceNopert

@[expose] public section

/-!
# A robust Nopert with eight faces

The certificate (`Cert.lean`) shows that a shadow fits into a shadow only for small relative rotations, and `MinimalityExtra.EightFaceNopert.near` excludes those. The
certificate is about the true solid: its vertices are rational, and `solid` has the numerators over the common denominator, up to 99 decimal digits. The kernel checks
everything (`decide +kernel`, no `native_decide`), and there are no hypotheses.
-/

namespace CompactEightFaces

open Compact MinimalityExtra IntegerSolid MinimalityExtra.EightFaceNopert

theorem regions_inBall : ∀ i < 3, ∀ A ∈ regions i, A.InBall 768 := by
  intro i hi A hA
  interval_cases i <;> simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hA <;> rcases hA with rfl | rfl | rfl | rfl <;>
    exact Region.cuboid_inBall (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem den_smul_vert : (fun i => (den : ℝ) • vert i) = points 12 solid.pts := by
  funext i
  rw [← toR_eq, points, (by decide +kernel : ∀ i : Fin 12, entry solid.pts i = ptz i) i]
  rfl

/-- **A shadow of the solid fits into a shadow, also with contact, only if the relative rotation has an angle `θ` with `tan (θ / 2) ≤ 1 / 768`.** -/
theorem fitsOnlyWithin : FitsOnlyWithin vert 768 := by
  refine FitsOnlyWithin.of_smul (c := (den : ℝ)) ?_
  rw [den_smul_vert]
  exact fitsOnlyWithin_of_regions solid rfl regions_inBall covered

/-- **The solid, with eight faces, is a robust Nopert.** -/
theorem eightFacesIsRobustNopert : EightFacesIsRobustNopert := eightFacesIsRobustNopert_of_far fitsOnlyWithin

/-- **All solids whose eight planes are close to those of the solid have eight faces and are not Rupert.** -/
theorem nopertsWithEightFaces : NopertsWithEightFaces := nopertsWithEightFaces_of_far fitsOnlyWithin

end CompactEightFaces

end

/-- info: 'CompactEightFaces.eightFacesIsRobustNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactEightFaces.eightFacesIsRobustNopert

/-- info: 'CompactEightFaces.nopertsWithEightFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactEightFaces.nopertsWithEightFaces
