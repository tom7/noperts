module

public import CompactNineFaces.Cert
public import Compact.Robust
public import MinimalityExtra.NineFacesFar

@[expose] public section

/-!
# A robust Nopert with nine faces

The certificate (`Cert.lean`) shows that a shadow fits into a shadow only for small relative rotations, and `MinimalityExtra.nineFaces_near` excludes those. The
certificate is about the true solid: its vertices are rational, and `solid` has the numerators over the common denominator, up to 122 decimal digits. The kernel checks
everything (`decide +kernel`, no `native_decide`), and there are no hypotheses.
-/

namespace CompactNineFaces

open Compact MinimalityExtra IntegerSolid

theorem regions_inBall : ∀ i < 3, ∀ A ∈ regions i, A.InBall 256 := by
  intro i hi A hA
  interval_cases i <;> simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hA <;> rcases hA with rfl | rfl | rfl | rfl <;>
    exact Region.cuboid_inBall (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem den_smul_nineVertices : (fun i => (NineFaces.den : ℝ) • nineVertices i) = points 14 solid.pts := by
  have hd : (NineFaces.den : ℝ) ≠ 0 := by exact_mod_cast NineFacesNear.den_pos.ne'
  funext i
  rw [nineVertices, smul_inv_smul₀ hd, points, (by decide +kernel : ∀ i : Fin 14, entry solid.pts i = NineFaces.pts.getD i (0, 0, 0)) i]
  rfl

/-- **A shadow of the solid fits into a shadow, also with contact, only if the relative rotation has an angle `θ` with `tan (θ / 2) ≤ 1 / 256`.** -/
theorem fitsOnlyWithin : FitsOnlyWithin nineVertices 256 := by
  refine FitsOnlyWithin.of_smul (c := (NineFaces.den : ℝ)) ?_
  rw [den_smul_nineVertices]
  exact fitsOnlyWithin_of_regions solid rfl regions_inBall covered

/-- **The solid, with nine faces, is a robust Nopert.** -/
theorem nineFacesIsRobustNopert : NineFacesIsRobustNopert := nineFacesIsRobustNopert_of_far fitsOnlyWithin

/-- **All solids whose nine planes are close to those of the solid have nine faces and are not Rupert.** -/
theorem nopertsWithNineFaces : NopertsWithNineFaces := NineFacesFar.nopertsWithNineFaces_of_far fitsOnlyWithin

/-- **There is a solid with nine faces that is not Rupert.** -/
theorem existsNopertWithNineFaces : ExistsNopertWithNineFaces := NineFacesFar.existsNopertWithNineFaces_of_near nopertsWithNineFaces

end CompactNineFaces

end

/-- info: 'CompactNineFaces.nineFacesIsRobustNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactNineFaces.nineFacesIsRobustNopert

/-- info: 'CompactNineFaces.nopertsWithNineFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactNineFaces.nopertsWithNineFaces

/-- info: 'CompactNineFaces.existsNopertWithNineFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactNineFaces.existsNopertWithNineFaces
