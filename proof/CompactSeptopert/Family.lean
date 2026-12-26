module

public import CompactSeptopert.Final
public import Compact.UniqueFrame
public import MinimalityExtra.NearSeptopertPassagesStatements
public import MinimalityExtra.SeptopertNotIsolated
import MinimalityExtra.SeptopertRigid
import MinimalityExtra.OnlyLocal

@[expose] public section

/-!
# The solids near the Septopert

The certificates exclude also the fits with contact: the solid fits into itself only by its symmetries (`fitsBySymmetry`). With this fact the theorems of `MinimalityExtra` about
the solids near the Septopert need no tables. They say which of these solids are noperts, and that all passages of the others are close to a symmetry. That the Septopert is rigid
to first order, except at the special views, is proved in `MinimalityExtra/SeptopertRigid.lean`.
-/

namespace CompactSeptopert

open Compact MinimalityExtra ThreefoldNear

/-- **The Septopert fits into itself only by its symmetries**, also with contact. -/
theorem fitsBySymmetry : FitsBySymmetry septopert.vert Symmetry.perms :=
  fitsBySymmetry_of_checks (T := regions) (by decide) ⟨testsM.regionOK, testsA.regionOK, testsU.regionOK, testsP.regionOK⟩ check_0 check_1 check_2 check_3

/-- The same in the terms of `ThreefoldNear`: the shadows of the three edges at the apex are the same, up to a permutation. -/
theorem fits_trivial : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ²,
    (∀ i, o + Robust.sh Ri (cap (11 / 14) (2 / 7) edgesM7 i) ∈ convexHull ℝ (Set.range fun j => Robust.sh Ro (cap (11 / 14) (2 / 7) edgesM7 j))) →
    ∃ π : Equiv.Perm (Fin 3), ∀ i, Robust.sh Ri (edgesM7 i) = Robust.sh Ro (edgesM7 (π i)) :=
  fitsBySymmetry.permutes (one_mem _) (a := !₂[7, 7, 7]) (s := 14) (σ := (![6, 0, 1, 2, 3, 4, 5] : Fin 7 → Fin 7)) (by decide)
    (fun i => by ext k; fin_cases i <;> fin_cases k <;> simp [septopert, Solid.vert, vec, cap, ArcCap.capSolid, edgesM7] <;> norm_num)
    s3_axes (t := -1) (by norm_num) fun k => by ext i; fin_cases k <;> fin_cases i <;> simp [edgesM7]

/-- **All solids near the Septopert that satisfy the conditions of `NopertsNearSeptopert` are noperts**, and only these. -/
theorem nopertsNearSeptopert : NopertsNearSeptopert :=
  M7Rigid.nopertsNearSeptopert_of_fits fits_trivial

/-- **The Septopert is not an isolated nopert**: as close to it as we like is another nopert that is not similar to it. -/
theorem hasNopertsNearby : HasNopertsNearby SeptopertNotIsolated.vert :=
  SeptopertNotIsolated.hasNopertsNearby nopertsNearSeptopert

theorem shadowFitsOnlyNearSymmetry {ε : ℝ} (hε : 0 < ε) : ShadowFitsOnlyNearSymmetry (septopertPulled 0) ε :=
  shadowFitsOnlyNearSymmetry_of_cap (by norm_num) (by norm_num) le_rfl sym_edgesM7 septopertPulled_eq fits_trivial hε

/-- **Next to the Septopert are Rupert solids with only local passages**, as close to the symmetries as we like. -/
theorem passagesOfPulledSeptopertShrink : PassagesOfPulledSeptopertShrink :=
  fun ε hε => pulledSeptopertHasOnlyLocalPassages ε (shadowFitsOnlyNearSymmetry hε)

/-- **All passages of all solids near the Septopert are close to its symmetries.** -/
theorem passagesNearSeptopertAreLocal : PassagesNearSeptopertAreLocal :=
  fun ε hε => fitsNearSymmetryBoundNearbySolids 7 _ ε (shadowFitsOnlyNearSymmetry hε)

end CompactSeptopert

end

/--
info: 'CompactSeptopert.nopertsNearSeptopert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopert.nopertsNearSeptopert

/--
info: 'CompactSeptopert.hasNopertsNearby' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopert.hasNopertsNearby

/--
info: 'CompactSeptopert.passagesOfPulledSeptopertShrink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopert.passagesOfPulledSeptopertShrink

/--
info: 'CompactSeptopert.passagesNearSeptopertAreLocal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopert.passagesNearSeptopertAreLocal
