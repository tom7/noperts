module

public import CompactSeptopertM18.Final
public import Compact.UniqueFrame
public import MinimalityExtra.NearSeptopertPassagesStatements
import MinimalityExtra.SeptopertM18Rigid

@[expose] public section

/-!
# The solids near SeptopertM18

As in `CompactSeptopert/Family.lean`: the certificates exclude also the fits with contact, and so the theorems about the solids near SeptopertM18 need no tables.
-/

namespace CompactSeptopertM18

open Compact MinimalityExtra ThreefoldNear

/-- **SeptopertM18 fits into itself only by its symmetries**, also with contact. -/
theorem fitsBySymmetry : FitsBySymmetry septopertM18.vert Symmetry.perms :=
  fitsBySymmetry_of_checks (T := regions) (by decide) ⟨testsM.regionOK, testsU.regionOK⟩ check_0 check_1 check_2 check_3

/-- The same in the terms of `ThreefoldNear`: the shadows of the three edges at the apex are the same, up to a permutation. -/
theorem fits_trivial : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ²,
    (∀ i, o + Robust.sh Ri (cap (64 / 81) (22 / 81) edgesM18 i) ∈ convexHull ℝ (Set.range fun j => Robust.sh Ro (cap (64 / 81) (22 / 81) edgesM18 j))) →
    ∃ π : Equiv.Perm (Fin 3), ∀ i, Robust.sh Ri (edgesM18 i) = Robust.sh Ro (edgesM18 (π i)) :=
  fitsBySymmetry.permutes_turned (a := !₂[81, 81, 81]) (s := -162) (σ := (![6, 0, 1, 2, 3, 4, 5] : Fin 7 → Fin 7)) (by decide) fun i => by
    ext k
    fin_cases i <;> fin_cases k <;> simp [septopertM18, Solid.vert, vec, cap, ArcCap.capSolid, edgesM18, halfTurn, Matrix.toLpLin_apply] <;> norm_num

/-- **All solids near SeptopertM18 that satisfy the conditions of `NopertsNearSeptopertM18` are noperts**, and only these. -/
theorem nopertsNearSeptopertM18 : NopertsNearSeptopertM18 :=
  MinimalityExtra.nopertsNearSeptopertM18 fits_trivial M18Rigid.rigidAt_m18

/-- **A family of noperts with three parameters around SeptopertM18.** -/
theorem septopertM18FamilyOfNoperts : SeptopertM18FamilyOfNoperts :=
  MinimalityExtra.septopertM18FamilyOfNoperts fits_trivial M18Rigid.rigidAt_m18

/-- **Next to SeptopertM18 are Rupert solids with only local passages**, as close to the symmetries as we like. -/
theorem passagesOfPulledSeptopertM18Shrink : PassagesOfPulledSeptopertM18Shrink :=
  MinimalityExtra.passagesOfPulledSeptopertM18Shrink fits_trivial

/-- **All passages of all solids near SeptopertM18 are close to its symmetries.** -/
theorem passagesNearSeptopertM18AreLocal : PassagesNearSeptopertM18AreLocal :=
  fun ε hε => fitsNearSymmetryBoundNearbySolids 7 _ ε (shadowFitsOnlyNearSymmetry_m18 fits_trivial hε)

end CompactSeptopertM18

end

/--
info: 'CompactSeptopertM18.nopertsNearSeptopertM18' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopertM18.nopertsNearSeptopertM18

/--
info: 'CompactSeptopertM18.septopertM18FamilyOfNoperts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopertM18.septopertM18FamilyOfNoperts

/--
info: 'CompactSeptopertM18.passagesOfPulledSeptopertM18Shrink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopertM18.passagesOfPulledSeptopertM18Shrink

/--
info: 'CompactSeptopertM18.passagesNearSeptopertM18AreLocal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopertM18.passagesNearSeptopertM18AreLocal
