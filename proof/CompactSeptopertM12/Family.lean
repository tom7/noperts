module

public import CompactSeptopertM12.Final
public import Compact.UniqueFrame
public import MinimalityExtra.NearSeptopertM12
public import MinimalityExtra.NearbyPassages
import MinimalityExtra.SeptopertM12Rigid
import MinimalityExtra.NearSeptopertM18

@[expose] public section

/-!
# The solids near SeptopertM12

As in `CompactSeptopert/Family.lean`: the certificates exclude also the fits with contact, and so the theorems about the solids near SeptopertM12 need no tables.
-/

namespace CompactSeptopertM12

open Compact MinimalityExtra ThreefoldNear

/-- **SeptopertM12 fits into itself only by its symmetries**, also with contact. -/
theorem fitsBySymmetry : FitsBySymmetry septopertM12.vert Symmetry.perms :=
  fitsBySymmetry_of_checks (T := regions) (by decide) ⟨testsM.regionOK, testsA.regionOK, testsU.regionOK, testsP.regionOK⟩ check_0 check_1 check_2 check_3

/-- The same in the terms of `ThreefoldNear`: the shadows of the three edges at the apex are the same, up to a permutation. -/
theorem fits_trivial : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ²,
    (∀ i, o + Robust.sh Ri (cap (7 / 9) (5 / 18) edgesM18 i) ∈ convexHull ℝ (Set.range fun j => Robust.sh Ro (cap (7 / 9) (5 / 18) edgesM18 j))) →
    ∃ π : Equiv.Perm (Fin 3), ∀ i, Robust.sh Ri (edgesM18 i) = Robust.sh Ro (edgesM18 (π i)) :=
  fitsBySymmetry.permutes_turned (a := !₂[9, 9, 9]) (s := -18) (σ := (![6, 0, 1, 2, 3, 4, 5] : Fin 7 → Fin 7)) (by decide) fun i => by
    ext k
    fin_cases i <;> fin_cases k <;> simp [septopertM12, Solid.vert, vec, cap, ArcCap.capSolid, edgesM18, halfTurn, Matrix.toLpLin_apply] <;> norm_num

/-- **All solids near SeptopertM12 that satisfy the conditions of `NopertsNearSeptopertM12` are noperts**, and only these. -/
theorem nopertsNearSeptopertM12 : NopertsNearSeptopertM12 :=
  nopertsNearSeptopertM12_of fits_trivial M12Rigid.hrig_m12

/-- **All passages of all solids near SeptopertM12 are close to its symmetries.** -/
theorem passagesNearSeptopertM12AreLocal : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ K : Set ℝ³, AreWithin δ (convexHull ℝ (Set.range m12)) K →
    ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o, FitsItself K Ri o Ro → IsNearSymmetryPose m12 ε Ri Ro :=
  fun ε hε => fitsNearSymmetryBoundNearbySolids 7 _ ε (shadowFitsOnlyNearSymmetry_of_cap (by norm_num) (by norm_num) le_rfl sym_edgesM18 m12_eq fits_trivial hε)

end CompactSeptopertM12

end

/--
info: 'CompactSeptopertM12.nopertsNearSeptopertM12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopertM12.nopertsNearSeptopertM12

/--
info: 'CompactSeptopertM12.passagesNearSeptopertM12AreLocal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopertM12.passagesNearSeptopertM12AreLocal
