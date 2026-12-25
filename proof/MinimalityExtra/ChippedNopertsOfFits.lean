module

public import MinimalityExtra.ChippedNoperts
public import MinimalityExtra.ChippedRigid
public import MinimalityExtra.ChippedMirror

/-!
# The Noperts near the Chipped M18, given its trivial fits

The theorem of `ChippedNoperts.lean` with the two facts about rigidity filled in (`ChippedRigid.lean`, `ChippedMirror.lean`). One hypothesis is left:
the Chipped M18 fits into its own shadow only in the trivial ways, even with contact (`FitsOnlyTrivially`).
-/

@[expose] public section

namespace MinimalityExtra.ChippedNear

open Robust ThreefoldNear

theorem rigidOffSpecialViews : RigidOffSpecialViews := fun _ h0 h1 h2 =>
  ChippedRigid.rigidAt_chipped h0 (fun k c h => h1 ⟨k, c, h⟩) fun i j hij c h => h2 ⟨i, j, hij, c, h⟩

theorem mirrored0_eq_turned : mirrored0 = ChippedRigid.turned (√2 / 2) (√2 / 2) := by
  funext i
  ext r
  fin_cases r <;> simp [mirrored0, ChippedRigid.turned, atEdges] <;> ring

theorem rigidAtMirror : RigidAtMirror := by
  have h : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [RigidAtMirror, mirrored0_eq_turned]
  exact ChippedRigid.rigidAlong_chipped h (by positivity)

/-- **The Noperts near the Chipped M18**, given that the Chipped M18 has only the trivial fits, even with contact. -/
theorem chippedM18FamilyOfNoperts_of_fits (hfit : FitsOnlyTrivially) : ChippedM18FamilyOfNoperts :=
  chippedM18FamilyOfNoperts hfit rigidOffSpecialViews rigidAtMirror

end MinimalityExtra.ChippedNear
