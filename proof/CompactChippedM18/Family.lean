module

public import CompactChippedM18.Final
public import Compact.UniqueFrame
public import MinimalityExtra.ChippedNopertsOfFits

@[expose] public section

/-!
# The solids near the Chipped M18

As in `CompactSeptopert/Family.lean`: the certificates exclude also the fits with contact, and so the theorem about the solids near the Chipped M18 needs no tables.
-/

namespace CompactChippedM18

open Compact MinimalityExtra ChippedNear

/-- **The Chipped M18 fits into itself only by its symmetries**, also with contact. -/
theorem fitsBySymmetry : FitsBySymmetry chippedM18.vert Symmetry.perms :=
  fitsBySymmetry_of_checks (T := regions) (by decide) ⟨testsM.regionOK, testsU.regionOK⟩ check_0 check_1 check_2 check_3

theorem edge_eq (k : Fin 3) : (![!₂[-1 / 3, 2 / 3, 2 / 3], !₂[2 / 3, -1 / 3, 2 / 3], !₂[2 / 3, 2 / 3, -1 / 3]] : Fin 3 → ℝ³) k = chippedEdge 0 k := by
  ext i; fin_cases k <;> fin_cases i <;> simp [chippedEdge] <;> norm_num

/-- In the frame of the certificate the edges at the apex are parallel to the coordinate axes. -/
theorem turned_edge (k : Fin 3) : halfTurn.toEuclideanLin (chippedEdge 0 k) = EuclideanSpace.single k 1 := by
  rw [← edge_eq]; ext i; fin_cases k <;> fin_cases i <;> simp [halfTurn, Matrix.toLpLin_apply] <;> norm_num

/-- The vertices of the family, as vertices of `chippedM18`. -/
def order : Fin 19 → Fin 19 := ![0, 3, 5, 12, 11, 18, 15, 16, 14, 13, 4, 6, 1, 2, 7, 8, 9, 10, 17]

theorem frame (i : Fin 19) :
    WithLp.toLp 2 (chippedM18.vert (order i)) = !₂[1782, 1782, 1782] + (-3564 : ℝ) • halfTurn.toEuclideanLin (chipped0 i) := by
  rw [chipped0, chippedFamily, chippedCoord, atEdges]
  simp only [chipY_published, chipS_published, chipH_published, map_add, map_smul, turned_edge]
  ext k
  fin_cases i <;> fin_cases k <;> simp [Solid.vert, chippedM18, order, vec] <;> norm_num

/-- The same in the terms of `ChippedNear`: the shadows of the three edges at the apex are the same, up to a permutation. -/
theorem fitsOnlyTrivially : FitsOnlyTrivially := by
  intro Ri hRi Ro hRo o h
  obtain ⟨π, hπ⟩ := fitsBySymmetry.permutes_turned (σ := order) (by decide) frame Ri hRi Ro hRo o (fitsItself_hull_iff.1 h)
  simp only [edge_eq] at hπ
  exact ⟨π, hπ⟩

/-- **A family of noperts with six parameters around the Chipped M18.** -/
theorem chippedM18FamilyOfNoperts : ChippedM18FamilyOfNoperts := chippedM18FamilyOfNoperts_of_fits fitsOnlyTrivially

end CompactChippedM18

end

/-- info: 'CompactChippedM18.chippedM18FamilyOfNoperts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CompactChippedM18.chippedM18FamilyOfNoperts
