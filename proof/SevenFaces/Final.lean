module

public import SevenFaces.Hexagon
public import SevenFaces.SmallTriangle
public import SevenFaces.Triangle
public import SevenFaces.Witnesses

public section

/-!
# Solids with seven faces and a symmetry of order three are locally Rupert

Everything is checked by the kernel. `MinimalityExtra/ThreefoldFaces.lean` has the statement, and the proof that these solids are those of the three charts;
`Check.lean` has the test for the boxes of parameters.
-/

namespace SevenFaces

open MinimalityExtra MinimalityExtra.ThreefoldNormalForm

theorem hasWitnesses_true : ThreefoldBoxes.HasWitnesses true := hasWitnesses_first okTriangle0

theorem hasWitnesses_false : ThreefoldBoxes.HasWitnesses false := hasWitnesses_second okSmallTriangle0 okSmallTriangle1

/-- **Every solid with seven faces and an isometry of order three is locally Rupert.** -/
theorem sevenFacesWithSymmetryOfOrderThreeIsLocallyRupert : SevenFacesWithSymmetryOfOrderThreeIsLocallyRupert :=
  sevenFacesWithSymmetryOfOrderThree_of_witnesses hasWitnesses_true hasWitnesses_false (hasWitnesses_hexagon okHexagon0)

end SevenFaces

end

/-- info: 'SevenFaces.sevenFacesWithSymmetryOfOrderThreeIsLocallyRupert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SevenFaces.sevenFacesWithSymmetryOfOrderThreeIsLocallyRupert
