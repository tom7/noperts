module

public import SeptopertM18.ViewReduce
public import ChippedM18.Cell

@[expose] public section

/-!
# Reducing the outer view of a C3v solid

The Chipped M18 and the SeptopertM18 have the same symmetries, the permutations of the coordinates. So the definitions and theorems of
`SeptopertM18.ViewReduce` are used here too, under their names in the namespace `ChippedM18`.
-/

namespace ChippedM18
export SeptopertM18 (InC3vViewDomain innerShadow_bothRightC3 outerShadow_bothRightC3 RupertPose_bothRightC3_iff
  proj_outer_mirrorScene proj_inner_mirrorScene innerShadow_mirrorScene outerShadow_mirrorScene RupertPose_mirrorScene_iff
  view_bothRightC3 view_mirrorScene candView exists_candView_domain view_viewAntipode candPose view_candPose
  RupertPose_candPose_iff exists_viewDomain_pose)
end ChippedM18
