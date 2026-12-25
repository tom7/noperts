module

public import SeptopertM18.CellPrune
public import ChippedM18.Cell

@[expose] public section

/-!
# Boxes outside the C3v cell

The Chipped M18 and the SeptopertM18 have the same symmetries, the permutations of the coordinates. So the definitions and theorems of
`SeptopertM18.CellPrune` are used here too, under their names in the namespace `ChippedM18`.
-/

namespace ChippedM18
export SeptopertM18 (c3NeighborIdx c3NeighborQ c3NeighborQ_cast mirrorQQ mirrorQQ_cast eval_numerator_eq quadLower
  quadLower_le_eval inC3vCell_smul)
end ChippedM18

namespace ChippedM18.C3Prune
export SeptopertM18.C3Prune (advantageQuadratic Box trace_advantage_eq)
end ChippedM18.C3Prune

namespace ChippedM18.MirrorPrune
export SeptopertM18.MirrorPrune (Triangle gApply dotQ coeff coefficientQuadratic Box pairs viewOf bernstein_identity
  eval_coefficientQuadratic sum_coefficients coefficient_symm trace_halfTurn_mul quad_pos pairs_cover not_mirror_le_of_pos)
end ChippedM18.MirrorPrune
