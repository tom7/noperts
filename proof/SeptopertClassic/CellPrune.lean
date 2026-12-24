module

public import SeptopertM18.CellPrune
public import SeptopertClassic.Cell

@[expose] public section

/-!
# Boxes outside the C3v cell

Septopert Classic and the SeptopertM18 have the same symmetries, the permutations of the coordinates. So the definitions and theorems of
`SeptopertM18.CellPrune` are used here too, under their names in the namespace `SeptopertClassic`.
-/

namespace SeptopertClassic
export SeptopertM18 (c3NeighborIdx c3NeighborQ c3NeighborQ_cast mirrorQQ mirrorQQ_cast eval_numerator_eq quadLower
  quadLower_le_eval inC3vCell_smul)
end SeptopertClassic

namespace SeptopertClassic.C3Prune
export SeptopertM18.C3Prune (advantageQuadratic Box trace_advantage_eq)
end SeptopertClassic.C3Prune

namespace SeptopertClassic.MirrorPrune
export SeptopertM18.MirrorPrune (Triangle gApply dotQ coeff coefficientQuadratic Box pairs viewOf bernstein_identity
  eval_coefficientQuadratic sum_coefficients coefficient_symm trace_halfTurn_mul quad_pos pairs_cover not_mirror_le_of_pos)
end SeptopertClassic.MirrorPrune
