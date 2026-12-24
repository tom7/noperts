module

public import SeptopertM18.Cell
public import SeptopertClassic.Group

@[expose] public section

/-!
# The C3v cell of relative rotations at a view

Septopert Classic and the SeptopertM18 have the same symmetries, the permutations of the coordinates. So the definitions and theorems of
`SeptopertM18.Cell` are used here too, under their names in the namespace `SeptopertClassic`.
-/

namespace SeptopertClassic
export SeptopertM18 (negIdx mirrorQ_mul_c3 mirrorQ_mul_mirrorQ InC3vCell c3vCandidate exists_c3v_reduction)
end SeptopertClassic
