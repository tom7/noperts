module

public import SeptopertM18.Cell
public import SeptopertM12.Group

@[expose] public section

/-!
# The C3v cell of relative rotations at a view

The SeptopertM12 and the SeptopertM18 have the same symmetries, the permutations of the coordinates. So the definitions and theorems of
`SeptopertM18.Cell` are used here too, under their names in the namespace `SeptopertM12`.
-/

namespace SeptopertM12
export SeptopertM18 (negIdx mirrorQ_mul_c3 mirrorQ_mul_mirrorQ InC3vCell c3vCandidate exists_c3v_reduction)
end SeptopertM12
