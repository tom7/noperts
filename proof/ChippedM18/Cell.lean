module

public import SeptopertM18.Cell
public import ChippedM18.Group

@[expose] public section

/-!
# The C3v cell of relative rotations at a view

The Chipped M18 and the SeptopertM18 have the same symmetries, the permutations of the coordinates. So the definitions and theorems of
`SeptopertM18.Cell` are used here too, under their names in the namespace `ChippedM18`.
-/

namespace ChippedM18
export SeptopertM18 (negIdx mirrorQ_mul_c3 mirrorQ_mul_mirrorQ InC3vCell c3vCandidate exists_c3v_reduction)
end ChippedM18
