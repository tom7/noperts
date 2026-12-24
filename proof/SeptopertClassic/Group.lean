module

public import SeptopertM18.Group
public import SeptopertClassic.MirrorTie
public import SeptopertClassic.C3

@[expose] public section

/-!
# The symmetry group C3v

Septopert Classic and the SeptopertM18 have the same symmetries, the permutations of the coordinates. So the definitions and theorems of
`SeptopertM18.Group` are used here too, under their names in the namespace `SeptopertClassic`.
-/

namespace SeptopertClassic
export SeptopertM18 (mirrorMat mirrorQMat mirrorQMat_mem mirrorQ c3_mul_mirrorQ)
end SeptopertClassic
