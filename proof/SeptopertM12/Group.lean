module

public import SeptopertM18.Group
public import SeptopertM12.MirrorTie
public import SeptopertM12.C3

@[expose] public section

/-!
# The symmetry group C3v

The SeptopertM12 and the SeptopertM18 have the same symmetries, the permutations of the coordinates. So the definitions and theorems of
`SeptopertM18.Group` are used here too, under their names in the namespace `SeptopertM12`.
-/

namespace SeptopertM12
export SeptopertM18 (mirrorMat mirrorQMat mirrorQMat_mem mirrorQ c3_mul_mirrorQ)
end SeptopertM12
