module

public import SeptopertM18.C3

@[expose] public section

/-!
# The C3 rotations about (1,1,1)

The Chipped M18 and the SeptopertM18 have the same symmetries, the permutations of the coordinates. So the definitions and theorems of
`SeptopertM18.C3` are used here too, under their names in the namespace `ChippedM18`.
-/

namespace ChippedM18
export SeptopertM18 (c3Mat c3Mat_mem c3SO3 c3_mul_c3)
end ChippedM18
