module

public import SeptopertM18.MirrorTie

@[expose] public section

/-!
# The mirror-tie reduction

Septopert Classic and the SeptopertM18 have the same symmetries, the permutations of the coordinates. So the definitions and theorems of
`SeptopertM18.MirrorTie` are used here too, under their names in the namespace `SeptopertClassic`.
-/

namespace SeptopertClassic
export SeptopertM18 (proj_inner_mirrorTie innerShadow_mirrorTie outerShadow_mirrorTie RupertPose_mirrorTie_iff
  relativeRotation_mirrorTie)
end SeptopertClassic
