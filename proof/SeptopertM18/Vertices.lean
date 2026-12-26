module

public import EuclideanSpaceNotation

@[expose] public section

/-!
# The vertices of SeptopertM18

The statements about SeptopertM18 use the set `septopert`.
-/

namespace SeptopertM18

/-- The seven vertices of the SeptopertM18. They are exact rational numbers; written
over the common denominator 32 they are integers (see `septopert-m18.md`). -/
noncomputable def septopert : Finset ℝ³ :=
  {!₂[-9/16, 9/32, 9/32],
   !₂[9/32, -9/16, 9/32],
   !₂[9/32, 9/32, -9/16],
   !₂[17/32, 3/32, 3/32],
   !₂[3/32, 17/32, 3/32],
   !₂[3/32, 3/32, 17/32],
   !₂[-9/32, -9/32, -9/32]}

end SeptopertM18

end
