module

public import EuclideanSpaceNotation

@[expose] public section

/-!
# The vertices of Septopert Classic

The statements about Septopert Classic use the set `septopertClassic`.
-/

namespace SeptopertClassic

/-- The seven vertices of Septopert Classic. They are exact rational numbers; written
over the common denominator 2²⁰ = 1048576 they are integers (see `septopert-classic.md`). -/
noncomputable def septopertClassic : Finset ℝ³ :=
  {!₂[-470319/524288, 327651/1048576, 327651/1048576],
   !₂[327651/1048576, -470319/524288, 327651/1048576],
   !₂[327651/1048576, 327651/1048576, -470319/524288],
   !₂[21999/32768, 11947/262144, 11947/262144],
   !₂[11947/262144, 21999/32768, 11947/262144],
   !₂[11947/262144, 11947/262144, 21999/32768],
   !₂[-514207/1048576, -514207/1048576, -514207/1048576]}

end SeptopertClassic

end
