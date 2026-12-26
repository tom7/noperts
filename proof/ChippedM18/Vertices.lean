module

public import EuclideanSpaceNotation

@[expose] public section

/-!
# The vertices of the Chipped M18

The statements about the Chipped M18 use the set `chippedM18`.
-/

namespace ChippedM18

/-- The 19 vertices of the ChippedM18. They are exact rational numbers; written
over a common denominator they are integers (see `chipped-m18.md`). -/
noncomputable def chippedM18 : Finset ℝ³ :=
  {!₂[-107/192, 13/48, 13/48],
   !₂[-209/384, 101/384, 9/32],
   !₂[-209/384, 9/32, 101/384],
   !₂[-249/704, 39/176, 127/352],
   !₂[-249/704, 127/352, 39/176],
   !₂[-9/32, -9/32, -9/32],
   !₂[3/32, 3/32, 17/32],
   !₂[3/32, 17/32, 3/32],
   !₂[39/176, -249/704, 127/352],
   !₂[39/176, 127/352, -249/704],
   !₂[101/384, -209/384, 9/32],
   !₂[101/384, 9/32, -209/384],
   !₂[13/48, -107/192, 13/48],
   !₂[13/48, 13/48, -107/192],
   !₂[9/32, -209/384, 101/384],
   !₂[9/32, 101/384, -209/384],
   !₂[127/352, -249/704, 39/176],
   !₂[127/352, 39/176, -249/704],
   !₂[17/32, 3/32, 3/32]}

end ChippedM18

end
