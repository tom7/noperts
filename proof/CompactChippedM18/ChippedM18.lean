module

public import Compact.SpecialCharts
public import Compact.Similar
public import Compact.Shadow

@[expose] public section

/-!
# The Chipped M18

The solid, the frame of the certificate, and the regions near the identity that the main cover leaves to local charts (see
`Compact/SpecialCharts.lean`). It is SeptopertM18 with its three corners cut off, and with them went the arc of special views.
-/

namespace CompactChippedM18

open Compact Compact.Local

/-- The vertices of the Chipped M18: the permutations of `(-107, 52, 52)/192`, `(-209, 101, 108)/384`, `(-249, 156, 254)/704` and
`(17, 3, 3)/32`, and `(-9, -9, -9)/32`. -/
noncomputable def vertices : Finset ℝ³ :=
  {!₂[-107/192, 52/192, 52/192], !₂[52/192, -107/192, 52/192], !₂[52/192, 52/192, -107/192],
   !₂[-209/384, 101/384, 108/384], !₂[101/384, -209/384, 108/384], !₂[-209/384, 108/384, 101/384],
   !₂[101/384, 108/384, -209/384], !₂[108/384, -209/384, 101/384], !₂[108/384, 101/384, -209/384],
   !₂[254/704, -249/704, 156/704], !₂[254/704, 156/704, -249/704], !₂[-249/704, 254/704, 156/704],
   !₂[-249/704, 156/704, 254/704], !₂[156/704, 254/704, -249/704], !₂[156/704, -249/704, 254/704],
   !₂[3/32, 3/32, 17/32], !₂[3/32, 17/32, 3/32], !₂[17/32, 3/32, 3/32],
   !₂[-9/32, -9/32, -9/32]}

/-- The solid in the frame of the certificate, which is that of SeptopertM18 times 22. -/
def chippedM18 : Solid where
  pts := [(-1716, 1782, 1782), (1782, -1716, 1782), (1782, 1782, -1716),
    (-1705, 1705, 1782), (1705, -1705, 1782), (-1705, 1782, 1705), (1705, 1782, -1705), (1782, -1705, 1705), (1782, 1705, -1705),
    (1474, -1544, 886), (1474, 886, -1544), (-1544, 1474, 886), (-1544, 886, 1474), (886, 1474, -1544), (886, -1544, 1474),
    (-1034, -1034, 814), (-1034, 814, -1034), (814, -1034, -1034), (1782, 1782, 1782)]
  m := 1782
  unit := 264
  size := by decide
  hm := by decide
  solid := by decide

theorem image_vertices : vertices.image (axisReflection 594 4224) = chippedM18.verts := by
  rw [Solid.verts_eq_toFinset]
  norm_num [vertices, axisReflection, chippedM18, vec, Finset.image_insert]

/-- The regions, in the order of the certificate. -/
abbrev regions : List Region := [regionM, regionCorner]

end CompactChippedM18

end
