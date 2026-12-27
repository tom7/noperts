module

public import ChippedM18.Vertices
public import Compact.SpecialCharts
public import Compact.Similar
public import Compact.Shadow

@[expose] public section

/-!
# The Chipped M18

The solid, the frame of the certificate, and the regions near the identity that the main cover leaves to local charts (see
`Compact/SpecialCharts.lean`). It is SeptopertM18 with its three corners cut off, and with them went the arc of special views.
-/

namespace ChippedM18

open Compact Compact.Local

/-- The solid in the frame of the certificate, which is that of SeptopertM18 times 22. -/
def solid : Solid where
  pts := [(-1716, 1782, 1782), (1782, -1716, 1782), (1782, 1782, -1716),
    (-1705, 1705, 1782), (1705, -1705, 1782), (-1705, 1782, 1705), (1705, 1782, -1705), (1782, -1705, 1705), (1782, 1705, -1705),
    (1474, -1544, 886), (1474, 886, -1544), (-1544, 1474, 886), (-1544, 886, 1474), (886, 1474, -1544), (886, -1544, 1474),
    (-1034, -1034, 814), (-1034, 814, -1034), (814, -1034, -1034), (1782, 1782, 1782)]
  m := 1782
  unit := 264
  size := by decide
  hm := by decide
  solid := by decide

theorem image_vertices : chippedM18.image (axisReflection 594 4224) = solid.verts := by
  rw [Solid.verts_eq_toFinset]
  norm_num [chippedM18, axisReflection, solid, vec, Finset.image_insert]
  -- The two lists have different orders.
  ext v
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> intro h <;> casesm* _ ∨ _ <;> simp [*]

/-- The regions, in the order of the certificate. -/
abbrev regions : List Region := [regionM, regionCorner]

end ChippedM18

end
