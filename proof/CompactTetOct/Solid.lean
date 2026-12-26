module

public import Compact.Group
public import Compact.TetraViews

@[expose] public section

/-!
# A tetrahedron and an octahedron

The solid with ten vertices, four of a tetrahedron and six of an octahedron; it has all symmetries of the tetrahedron. The main cover leaves one region to local charts: M, for
the views next to `(1, 1, 0)` (see `Compact/TetraViews.lean`).
-/

namespace CompactTetOct

open Compact Compact.Local

/-- The vertices of a tetrahedron, `(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)` and `(-1, -1, 1)`, and of an octahedron, `±7/4` on each axis; all times 4. -/
def tetOct : Solid where
  pts := [(4, 4, 4), (4, -4, -4), (-4, 4, -4), (-4, -4, 4), (7, 0, 0), (-7, 0, 0), (0, 7, 0), (0, -7, 0), (0, 0, 7), (0, 0, -7)]
  m := 7
  size := by decide
  hm := by decide
  solid := by decide

theorem hasSymmetry_tetOct : tetOct.HasSymmetry Symmetry.tetra := by decide +kernel

/-- The regions of the certificate. -/
def regions : List Region := [Tetra.regionMirror]

end CompactTetOct

end
