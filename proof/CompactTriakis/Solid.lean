module

public import Compact.Group
public import Compact.TetraViews

@[expose] public section

/-!
# A triakis tetrahedron

A regular tetrahedron with a flat pyramid on each face; it has all symmetries of the tetrahedron. The main cover leaves two regions: M, the views next to the normal `(1, 1, 0)`
of a mirror, and `near`, a small cube of rotations for all views.
-/

namespace CompactTriakis

open Compact

/-- The corners of the tetrahedron, `(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)` and `(-1, -1, 1)`, and the tops of the pyramids, `-11/20` times the corners; all times 20. -/
def triakis : Solid where
  pts := [(20, 20, 20), (20, -20, -20), (-20, 20, -20), (-20, -20, 20), (-11, -11, -11), (-11, 11, 11), (11, -11, 11), (11, 11, -11)]
  m := 20
  unit := 3
  size := by decide
  hm := by decide
  solid := by decide

theorem hasSymmetry_triakis : triakis.HasSymmetry Symmetry.tetra := by decide +kernel

/-- `p ≥ 7/8`, `q ≤ 1/8`, `|w i| ≤ 1/16`. -/
def regionM : Region := ⟨[(-7, 8, 0), (1, 0, -8)], [(16, 0, 0, 1), (0, 16, 0, 1), (0, 0, 16, 1)], []⟩

/-- `|w i| ≤ 1/347`. -/
def near : Region := Region.cube 347

/-- The regions of the certificate. -/
def regions : List Region := [regionM, near]

end CompactTriakis

end
