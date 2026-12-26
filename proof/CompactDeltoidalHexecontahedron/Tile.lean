module

public import Compact.Region

@[expose] public section

/-!
# Boxes as regions

The regions near the images of `b₁` aren't given by linear inequalities. The cover leaves boxes that are inside them, the tiles; `Region.lean` has the test for a tile.
-/

namespace CompactDeltoidalHexecontahedron

open Compact

/-- A box of the cover. The numbers are 16384 times the ends of the intervals for `p`, `q` and the coordinates of the rotation. -/
structure Tile where
  /-- The image of `b₁`. -/
  image : ℕ
  /-- The box is in the tube, not in the cap. -/
  tube : Bool
  (p0 p1 q0 q1 x0 x1 y0 y1 z0 z1 : ℤ)

/-- The tile as a region. -/
def Tile.region (t : Tile) : Region where
  view := [(-t.p0, 16384, 0), (t.p1, -16384, 0), (-t.q0, 0, 16384), (t.q1, 0, -16384)]
  rot := []
  mixed := [((-t.x0, 0, 0), (16384, 0, 0)), ((t.x1, 0, 0), (-16384, 0, 0)), ((-t.y0, 0, 0), (0, 16384, 0)), ((t.y1, 0, 0), (0, -16384, 0)),
    ((-t.z0, 0, 0), (0, 0, 16384)), ((t.z1, 0, 0), (0, 0, -16384))]

/-- The poses near the view `(1, 0, 0)`. -/
def axisRegion : Region := ⟨[(1, -16, 0), (1, 0, -16)], [(16, 0, 0, 1), (0, 16, 0, 1), (0, 0, 16, 1)], []⟩

end CompactDeltoidalHexecontahedron

end
