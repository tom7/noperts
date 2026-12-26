module

public import Compact.Sound

@[expose] public section

/-!
# The solid

Written by `search/compact/write-lean.cc`.
-/

namespace CompactSmall9

open Compact

/-- The solid, with 9 vertices. -/
def solid : Solid where
  pts := [(-47, 26, 61), (-7, 22, -93), (-58, 21, -78), (34, -82, 19), (31, 73, -14), (71, -33, 3), (7, 76, 60), (74, 25, -4), (-51, -30, 13)]
  m := 93
  size := by decide
  hm := by decide
  solid := by decide

/-- The poses that are left to another proof. -/
def regions : List Region := [Region.cube 305]

end CompactSmall9

end
