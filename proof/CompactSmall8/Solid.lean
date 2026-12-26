module

public import Compact.Sound

@[expose] public section

/-!
# The solid

Written by `search/compact/write-lean.cc`.
-/

namespace CompactSmall8

open Compact

/-- The solid, with 8 vertices. -/
def solid : Solid where
  pts := [(-96, 17, 26), (55, -97, 10), (88, 28, 44), (56, 83, 19), (48, -44, 73), (-12, -24, -58), (-71, 25, 65), (62, 69, -56)]
  m := 97
  size := by decide
  hm := by decide
  solid := by decide

/-- The poses that are left to another proof. -/
def regions : List Region := [Region.cube 776]

end CompactSmall8

end
