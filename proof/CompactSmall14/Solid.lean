module

public import Compact.Sound

@[expose] public section

/-!
# The solid

Written by `search/compact/write-lean.cc`.
-/

namespace CompactSmall14

open Compact

/-- The solid, with 14 vertices. -/
def solid : Solid where
  pts := [(-14, 49, -83), (36, -84, 0), (39, 47, 68), (-55, -5, 25), (70, 15, -52), (65, 70, 30), (8, 1, -86), (-7, -39, -65), (2, 77, 38), (-14, 10, 64), (73, -2, 16), (-81, 25, -53), (4, -99, 16), (67, -19, -72)]
  m := 99
  size := by decide
  hm := by decide
  solid := by decide

/-- The poses that are left to another proof. -/
def regions : List Region := [Region.cube 111]

end CompactSmall14

end
