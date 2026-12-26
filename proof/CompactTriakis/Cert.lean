module

public import CompactTriakis.Cert1
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The certificate

Each fit is the identity or in one of the `regions`. The files `Cert1.lean`, … have the trees of boxes, cut into parts; here the parts are joined.

Written by `search/compact/write-lean.cc`.
-/

namespace CompactTriakis

open Compact

theorem cover_0 : Covered triakis.vert .td regions 0 Symmetry.td.root :=
  part_0_1

/-- **All root boxes are covered.** -/
theorem covered : Covered triakis.vert .td regions 0 Symmetry.td.root :=
  cover_0

end CompactTriakis

end
