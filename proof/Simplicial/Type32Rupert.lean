module

public import Simplicial.Types
public import MainTheorem

@[expose] public section

/-!
# Type 32 (degrees 3344556): every solid is Rupert (OPEN)

The solids of type 32 are combinatorially four tetrahedra `0123`, `1234`, `2345`, `3456` in a row.
`isRupert_type32` is stated here and not proved.
-/

namespace Simplicial

/-- **Open**: every solid of type 32 is Rupert. -/
theorem isRupert_type32 {x : Fin 7 → ℝ³} (h : OrientedFaces 2 x) :
    IsRupert (Finset.univ.image x) := by
  /- OPEN.
  Known: nothing is proved for this type as a whole. For solids in general position (no sign in the
  encoding is zero) a SAT solver reports that some view of the menu used for the non-simplicial types
  is free. That report has no checked proof yet, and it says nothing about special positions, since a
  limit of Rupert solids need not be Rupert. In floating-point searches every solid found has a view
  with a first-order passage.

  Expected: the statement holds, by the sign-matrix route, if special positions can be included. -/
  sorry

end Simplicial

end
