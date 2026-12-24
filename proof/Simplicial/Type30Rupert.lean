module

public import MinimalityExtra.Simplicial.Types
public import MainTheorem

@[expose] public section

/-!
# Type 30 (degrees 3335556): every solid is Rupert (OPEN)

The solids of type 30 are combinatorially a tetrahedron `0123` with caps on three of its faces.
`isRupert_type30` is stated here and not proved.
-/

namespace Simplicial

/-- **Open**: every solid of type 30 is Rupert. -/
theorem isRupert_type30 {x : Fin 7 → ℝ³} (h : OrientedFaces 0 x) :
    IsRupert (Finset.univ.image x) := by
  /- OPEN.
  Known: nothing is proved for this type as a whole. A SAT search over sign patterns, with the menu
  of views that settles most non-simplicial types, leaves patterns for which no view of the menu is
  free. No solid with such a pattern is known. In floating-point searches every solid found has a view
  with a first-order passage. The least favourable ones, with a 3-fold symmetry, have a small margin.

  Expected: the statement holds, but the menu needs further views or an argument of a new kind. -/
  sorry

end Simplicial

end
