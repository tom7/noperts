module

public import MinimalityExtra.Simplicial.Types
public import MainTheorem

@[expose] public section

/-!
# Type 33 (degrees 4444455): every solid is Rupert (OPEN)

The solids of type 33 are combinatorially a bipyramid over the pentagon `01234`, which need not be flat.
`isRupert_type33` is stated here and not proved.
-/

namespace Simplicial

/-- **Open**: every solid of type 33 is Rupert. -/
theorem isRupert_type33 {x : Fin 7 → ℝ³} (h : OrientedFaces 3 x) :
    IsRupert (Finset.univ.image x) := by
  /- OPEN.
  Proved, with locally Rupert in place of Rupert: A solid of this type with a mirror symmetry through the two
  apexes is locally Rupert if the mirror swaps a pair of the other vertices that is joined through the interior
  (`MinimalityExtra.MirrorWithThreeVerticesIsLocallyRupert`). Nothing is proved for the type as a whole.

  Also known: A SAT search over sign patterns, with the menu of views that settles most non-simplicial types,
  leaves patterns for which no view of the menu is free. No solid with such a pattern is known. In
  floating-point searches every solid found has a view with a first-order passage.

  Expected: the statement holds, but the menu needs further views or an argument of a new kind. -/
  sorry

end Simplicial

end
