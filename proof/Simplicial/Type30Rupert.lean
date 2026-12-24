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
  Proved, with locally Rupert in place of Rupert:
  * If the interior angle at one of the edges `01`, `02`, `03` (the edges of the tetrahedron at the vertex of
    degree 6) is at most 90 degrees and the points are in general position to one plane, the solid is locally
    Rupert (`isLocallyRupert_type30`, `MinimalityExtra/Simplicial/Type30Hub.lean`; see also
    `MinimalityExtra.RightHubEdgeIsLocallyRupert`).
  * A solid of this type with a symmetry that moves some vertex is locally Rupert
    (`MinimalityExtra.SymmetricTricappedTetrahedronIsLocallyRupert`).
  So a solid of this type that is not Rupert has no symmetry, and, in general position, its interior angles at
  these three edges are larger than 90 degrees.

  Also known: A SAT search over sign patterns, with the menu of views that settles most non-simplicial types,
  leaves patterns for which no view of the menu is free. No solid with such a pattern is known. In
  floating-point searches every solid found has a view with a first-order passage. The least favourable ones,
  with a 3-fold symmetry, have a small margin; the symmetric ones are now covered by the second result.

  Expected: the statement holds, but the menu needs further views or an argument of a new kind. -/
  sorry

end Simplicial

end
