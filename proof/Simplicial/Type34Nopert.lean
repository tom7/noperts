module

public import Simplicial.Family
public import MainTheorem

@[expose] public section

/-!
# Type 34 (degrees 3444555): a nopert is in the Septopert family (OPEN)

The solids of type 34 are combinatorially an octahedron, with opposite pairs `03`, `14`, `25`, and
a cap `6` on the face `012`. The Septopert has this type. `inFamily_type34` is stated here and not
proved.
-/

namespace Simplicial

/-- **Open**: a solid of type 34 that is not Rupert is similar to a member of the Septopert
family. -/
theorem inFamily_type34 {x : Fin 7 → ℝ³} (h : OrientedFaces 4 x)
    (hN : ¬ IsRupert (Finset.univ.image x)) : InFamily (Finset.univ.image x) := by
  /- OPEN, and the hardest of the three open types.
  The family does contain noperts, the Septopert among them, so no argument can show that every solid of
  this type is Rupert.

  Proved:
  * Near the Septopert the statement holds (`nearSeptopert`, from
    `MinimalityExtra.septopertIsLocallyUnique`). No size of the neighbourhood is given.
  * If the shadow along an edge `6k` of the cap is a quadrilateral with the corner opposite to `k` in the
    octahedron, and the solid is not locally Rupert, then this edge makes no acute angle with the two other
    edges at `6` (`not_acute_type34`, `MinimalityExtra/Simplicial/Apex34.lean`).

  Also known: There are solids of this type near the family for which a floating-point search finds no
  first-order passage at the identity but does find a passage elsewhere. So views near the identity are not
  enough, and passages near the other symmetries of the family have to be used.

  Expected, with less confidence than for types 30 and 33: the statement holds. Searches found no candidate
  for a nopert outside the family, but they are not exhaustive. A nopert outside the family would refute it. -/
  sorry

end Simplicial

end
