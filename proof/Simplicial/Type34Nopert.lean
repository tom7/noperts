module

public import Simplicial.Family
public import Simplicial.LocalNopert
public import MainTheorem

@[expose] public section

/-!
# Type 34 (degrees 3444555): a nopert is in the Septopert family (OPEN)

The solids of type 34 are combinatorially an octahedron, with opposite pairs `03`, `14`, `25`, and
a cap `6` on the face `012`. The Septopert has this type. `inFamily_type34` is proved from
`inFamily_type34_open`, which is stated here and not proved. It has in addition what is known about
solids that are not locally Rupert.
-/

open Finset MinimalityExtra

namespace Simplicial

/-- **Open**: a solid of type 34 that is not Rupert is similar to a member of the Septopert
family.

The hypothesis is `¬ IsRupert`, and it can't be weakened to `¬ IsLocallyRupert`: with that hypothesis the
statement is false. An explicit solid of this type without a symmetry is Rupert, but not locally Rupert, and so are
all solids near it (`Strict7SeptHasOnlyGlobalPassages` in `MinimalityExtra`, on the branch `main`). So a proof has to
use passages far from the trivial position, at least near that solid.

`hN` and `hcap` follow from `hR` (see `inFamily_type34`). They say that no view has a level line, that the depths
alternate in quadrilateral shadows, and that the faces around the cap open towards the solid or have a common
direction. All hypotheses hold for every nopert of this type. The Septopert is one, given
`Septopert.CertificatesValid` (`Septopert.isNopert_intVerts`; labelling `sample 4`). In the Septopert the
three faces around the cap have a common direction.

Another consequence of `hR` is `depths_apex_type34`: If the shadow along an edge `6k` of the cap is a quadrilateral with the corner
opposite to `k` in the octahedron, then `6` and this corner are at least as high as the two others. In particular the
edge `6k` makes no acute angle with the two other edges at `6`. -/
theorem inFamily_type34_open {x : Fin 7 → ℝ³} (h : OrientedFaces 4 x)
    (hR : ¬ IsRupert (univ.image x)) (hN : IsLocalNopert (univ.image x))
    (hcap : CapOpensInward x 6 0 1 2 3 4 5) :
    InFamily (univ.image x) := by
  /- OPEN, and the hardest of the three open types.
  The family does contain noperts, the Septopert among them, so no argument can show that every solid of
  this type is Rupert. For the same reason `hN` and `hcap` are not contradictory here.

  Proved:
  * Near the Septopert the statement holds (`nearSeptopert`, from
    `MinimalityExtra.septopertIsLocallyUnique`). No size of the neighbourhood is given.
  * A solid with a third turn, scaled such that the upper triangle has circumradius 1, is locally Rupert if it has no mirror
    (`MinimalityExtra.twistedSeptopertIsLocallyRupert`). So a symmetry of a counterexample should be a single mirror. (This step
    needs coordinates for the solid. It is not in Lean.)

  Known passages for the solids that are not locally Rupert are near the other symmetries of the family.

  Expected, with less confidence than for types 30 and 33: the statement holds. Searches found no candidate
  for a nopert outside the family, but they are not exhaustive. A nopert outside the family would refute it. -/
  sorry

/-- A solid of type 34 that is not Rupert is similar to a member of the Septopert family (from the
open case `inFamily_type34_open`). -/
theorem inFamily_type34 {x : Fin 7 → ℝ³} (h : OrientedFaces 4 x)
    (hR : ¬ IsRupert (univ.image x)) : InFamily (univ.image x) :=
  have hN : ¬ IsLocallyRupert (univ.image x) := fun hl => hR hl.isRupert
  inFamily_type34_open h hR (isLocalNopert_iff.2 hN)
    (h.capOpensInward hN _ _ _ _ _ _ _ (by decide) (by decide +kernel))

end Simplicial

end
