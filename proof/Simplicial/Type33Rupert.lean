module

public import Simplicial.LocalNopert
public import MinimalityExtra.SymmetricBipyramid
public import MainTheorem

@[expose] public section

/-!
# Type 33 (degrees 4444455): every solid is Rupert (OPEN)

The solids of type 33 are combinatorially a bipyramid over the pentagon `01234`, which need not be flat.
`isRupert_type33` is proved from `isRupert_type33_open`, which is stated here and not proved. It is
the case of a solid that is not locally Rupert, with what is known about such solids.
-/

open Finset MinimalityExtra

namespace Simplicial

/-- **Open**: a solid of type 33 is Rupert, even if it is not locally Rupert.

The hypotheses after `h` follow from `¬ IsLocallyRupert` (see `isRupert_type33`). They say that no view has a level
line, that the depths alternate in quadrilateral shadows, and that there is no symmetry. There are no caps in this type.

No solid is known that satisfies all hypotheses, and no contradiction between them is known. If they contradict
each other, then every solid of type 33 is locally Rupert, and this is what we expect.

An example without symmetry is `(5,-4,8), (6,-10,-12), (-3,-4,-2), (-7,-1,4), (11,12,12), (-12,-6,3), (13,2,-7)`: The normal
form holds, and the 21 distances are pairwise different (checked in integer arithmetic, not in Lean). This is not a
candidate for a nopert. -/
theorem isRupert_type33_open {x : Fin 7 → ℝ³} (h : OrientedFaces 3 x)
    (hN : IsLocalNopert (univ.image x)) (hsym : HasNoSymmetry (univ.image x)) :
    IsRupert (univ.image x) := by
  /- OPEN.
  Also known: A SAT search over sign patterns, with the menu of views that settles most non-simplicial types,
  leaves patterns for which no view of the menu is free. No solid with such a pattern is known. In
  floating-point searches every solid found has a view with a first-order passage.

  Expected: the statement holds, but the menu needs further views or an argument of a new kind. -/
  sorry

/-- Every solid of type 33 is Rupert (from the open case `isRupert_type33_open`). -/
theorem isRupert_type33 {x : Fin 7 → ℝ³} (h : OrientedFaces 3 x) :
    IsRupert (univ.image x) := by
  by_cases hN : IsLocallyRupert (univ.image x)
  · exact hN.isRupert
  have hB : IsPentagonalBipyramid (univ.image x) := h.hasFaces (by decide +kernel)
  refine isRupert_type33_open h (isLocalNopert_iff.2 hN) fun g hg v hv => ?_
  by_contra hne
  exact hN (symmetricBipyramidIsLocallyRupert _ g hB hg ⟨v, hv, hne⟩)

end Simplicial

end
