module

public import Simplicial.LocalNopert
public import MinimalityExtra.SymmetricTricapped
public import MainTheorem

@[expose] public section

/-!
# Type 30 (degrees 3335556): every solid is Rupert (OPEN)

The solids of type 30 are combinatorially a tetrahedron `0123` with caps on three of its faces.
`isRupert_type30` is proved from `isRupert_type30_open`, which is stated here and not proved. It is
the case of a solid that is not locally Rupert, with what is known about such solids.
-/

open Finset MinimalityExtra

namespace Simplicial

/-- **Open**: a solid of type 30 is Rupert, even if it is not locally Rupert.

The hypotheses after `h` follow from `¬ IsLocallyRupert` (see `isRupert_type30`). They say that no view has a level
line, that the depths alternate in quadrilateral shadows, that there is no symmetry, and that the faces around each
cap open towards the solid. One more consequence is that the dihedral angles at the edges `01`, `02`, `03` are larger
than 90 degrees (`isLocallyRupert_type30`).

No solid is known that satisfies all hypotheses, and no contradiction between them is known. If they contradict
each other, then every solid of type 30 is locally Rupert, and this is what we expect.

The last two hypotheses and the condition on the angles hold together for the points
`(-2,7,23), (70,-2,4), (-25,-53,2), (-32,48,8), (11,-27,16), (-27,-3,13), (6,20,20)`: The normal form holds, and the 21
distances are pairwise different (checked in integer arithmetic, not in Lean). This is not a candidate for a nopert. -/
theorem isRupert_type30_open {x : Fin 7 → ℝ³} (h : OrientedFaces 0 x)
    (hN : IsLocalNopert (univ.image x)) (hsym : HasNoSymmetry (univ.image x))
    (hcaps : CapOpensInward x 4 0 1 2 3 5 6 ∧ CapOpensInward x 5 0 2 3 1 6 4 ∧ CapOpensInward x 6 0 1 3 2 5 4) :
    IsRupert (univ.image x) := by
  /- OPEN.
  Also known: A SAT search over sign patterns, with the menu of views that settles most non-simplicial types,
  leaves patterns for which no view of the menu is free. No solid with such a pattern is known. In
  floating-point searches every solid found has a view with a first-order passage. The least favourable ones,
  with a 3-fold symmetry, have a small margin; the symmetric ones are excluded here by `hsym`.

  Expected: the statement holds, but the menu needs further views or an argument of a new kind. -/
  sorry

/-- Every solid of type 30 is Rupert (from the open case `isRupert_type30_open`). -/
theorem isRupert_type30 {x : Fin 7 → ℝ³} (h : OrientedFaces 0 x) :
    IsRupert (univ.image x) := by
  by_cases hN : IsLocallyRupert (univ.image x)
  · exact hN.isRupert
  have hT : IsTricappedTetrahedron (univ.image x) := h.hasFaces (by decide +kernel)
  refine isRupert_type30_open h (isLocalNopert_iff.2 hN) (fun g hg v hv => ?_)
    ⟨h.capOpensInward hN _ _ _ _ _ _ _ (by decide) (by decide +kernel),
      h.capOpensInward hN _ _ _ _ _ _ _ (by decide) (by decide +kernel),
      h.capOpensInward hN _ _ _ _ _ _ _ (by decide) (by decide +kernel)⟩
  by_contra hne
  exact hN (symmetricTricappedTetrahedronIsLocallyRupert _ g hT hg ⟨v, hv, hne⟩)

end Simplicial

end
