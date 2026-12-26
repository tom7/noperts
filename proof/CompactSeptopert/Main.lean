module

public import CompactSeptopert.Sound
public import CompactSeptopert.Reduce

@[expose] public section

/-!
# A solid is a nopert, if the certificates and the local charts are correct

`isNopert_of_regions` reduces the theorem for a solid of the family to four computations and one statement for each neighbourhood in a list.
-/

set_option linter.concreteInstances false

namespace CompactSeptopert

theorem isNopert_of_regions [Solid] (T : List Region) (hT : ∀ R ∈ T, R.Small ∧ RegionOK R) (h : ∀ c < 4, ∃ fuel D, checkAt T c fuel D = true) :
    IsNopert verts :=
  isNopert_of_allGood (allGood_of_roots fun c hc => by
    obtain ⟨_, _, h⟩ := h c hc
    exact check_sound hc hT h)

end CompactSeptopert

end
