module

public import CompactSeptopert.Sound
public import CompactSeptopert.Reduce

@[expose] public section

/-!
# The Septopert is a nopert, if the certificates and the local charts are correct

`isNopert_of_checks` reduces the theorem to four computations and the five local statements `LocalOK k`.
-/

namespace CompactSeptopert

theorem isNopert_of_checks (hloc : ∀ k, LocalOK k) (h : ∀ c < 4, ∃ fuel D, check c fuel D = true) : IsNopert verts :=
  isNopert_of_allGood (allGood_of_roots fun c hc => by
    obtain ⟨_, _, h⟩ := h c hc
    exact check_sound hc hloc h)

end CompactSeptopert

end
