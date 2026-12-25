module

public import CompactSeptopert.Sound
public import CompactSeptopert.Bridge

@[expose] public section

/-!
# The Septopert is a nopert, if the certificates and the local charts are correct

`isNopert_of_checks` reduces the theorem to twelve computations and the five local statements `LocalOK k`.
-/

namespace CompactSeptopert

theorem isNopert_of_checks (hloc : ∀ k, LocalOK k) (h : ∀ f, ∀ kind < 2, ∀ neg, ∃ fuel D, check f kind neg fuel D = true) : IsNopert Septopert.intVerts :=
  isNopert_intVerts_of_allGood (allGood_of_roots fun f kind hk neg => by
    obtain ⟨_, _, h⟩ := h f kind hk neg
    exact check_sound hk hloc h)

end CompactSeptopert

end
