module

public import MinimalityExtra
public import Minimality

/-!
# Non-simplicial solids with seven vertices are locally Rupert, types 24 and 29 excepted

This is the case split `type24_or_type29_of_not_isLocallyRupert` of `Minimality.lean`.
-/

@[expose] public section

namespace MinimalityExtra

theorem nonSimplicialSevenVerticesLocallyRupert : NonSimplicialSevenVerticesLocallyRupert := by
  intro vs hcard hint face hface hne h24 h29
  by_contra h
  obtain ⟨x, hx, hV, hR | hR⟩ :=
    type24_or_type29_of_not_isLocallyRupert vs hcard hint h face hface hne
  · exact h24 ⟨x, hx, hV, hR⟩
  · exact h29 ⟨x, hx, hV, hR⟩

end MinimalityExtra

end
