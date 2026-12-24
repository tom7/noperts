module

public import MinimalityExtra
public import Minimality

/-!
# Non-simplicial solids with seven vertices are locally Rupert, type 29 excepted

This is the case split `type29_of_not_isLocallyRupert` of `Minimality.lean`.
-/

@[expose] public section

namespace MinimalityExtra

theorem nonSimplicialSevenVerticesLocallyRupert : NonSimplicialSevenVerticesLocallyRupert := by
  intro vs hcard hint face hface hne h29
  by_contra h
  exact h29 (type29_of_not_isLocallyRupert vs hcard hint h face hface hne)

end MinimalityExtra

end
