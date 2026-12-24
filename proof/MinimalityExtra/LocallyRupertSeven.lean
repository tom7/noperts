module

public import MinimalityExtra
public import Minimality

/-!
# Non-simplicial solids with seven vertices are locally Rupert

This is `isLocallyRupert_of_face_ne_three` of `Minimality.lean`.
-/

@[expose] public section

namespace MinimalityExtra

theorem nonSimplicialSevenVerticesLocallyRupert : NonSimplicialSevenVerticesLocallyRupert := by
  exact isLocallyRupert_of_face_ne_three

end MinimalityExtra

end
