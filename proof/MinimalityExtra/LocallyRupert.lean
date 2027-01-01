module

public import MinimalityExtra
public import Minimality.SixClass
public import MinimalityExtra.CappedOctahedron.Statements1

/-!
# Solids with at most six vertices are locally Rupert

Every such solid has a strictly inward first-order motion at some view
(`Minimality.hasInwardMotion_of_card_le_six`), and following such a motion for a short time gives
passages with a fixed outer rotation and the inner position as close to it as we like
(`Minimality.HasInwardMotion.exists_passages_near`).
-/

@[expose] public section

namespace MinimalityExtra

theorem locallyRupertIsRupert : LocallyRupertIsRupert := fun _ h => h.isRupert

theorem atMostSixVerticesLocallyRupert : AtMostSixVerticesLocallyRupert :=
  fun V hV hint => (Minimality.hasInwardMotion_of_card_le_six V hV hint).isLocallyRupert

end MinimalityExtra

end
