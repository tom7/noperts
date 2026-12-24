module

public import MinimalityExtra
public import Minimality.SixClass

/-!
# Solids with at most six vertices are locally Rupert

Every such solid has a strictly inward first-order motion at some view
(`Minimality.hasInwardMotion_of_card_le_six`), and following such a motion for a short time gives
passages with a fixed outer rotation and the inner position as close to it as we like
(`Minimality.HasInwardMotion.exists_passages_near`).
-/

@[expose] public section

namespace MinimalityExtra

theorem locallyRupertIsRupert : LocallyRupertIsRupert := by
  intro vs h
  obtain ⟨Ri, hRi, o, Ro, hRo, -, -, hsub⟩ := h 1 one_pos
  exact ⟨Ri, hRi, o, Ro, hRo, hsub⟩

/-- A solid with a strictly inward first-order motion is locally Rupert. -/
theorem isLocallyRupert_of_hasInwardMotion {vs : Finset (EuclideanSpace ℝ (Fin 3))}
    (h : Minimality.HasInwardMotion vs) : IsLocallyRupert vs := by
  obtain ⟨Ro, hRo, hnear⟩ := h.exists_passages_near
  intro ε hε
  obtain ⟨Ri, hRi, o, hR, ho, hsub⟩ := hnear ε hε
  exact ⟨Ri, hRi, o, Ro, hRo, hR, ho, hsub⟩

theorem atMostSixVerticesLocallyRupert : AtMostSixVerticesLocallyRupert := fun vs hcard hint =>
  isLocallyRupert_of_hasInwardMotion (Minimality.hasInwardMotion_of_card_le_six vs hcard hint)

end MinimalityExtra

end
