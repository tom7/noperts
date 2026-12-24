module

public import Simplicial.Family
public import MainTheorem

@[expose] public section

/-!
# Noperts near the Septopert are in its family (OPEN)

`ofInt (sample 4)` are the vertices of the Septopert, labelled as in type 34.
-/

namespace Simplicial

/-- **Near the Septopert**: there is `ε > 0` such that every choice of seven points within `ε` of
the vertices of the Septopert is Rupert or similar to a member of the Septopert family. -/
def NearSeptopert : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin 7 → ℝ³, (∀ i, ‖x i - ofInt (sample 4) i‖ < ε) →
    ¬ IsRupert (Finset.univ.image x) → InFamily (Finset.univ.image x)

/-- **Open**: `NearSeptopert` holds. -/
theorem nearSeptopert : NearSeptopert := by
  /- OPEN.
  Known: if only one vertex moves, by a small amount and off the family, the solid is Rupert. This
  is proved in Lean, but not yet part of this library. For all seven vertices moving at once there
  is only floating-point evidence: the rate at which passages open near the symmetries of the
  Septopert is positive in every direction off the family that a descent search tried. That search
  is not a cover, so a zero may have been missed.

  Expected: the statement holds. What is missing is an exact cover of the 11 dimensions of
  directions transverse to the family. No value of `ε` is known. -/
  sorry

end Simplicial

end
