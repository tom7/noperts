module

public import Minimality.Type29.ThetaLow
public import Minimality.Type29.ThetaHigh

/-!
# Type 29: the theta window (Astra A203 section 1), both tails combined
-/

@[expose] public section

namespace Minimality.H29.ThetaTails

/-- A203 section 1: on the reduced inputs with `1/10 ≤ z`, `2/5 < θ < 13/20`. -/
theorem theta_window {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r) (hz : 1 / 10 ≤ z) :
    2 / 5 < θ ∧ θ < 13 / 20 :=
  ⟨lt_of_not_ge fun hθ => low_false I hθ, lt_of_not_ge fun hθ => high_false I hθ hz⟩

end Minimality.H29.ThetaTails
