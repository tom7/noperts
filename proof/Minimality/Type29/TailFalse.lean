module

public import Minimality.Type29.ThetaWindow
public import Minimality.Type29.WindowOfTail

/-!
# Type 29: the reduced inputs `TailInputs` are contradictory for `1/10 ≤ z`

Combines the theta tails with the window exclusion.
-/

@[expose] public section

namespace Minimality.H29.ThetaTails

theorem tail_false {k θ z h T v y ζ r : ℝ} (I : TailInputs k θ z h T v y ζ r) (hz : 1 / 10 ≤ z) :
    False :=
  have hθ := theta_window I hz
  WindowOfTail.window_false_of_tail I hθ.1 hθ.2 hz

end Minimality.H29.ThetaTails
