module

public import Mathlib.Basic.Real.Basic

import Mathlib

namespace Minimality.Cell1Leaves

@[expose] public section

/-- The quadratic form of the metric. -/
def Q (g00 g11 g22 h01 h02 h12 x y z : ℝ) : ℝ :=
  g00 * x^2 + g11 * y^2 + g22 * z^2 - 2 * h01 * x * y - 2 * h02 * x * z - 2 * h12 * y * z

end
end Minimality.Cell1Leaves
