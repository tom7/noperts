module

public import Minimality.Type29.WindowSec2
public import Minimality.Type29.WindowSec3

/-!
# A204: the scalar exclusion on the theta window (type 29, k < 1, z >= 1/10)
Sections 4 (`sec4_false`, k < .62), 2 (`bounds8_of`) and 3 (`sec3_false`) combined.
-/

@[expose] public section

namespace Minimality.H29.WindowScalar

/-- A204 section 1a: (1)-(4) with `Y < 1` are inconsistent. -/
theorem window_scalar_false (k θ z : ℝ) (hk0 : 0 < k) (hk1 : k < 1)
    (hθ0 : 2 / 5 < θ) (hθ1 : θ < 13 / 20) (hz0 : 1 / 10 ≤ z) (hz1 : z < 1)
    (hY : Y k θ z < 1) (hG : 0 < G k θ z)
    (h1 : n k * (1 / T k θ z - S k θ z)
      ≤ G k θ z * (S k θ z / (θ * D k θ z) - 1))
    (h2 : Y k θ z ≤ θ * (1 - z) + k * P θ z * sig1 k θ z / (S k θ z + z))
    (h3 : θ * (1 - z) ≤ Y k θ z →
      (Y k θ z - θ * (1 - z)) * (1 - (1 - Y k θ z) * T k θ z)
        ≤ k * P θ z * sig1 k θ z * (l k θ z + Y k θ z) / (S k θ z) ^ 2)
    (h4 : 62 / 100 ≤ k →
      Y k θ z * (1 - sig2 θ z / (θ * (S k θ z + z))) ≤ θ * (1 - z)) :
    False := by
  by_cases hk62 : k < 62 / 100
  · exact sec4_false hk0 hk1 hθ0 hθ1 hz0 hz1 hG h1 h2 hk62
  · -- k ≥ .62: A204 section 2 (`bounds8_of`) and section 3 (`sec3_false`)
    have hk : 62 / 100 ≤ k := le_of_not_gt hk62
    exact sec3_false hk1 hk hθ0 hθ1 hz0 hz1 hY hG h1
      (bounds8_of hk0 hk1 hk hθ0 hθ1 hz0 hz1 hY hG h1) h3 (h4 hk)

end Minimality.H29.WindowScalar
